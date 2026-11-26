#!/usr/bin/env python3
"""Compare the migration ledger with the workspace and the source tree.

    python3 .agents/skills/user/migrate-from-tex/scripts/reconcile.py
    python3 .agents/skills/user/migrate-from-tex/scripts/reconcile.py --json
    python3 .agents/skills/user/migrate-from-tex/scripts/reconcile.py --ledger PATH
    python3 .agents/skills/user/migrate-from-tex/scripts/reconcile.py --section "<section label>"
    python3 .agents/skills/user/migrate-from-tex/scripts/reconcile.py --record-review <nb>/<sid> --verdict pass|fail [--finding TEXT]

The ledger defaults to ../ledger.json beside this scripts directory. The live
inventory comes from library-check's check.py --json. Exit 0 when there is no
error, 1 when there is at least one error, and 2 on a setup error.
"""

from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import re
import subprocess
import sys
from collections import Counter, defaultdict
from datetime import datetime, timezone
from pathlib import Path

THEORY_KINDS = {"axiom", "definition", "theorem", "lemma", "corollary"}
STATEMENT_KINDS = THEORY_KINDS | {"notation", "remark", "example", "note"}
LINK_RE = re.compile(r"^mklib:link lean=(\S+)$")
EX_VER_RE = re.compile(r"^mklib:example-verification status=verified lean=(\S+)$")
EX_OOS_RE = re.compile(r"^mklib:example-verification status=out-of-scope reason=(.+)$")
SEVERITY_RANK = {"error": 0, "warning": 1, "info": 2}
ENV_TOKEN = re.compile(r"\\(begin|end)\{([A-Za-z*]+)\}")
LABEL_TOKEN = re.compile(r"\\label\{([^}]*)\}")
REF_TOKEN = re.compile(r"\\ref\{([^}]*)\}")


def workspace_root() -> Path:
    return Path(__file__).resolve().parents[5]


def add(findings, severity, check, file, where, message):
    findings.append(
        {
            "severity": severity,
            "check": check,
            "file": file,
            "where": where,
            "message": message,
        }
    )


def norm(path: str) -> str:
    parts = []
    for part in path.replace("\\", "/").split("/"):
        if part in ("", "."):
            continue
        parts.append(part)
    return "/".join(parts)


def label_kind(label: str) -> str:
    if ":" not in label:
        return ""
    return label.split(":", 1)[0].strip().lower()


def load_ledger(path: Path):
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
    except OSError as exc:
        return None, f"could not be read ({exc})"
    except json.JSONDecodeError as exc:
        return None, f"is not valid JSON ({exc})"
    if not isinstance(data, dict):
        return None, "is not a JSON object"
    return data, None


def run_check(root: Path):
    script = root / ".agents" / "skills" / "user" / "library-check" / "scripts" / "check.py"
    if not script.is_file():
        return None, f"check.py is missing at {script}"
    try:
        proc = subprocess.run(
            [sys.executable, str(script), "--json"],
            cwd=str(root),
            capture_output=True,
            text=True,
        )
    except OSError as exc:
        return None, f"check.py could not be run ({exc})"
    if proc.returncode not in (0, 1):
        detail = (proc.stderr or proc.stdout or "no output").strip().splitlines()
        tail = " ".join(detail[-6:])[:800]
        return None, f"check.py exited {proc.returncode}: {tail}"
    try:
        payload = json.loads(proc.stdout)
    except json.JSONDecodeError as exc:
        return None, f"check.py did not return JSON ({exc})"
    if not isinstance(payload, dict) or not isinstance(payload.get("inventory"), dict):
        return None, "check.py JSON has no inventory object"
    return payload["inventory"], None


def index_outline(outline):
    """Map a tex label to (notebook id, page id) and list entries with the enclosing notebook."""
    current = None
    by_label = {}
    rows = []
    if not isinstance(outline, list):
        return by_label, rows
    for index, entry in enumerate(outline):
        if not isinstance(entry, dict):
            continue
        if entry.get("kind") == "part":
            notebook = entry.get("notebook")
            current = notebook if isinstance(notebook, str) else None
        label = entry.get("texLabel")
        page = entry.get("page")
        if isinstance(label, str) and label not in by_label:
            by_label[label] = (current, page if isinstance(page, str) else None)
        rows.append((index, entry, current))
    return by_label, rows


def index_statements(inventory):
    found = {}
    for notebook in inventory.get("notebooks") or []:
        if not isinstance(notebook, dict) or not isinstance(notebook.get("id"), str):
            continue
        notebook_id = notebook["id"]
        for page in notebook.get("pages") or []:
            if not isinstance(page, dict):
                continue
            for statement in page.get("statements") or []:
                if not isinstance(statement, dict):
                    continue
                sid = statement.get("id")
                if isinstance(sid, str) and sid:
                    found[(notebook_id, sid)] = statement
    return found


def known_pages(inventory):
    found = set()
    for notebook in inventory.get("notebooks") or []:
        if not isinstance(notebook, dict) or not isinstance(notebook.get("id"), str):
            continue
        for page in notebook.get("pages") or []:
            if isinstance(page, dict) and isinstance(page.get("id"), str):
                found.add((notebook["id"], page["id"]))
    return found


def live_link_paths(statement):
    paths = set()
    for comment in statement.get("comments") or []:
        if not isinstance(comment, str):
            continue
        match = LINK_RE.fullmatch(comment)
        if match:
            paths.add(norm(match.group(1)))
    return paths


def expected_anchor(module, labels):
    marker = module.get("marker")
    label = module.get("label")
    label_text = label if isinstance(label, str) else None
    if marker == "pending":
        return "pending", label_text
    if marker == "workspace":
        return "workspace", "workspace"
    if marker == "node":
        info = labels.get(label_text) if isinstance(labels, dict) and label_text else None
        if isinstance(info, dict) and isinstance(info.get("notebook"), str) and isinstance(info.get("statement"), str):
            return "node", f"{info['notebook']}/{info['statement']}"
        return "node", None
    if isinstance(marker, str):
        return marker, label_text
    return None, None


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    digest.update(path.read_bytes())
    return digest.hexdigest()


def marker_text(kind, value):
    if kind and value:
        return f"{kind}={value}"
    if kind:
        return str(kind)
    return "no marker"


def workspace_tex_paths():
    """Tex paths of the closed workspace list. The list itself is check.py's WORKSPACE_MODULES."""
    script = Path(__file__).resolve().parents[2] / "library-check" / "scripts" / "check.py"
    spec = importlib.util.spec_from_file_location("mklib_library_check", script)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    paths = []
    for new_path in module.WORKSPACE_MODULES:
        prefix = "assets/lean/MkLib/"
        if new_path.startswith(prefix):
            paths.append("lean/MkTex/" + new_path[len(prefix):])
        else:
            paths.append(new_path)
    return paths


def tex_path_to_new(old: str) -> str:
    prefix = "lean/MkTex/"
    if old.startswith(prefix):
        return "assets/lean/MkLib/" + old[len(prefix):]
    return old


def normalize_tex_name(name: str) -> str:
    """Apply the prose typography conversions used for a statement name."""
    text = name
    text = re.sub(r"``(.*?)''", lambda match: "“" + match.group(1) + "”", text, flags=re.S)
    text = re.sub(r"``(.*?)\"", lambda match: "“" + match.group(1) + "”", text, flags=re.S)
    text = re.sub(r"`(.*?)'", lambda match: "‘" + match.group(1) + "’", text, flags=re.S)
    text = text.replace("'", "’")
    text = text.replace("---", "—")
    text = text.replace("--", "–")
    text = text.replace("~", " ")
    return re.sub(r"\s+", " ", text).strip()


def statement_plain_name(node) -> str:
    for child in node.get("content") or []:
        if isinstance(child, dict) and child.get("type") == "statementName":
            parts = []
            for item in child.get("content") or []:
                if isinstance(item, dict) and item.get("type") == "text" and isinstance(item.get("text"), str):
                    parts.append(item["text"])
            return re.sub(r"\s+", " ", "".join(parts)).strip()
    return ""


def statement_sha256(node) -> str:
    payload = json.dumps(node, sort_keys=True, ensure_ascii=False, separators=(",", ":"))
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()


def link_paths_of(node) -> list[str]:
    attrs = node.get("attrs") if isinstance(node.get("attrs"), dict) else {}
    comments = attrs.get("comments") if isinstance(attrs, dict) else None
    paths = []
    if not isinstance(comments, list):
        return paths
    for comment in comments:
        if not isinstance(comment, str):
            continue
        match = LINK_RE.fullmatch(comment)
        if match:
            paths.append(match.group(1))
    return paths


def verification_comments_of(node) -> list[str]:
    attrs = node.get("attrs") if isinstance(node.get("attrs"), dict) else {}
    comments = attrs.get("comments") if isinstance(attrs, dict) else None
    found = []
    if not isinstance(comments, list):
        return found
    for comment in comments:
        if isinstance(comment, str) and (EX_VER_RE.fullmatch(comment) or EX_OOS_RE.fullmatch(comment)):
            found.append(comment)
    return found


def iter_nodes(node):
    if not isinstance(node, dict):
        return
    yield node
    for child in node.get("content") or []:
        yield from iter_nodes(child)


def load_notebook_statements(root: Path, notebook_id: str) -> dict:
    found = {}
    notebook = root / notebook_id
    if not notebook.is_dir():
        return found
    files = []
    intro = notebook / "intro.json"
    if intro.is_file():
        files.append(intro)
    for child in sorted(notebook.iterdir(), key=lambda path: path.name):
        body = child / "body.json"
        if child.is_dir() and body.is_file():
            files.append(body)
    for path in files:
        try:
            data = json.loads(path.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError):
            continue
        doc = data.get("doc") if isinstance(data, dict) else None
        if not isinstance(doc, dict):
            continue
        for node in iter_nodes(doc):
            if node.get("type") != "statement":
                continue
            attrs = node.get("attrs") if isinstance(node.get("attrs"), dict) else {}
            sid = attrs.get("id")
            if isinstance(sid, str) and sid:
                found[sid] = node
    return found


def load_page_doc(root: Path, notebook_id: str, page_id: str):
    path = root / notebook_id / page_id / "body.json"
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        return None, path, str(exc)
    if not isinstance(data, dict) or not isinstance(data.get("doc"), dict):
        return None, path, "body.json has no document"
    return data["doc"], path, None


def strip_leading_header(text: str) -> str:
    index = 0
    length = len(text)
    while index < length and text[index] in " \t\r\n":
        index += 1
    if not text.startswith("/-", index):
        return text
    index += 2
    depth = 1
    while index < length and depth:
        if text.startswith("/-", index):
            depth += 1
            index += 2
            continue
        if text.startswith("-/", index):
            depth -= 1
            index += 2
            if depth == 0:
                break
            continue
        index += 1
    if index < length and text[index] == "\n":
        index += 1
    return text[index:]


def comment_body(line: str):
    """Return the text after the line's first unescaped %, or None when the line is not only a comment."""
    index = 0
    while index < len(line):
        if line[index] == "\\" and index + 1 < len(line):
            index += 2
            continue
        if line[index] == "%":
            if line[:index].strip() == "":
                return line[index + 1:].strip()
            return None
        if not line[index].isspace():
            return None
        index += 1
    return ""


def preceding_comments(lines, index):
    collected = []
    cursor = index - 1
    while cursor >= 0:
        body = comment_body(lines[cursor])
        if body is None:
            break
        collected.append(lines[cursor])
        cursor -= 1
    collected.reverse()
    return collected


def links_in_comments(comment_lines):
    paths = []
    for line in comment_lines:
        body = comment_body(line) or ""
        match = re.fullmatch(r"mk-tex:link\s+lean=(\S+)", body)
        if match:
            paths.append(match.group(1))
    return paths


def verification_in_comments(comment_lines):
    fields = None
    for line in comment_lines:
        body = comment_body(line) or ""
        if body.startswith("mk-tex:example-verification"):
            fields = {}
            continue
        if fields is None or body in ("", "---"):
            continue
        if ":" in body:
            key, value = body.split(":", 1)
            fields[key.strip()] = value.strip()
    return fields


def expected_verification(fields):
    status = (fields or {}).get("status", "")
    if status == "verified":
        lean = fields.get("lean", "")
        return f"mklib:example-verification status=verified lean={tex_path_to_new(lean)}"
    if status == "out-of-scope":
        return f"mklib:example-verification status=out-of-scope reason={fields.get('reason', '')}"
    return None


def line_of(text: str, pos: int, base: int) -> int:
    return base + text.count("\n", 0, pos)


def parse_bracket_name(text: str, pos: int):
    while pos < len(text) and text[pos].isspace():
        pos += 1
    if pos >= len(text) or text[pos] != "[":
        return "", pos
    pos += 1
    start = pos
    depth = 1
    while pos < len(text) and depth:
        if text[pos] == "[":
            depth += 1
        elif text[pos] == "]":
            depth -= 1
            if depth == 0:
                return text[start:pos], pos + 1
        pos += 1
    return text[start:], pos


def match_environments(text: str):
    tokens = []
    for match in ENV_TOKEN.finditer(text):
        tokens.append((match.group(1), match.group(2), match.start(), match.end()))
    stack = []
    spans = []
    for kind, name, start, end in tokens:
        if kind == "begin":
            stack.append((name, start, end))
        elif stack:
            opened = stack.pop()
            spans.append({"name": opened[0], "start": opened[1], "content_start": opened[2], "end": end, "inner_end": start})
    return spans


def strip_tex_comments(text: str) -> str:
    out = []
    index = 0
    while index < len(text):
        if text[index] == "\\" and index + 1 < len(text):
            out.append(text[index:index + 2])
            index += 2
            continue
        if text[index] == "%":
            while index < len(text) and text[index] != "\n":
                index += 1
            continue
        out.append(text[index])
        index += 1
    return "".join(out)


def section_bounds(tex: str, start_line: int):
    lines = tex.splitlines()
    if start_line < 1 or start_line > len(lines):
        return None
    end = len(lines)
    for number in range(start_line + 1, len(lines) + 1):
        if re.match(r"\s*\\(section|chapter|part)\b", lines[number - 1]):
            end = number - 1
            break
    body = "\n".join(lines[start_line - 1:end])
    if end < len(lines) or tex.endswith("\n"):
        body += "\n"
    return body, start_line


def parse_section_tex(body: str, base_line: int):
    lines = body.splitlines()
    spans = match_environments(body)
    statements = []
    for span in spans:
        if span["name"] not in STATEMENT_KINDS:
            continue
        if any(other["start"] < span["start"] and other["end"] > span["end"] and other["name"] in STATEMENT_KINDS for other in spans):
            continue
        name, _after = parse_bracket_name(body, span["content_start"])
        inner = body[span["content_start"]:span["inner_end"]]
        label = None
        label_match = LABEL_TOKEN.search(inner)
        if label_match:
            label = label_match.group(1).strip()
        proofs = []
        for other in spans:
            if other["name"] != "proof":
                continue
            if other["start"] >= span["start"] and other["end"] <= span["end"]:
                proof_body = body[other["content_start"]:other["inner_end"]]
                proofs.append({"line": line_of(body, other["start"], base_line), "steps": len(re.findall(r"\\qedstep\b", proof_body))})
        begin_line_index = body.count("\n", 0, span["start"])
        comments = preceding_comments(lines, begin_line_index)
        statements.append(
            {
                "kind": span["name"],
                "name": normalize_tex_name(name),
                "label": label,
                "line": line_of(body, span["start"], base_line),
                "links": links_in_comments(comments),
                "verification": verification_in_comments(comments),
                "proofs": proofs,
            }
        )
    statements.sort(key=lambda item: item["line"])
    opening = None
    for span in spans:
        if span["name"] not in ("para", "upara"):
            continue
        begin_line_index = body.count("\n", 0, span["start"])
        opening = {
            "line": line_of(body, span["start"], base_line),
            "links": links_in_comments(preceding_comments(lines, begin_line_index)),
        }
        break
    stray_links = []
    statement_lines = {item["line"] for item in statements}
    opening_line = opening["line"] if opening else None
    for span in spans:
        if span["name"] in STATEMENT_KINDS:
            continue
        begin_line = line_of(body, span["start"], base_line)
        if begin_line == opening_line:
            continue
        begin_line_index = body.count("\n", 0, span["start"])
        links = links_in_comments(preceding_comments(lines, begin_line_index))
        if links and begin_line not in statement_lines:
            stray_links.append({"line": begin_line, "links": links, "kind": span["name"]})
    loose_links = []
    for index, line in enumerate(lines):
        body_text = comment_body(line) or ""
        if not re.fullmatch(r"mk-tex:link\s+lean=\S+", body_text):
            continue
        cursor = index + 1
        while cursor < len(lines) and comment_body(lines[cursor]) is not None:
            cursor += 1
        target = lines[cursor] if cursor < len(lines) else ""
        begin = re.search(r"\\begin\{([A-Za-z*]+)\}", target)
        if begin is None:
            loose_links.append({"line": base_line + index, "links": links_in_comments([line]), "kind": "text"})
    titled = 0
    for span in spans:
        if span["name"] not in ("para", "upara"):
            continue
        title, _pos = parse_bracket_name(body, span["content_start"])
        if title.strip():
            titled += 1
    plain = strip_tex_comments(body)
    display = len(re.findall(r"\$\$(?:(?!\$\$).)*\$\$", plain, flags=re.S))
    footnotes = len(re.findall(r"\\footnote\b", plain))
    refs = [(match.group(1).strip(), line_of(plain, match.start(), base_line)) for match in REF_TOKEN.finditer(plain)]
    return {
        "statements": statements,
        "opening": opening,
        "stray_links": stray_links + loose_links,
        "titled": titled,
        "display": display,
        "footnotes": footnotes,
        "refs": refs,
    }


def page_blocks(doc):
    content = doc.get("content") if isinstance(doc, dict) else None
    return content if isinstance(content, list) else []


def qed_report(environment):
    content = [node for node in (environment.get("content") or []) if isinstance(node, dict)]
    body = [node for node in content if node.get("type") != "environmentHead"]
    steps = 0
    for node in iter_nodes(environment):
        if node.get("type") == "qed":
            attrs = node.get("attrs") if isinstance(node.get("attrs"), dict) else {}
            if attrs.get("kind") == "step":
                steps += 1
    last = body[-1] if body else None
    ended = False
    if isinstance(last, dict) and last.get("type") == "paragraph":
        inline = [node for node in (last.get("content") or []) if isinstance(node, dict)]
        if inline and inline[-1].get("type") == "qed":
            attrs = inline[-1].get("attrs") if isinstance(inline[-1].get("attrs"), dict) else {}
            ended = attrs.get("kind") == "end"
    return ended, steps


def count_nodes(doc, node_type):
    return sum(1 for node in iter_nodes(doc) if node.get("type") == node_type)


def statement_refs_in(doc):
    refs = []
    for node in iter_nodes(doc):
        if node.get("type") != "statementRef":
            continue
        attrs = node.get("attrs") if isinstance(node.get("attrs"), dict) else {}
        target = attrs.get("target")
        refs.append(target if isinstance(target, str) else "")
    return refs


def headings_in(doc):
    count = 0
    for node in iter_nodes(doc):
        if node.get("type") != "heading":
            continue
        attrs = node.get("attrs") if isinstance(node.get("attrs"), dict) else {}
        level = attrs.get("level", 2)
        if level == 2:
            count += 1
    return count


def deviation_cover(deviations, section_label):
    lines = set()
    modules = set()
    if not isinstance(deviations, list):
        return lines, modules
    for item in deviations:
        if not isinstance(item, dict) or item.get("section") != section_label:
            continue
        if isinstance(item.get("texLine"), int):
            lines.add(item["texLine"])
        module = item.get("module")
        if isinstance(module, str):
            modules.add(norm(module))
    return lines, modules


def covered(severity, message, line, module_path, dev_lines, dev_modules):
    hit = (isinstance(line, int) and line in dev_lines) or (module_path and norm(module_path) in dev_modules)
    if hit and severity == "error":
        return "info", message + " Covered by deviation."
    return severity, message


def emit_fidelity(findings, severity, check, file, where, message, line, module_path, dev_lines, dev_modules):
    severity, message = covered(severity, message, line, module_path, dev_lines, dev_modules)
    add(findings, severity, check, file, where, message)


def check_fidelity(root: Path, ledger, section_label: str):
    findings = []
    outline = ledger.get("outline") if isinstance(ledger.get("outline"), list) else []
    labels = ledger.get("labels") if isinstance(ledger.get("labels"), dict) else {}
    modules = ledger.get("modules") if isinstance(ledger.get("modules"), dict) else {}
    source = ledger.get("source") if isinstance(ledger.get("source"), dict) else {}
    dev_lines, dev_modules = deviation_cover(ledger.get("deviations"), section_label)
    entry = None
    notebook_id = None
    for item in outline:
        if not isinstance(item, dict):
            continue
        if item.get("kind") == "part" and isinstance(item.get("notebook"), str):
            notebook_id = item["notebook"]
        if item.get("texLabel") == section_label:
            entry = item
            break
    if entry is None:
        return None, f"unknown section label {section_label}"
    if entry.get("status") != "migrated" or not isinstance(entry.get("page"), str):
        return None, f"section {section_label} is not migrated"
    page_id = entry["page"]
    repo = source.get("repo") if isinstance(source.get("repo"), str) else ""
    tex_rel = source.get("tex") if isinstance(source.get("tex"), str) else ""
    if not repo or not tex_rel:
        return None, "the ledger source has no repository or manuscript"
    tex_path = Path(repo) / tex_rel
    if not tex_path.is_file():
        return None, f"manuscript {tex_path} is missing"
    try:
        tex = tex_path.read_text(encoding="utf-8")
    except OSError as exc:
        return None, f"manuscript could not be read ({exc})"
    start = entry.get("texLine")
    if not isinstance(start, int):
        return None, f"section {section_label} has no TeX line"
    bounded = section_bounds(tex, start)
    if bounded is None:
        return None, f"section line {start} is outside the manuscript"
    body, base = bounded
    parsed = parse_section_tex(body, base)
    doc, page_path, error = load_page_doc(root, notebook_id, page_id)
    if error:
        return None, f"page {notebook_id}/{page_id} {error}"
    try:
        page_file = page_path.resolve().relative_to(root.resolve()).as_posix()
    except ValueError:
        page_file = page_path.as_posix()
    tex_file = tex_rel
    blocks = page_blocks(doc)
    page_statements = [node for node in blocks if isinstance(node, dict) and node.get("type") == "statement"]
    tex_statements = parsed["statements"]

    def expected_id(statement):
        label = statement.get("label")
        if not label:
            return None
        info = labels.get(label)
        if isinstance(info, dict) and isinstance(info.get("statement"), str):
            return info["statement"]
        return None

    tex_keys = []
    for statement in tex_statements:
        tex_keys.append((statement["kind"], statement["name"], expected_id(statement)))
    page_keys = []
    for node in page_statements:
        attrs = node.get("attrs") if isinstance(node.get("attrs"), dict) else {}
        page_keys.append((attrs.get("kind") or "", statement_plain_name(node), attrs.get("id") if isinstance(attrs.get("id"), str) else ""))
    if tex_keys != page_keys:
        def sort_key(item):
            return tuple("" if part is None else part for part in item)

        if len(tex_keys) == len(page_keys) and sorted(tex_keys, key=sort_key) == sorted(page_keys, key=sort_key):
            emit_fidelity(
                findings, "error", "fidelity-statement", tex_file, f"line {tex_statements[0]['line']}",
                f"The statements of {section_label} are reordered relative to the TeX.",
                tex_statements[0]["line"], None, dev_lines, dev_modules,
            )
        else:
            for index in range(min(len(tex_statements), len(page_statements))):
                tex_statement = tex_statements[index]
                node = page_statements[index]
                attrs = node.get("attrs") if isinstance(node.get("attrs"), dict) else {}
                where = f"line {tex_statement['line']}"
                if (attrs.get("kind") or "") != tex_statement["kind"]:
                    emit_fidelity(
                        findings, "error", "fidelity-statement", tex_file, where,
                        f"Statement {index + 1} has kind {attrs.get('kind') or '(none)'} on the page and kind {tex_statement['kind']} in the TeX.",
                        tex_statement["line"], None, dev_lines, dev_modules,
                    )
                page_name = statement_plain_name(node)
                if page_name != tex_statement["name"]:
                    emit_fidelity(
                        findings, "error", "fidelity-statement", tex_file, where,
                        f"Statement {index + 1} is named {page_name!r} on the page and {tex_statement['name']!r} in the TeX.",
                        tex_statement["line"], None, dev_lines, dev_modules,
                    )
                wanted = expected_id(tex_statement)
                got = attrs.get("id") if isinstance(attrs.get("id"), str) else ""
                if tex_statement.get("label") and wanted != got:
                    emit_fidelity(
                        findings, "error", "fidelity-statement", tex_file, where,
                        f"Label {tex_statement['label']} maps to {wanted or '(absent)'} and the page statement has id {got or '(empty)'}.",
                        tex_statement["line"], None, dev_lines, dev_modules,
                    )
            for statement in tex_statements[len(page_statements):]:
                emit_fidelity(
                    findings, "error", "fidelity-statement", tex_file, f"line {statement['line']}",
                    f"The TeX {statement['kind']} at line {statement['line']} has no statement on the page.",
                    statement["line"], None, dev_lines, dev_modules,
                )
            for node in page_statements[len(tex_statements):]:
                attrs = node.get("attrs") if isinstance(node.get("attrs"), dict) else {}
                emit_fidelity(
                    findings, "error", "fidelity-statement", page_file, attrs.get("id") or "",
                    f"The page has an extra {attrs.get('kind') or 'statement'} {attrs.get('id') or '(empty)'} that the section lacks.",
                    None, None, dev_lines, dev_modules,
                )

    page_by_id = {}
    for index, node in enumerate(blocks):
        if not isinstance(node, dict) or node.get("type") != "statement":
            continue
        attrs = node.get("attrs") if isinstance(node.get("attrs"), dict) else {}
        sid = attrs.get("id")
        if isinstance(sid, str):
            page_by_id[sid] = (index, node)
    used_proofs = set()
    for statement in tex_statements:
        wanted = expected_id(statement)
        located = page_by_id.get(wanted) if wanted else None
        for offset, proof in enumerate(statement["proofs"]):
            if located is None:
                emit_fidelity(
                    findings, "error", "fidelity-proof", tex_file, f"line {proof['line']}",
                    f"The proof at line {proof['line']} has no corresponding statement on the page.",
                    proof["line"], None, dev_lines, dev_modules,
                )
                continue
            index, _node = located
            proof_index = index + 1 + offset
            environment = blocks[proof_index] if proof_index < len(blocks) else None
            attrs = environment.get("attrs") if isinstance(environment, dict) and isinstance(environment.get("attrs"), dict) else {}
            if not isinstance(environment, dict) or environment.get("type") != "environment" or attrs.get("kind") != "proof":
                emit_fidelity(
                    findings, "error", "fidelity-proof", page_file, wanted or "",
                    f"The proof at TeX line {proof['line']} is not an environment of kind proof directly after statement {wanted}.",
                    proof["line"], None, dev_lines, dev_modules,
                )
                continue
            used_proofs.add(proof_index)
            ended, steps = qed_report(environment)
            if not ended:
                emit_fidelity(
                    findings, "error", "fidelity-proof", page_file, wanted or "",
                    f"The proof after statement {wanted} does not end its last paragraph with a qed of kind end.",
                    proof["line"], None, dev_lines, dev_modules,
                )
            if steps != proof["steps"]:
                emit_fidelity(
                    findings, "error", "fidelity-proof", page_file, wanted or "",
                    f"The proof after statement {wanted} has {steps} qed step mark(s) and the TeX has {proof['steps']} \\qedstep.",
                    proof["line"], None, dev_lines, dev_modules,
                )
    for index, block in enumerate(blocks):
        if index in used_proofs or not isinstance(block, dict) or block.get("type") != "environment":
            continue
        attrs = block.get("attrs") if isinstance(block.get("attrs"), dict) else {}
        if attrs.get("kind") == "proof":
            emit_fidelity(
                findings, "error", "fidelity-proof", page_file, f"block {index}",
                "The page has a proof environment that the section does not.",
                None, None, dev_lines, dev_modules,
            )

    first_label = next((item.get("texLabel") for item in outline if isinstance(item, dict) and item.get("kind") == "section"), None)
    opening = parsed["opening"]
    if section_label == first_label:
        wanted = workspace_tex_paths()
        got = opening["links"] if opening else []
        if got != wanted:
            line = opening["line"] if opening else base
            emit_fidelity(
                findings, "error", "fidelity-link", tex_file, f"line {line}",
                f"The link lines above the opening paragraph are {got or '(none)'} and the workspace list is {wanted}.",
                line, None, dev_lines, dev_modules,
            )
        for node in iter_nodes(doc):
            for path in link_paths_of(node):
                if norm(path) in {norm(tex_path_to_new(item)) for item in wanted}:
                    emit_fidelity(
                        findings, "error", "fidelity-link", page_file, path,
                        f"The workspace module {path} is named by a page comment.",
                        None, None, dev_lines, dev_modules,
                    )
    elif opening and opening["links"]:
        emit_fidelity(
            findings, "error", "fidelity-link", tex_file, f"line {opening['line']}",
            f"Link lines {', '.join(opening['links'])} stand above a paragraph, which is not a statement.",
            opening["line"], None, dev_lines, dev_modules,
        )
    for stray in parsed["stray_links"]:
        emit_fidelity(
            findings, "error", "fidelity-link", tex_file, f"line {stray['line']}",
            f"Link lines {', '.join(stray['links'])} stand above a {stray['kind']}, which is not a statement.",
            stray["line"], None, dev_lines, dev_modules,
        )
    for statement in tex_statements:
        wanted_links = [tex_path_to_new(path) for path in statement["links"]]
        node = page_by_id.get(expected_id(statement) or "")
        got_links = link_paths_of(node[1]) if node else []
        if wanted_links != got_links:
            emit_fidelity(
                findings, "error", "fidelity-link", tex_file, f"line {statement['line']}",
                f"Statement {statement.get('label') or statement['kind']} links {wanted_links or '(none)'} in the TeX and {got_links or '(none)'} on the page.",
                statement["line"], None, dev_lines, dev_modules,
            )
        if statement["verification"] is not None:
            expected = expected_verification(statement["verification"])
            got = verification_comments_of(node[1]) if node else []
            if expected is None or got != [expected]:
                emit_fidelity(
                    findings, "error", "fidelity-link", tex_file, f"line {statement['line']}",
                    f"The example-verification above {statement.get('label') or statement['kind']} is {got or '(none)'} on the page and {expected or '(unreadable)'} in the TeX.",
                    statement["line"], None, dev_lines, dev_modules,
                )

    if count_nodes(doc, "blockMath") != parsed["display"]:
        emit_fidelity(
            findings, "error", "fidelity-count", tex_file, section_label,
            f"The section has {parsed['display']} display formula(s) and the page has {count_nodes(doc, 'blockMath')} blockMath node(s).",
            base, None, dev_lines, dev_modules,
        )
    statement_labels = set(labels)
    tex_refs = [labels[label]["statement"] for label, _line in parsed["refs"] if label in statement_labels and isinstance(labels[label], dict) and isinstance(labels[label].get("statement"), str)]
    page_refs = statement_refs_in(doc)
    if tex_refs != page_refs:
        emit_fidelity(
            findings, "error", "fidelity-count", tex_file, section_label,
            f"Statement references are {tex_refs or '(none)'} in the TeX and {page_refs or '(none)'} on the page.",
            base, None, dev_lines, dev_modules,
        )
    if headings_in(doc) != parsed["titled"]:
        emit_fidelity(
            findings, "error", "fidelity-count", tex_file, section_label,
            f"The section has {parsed['titled']} titled paragraph(s) and the page has {headings_in(doc)} level-2 heading(s).",
            base, None, dev_lines, dev_modules,
        )
    if count_nodes(doc, "footnote") != parsed["footnotes"]:
        emit_fidelity(
            findings, "error", "fidelity-count", tex_file, section_label,
            f"The section has {parsed['footnotes']} footnote(s) and the page has {count_nodes(doc, 'footnote')} footnote node(s).",
            base, None, dev_lines, dev_modules,
        )

    section_labels = {section_label}
    section_labels.update(statement["label"] for statement in tex_statements if statement.get("label"))
    for old_key, module in modules.items():
        if not isinstance(module, dict) or module.get("label") not in section_labels:
            continue
        new_path = module.get("path") if isinstance(module.get("path"), str) else ""
        source_file = Path(repo) / old_key if isinstance(old_key, str) else None
        new_file = root / new_path if new_path else None
        if source_file is None or not source_file.is_file() or new_file is None or not new_file.is_file():
            emit_fidelity(
                findings, "error", "fidelity-lean", new_path or str(old_key), old_key if isinstance(old_key, str) else "",
                f"Module {old_key} cannot be compared because a source or destination file is missing.",
                None, new_path, dev_lines, dev_modules,
            )
            continue
        try:
            source_text = source_file.read_text(encoding="utf-8")
            new_text = new_file.read_text(encoding="utf-8")
        except (OSError, UnicodeError) as exc:
            emit_fidelity(
                findings, "error", "fidelity-lean", new_path, old_key,
                f"Module {old_key} could not be read ({exc}).",
                None, new_path, dev_lines, dev_modules,
            )
            continue
        source_body = strip_leading_header(source_text).replace("MkTex", "MkLib")
        new_body = strip_leading_header(new_text)
        if lean_code_only(source_body) != lean_code_only(new_body):
            emit_fidelity(
                findings, "error", "fidelity-lean", new_path, old_key,
                f"The code of {new_path}, outside comments, differs from {old_key} after the header is removed and MkTex is renamed to MkLib.",
                None, new_path, dev_lines, dev_modules,
            )
        elif source_body != new_body:
            changed = [
                str(index + 1)
                for index, (old_line, new_line) in enumerate(zip(source_body.splitlines(), new_body.splitlines()))
                if old_line != new_line
            ]
            add(
                findings, "info", "fidelity-lean", new_path, old_key,
                f"Only comments of {new_path} differ from {old_key} (body lines {', '.join(changed) or 'beyond the shorter file'}); the Lean step allows a TeX mention in a comment to be replaced or removed.",
            )
        recorded = module.get("sourceSha256")
        digest = sha256(source_file)
        if not isinstance(recorded, str) or digest.lower() != recorded.lower():
            add(
                findings, "info", "fidelity-lean", old_key if isinstance(old_key, str) else new_path, "",
                f"The source of {old_key} has changed since its migration (recorded {recorded or '(none)'}, current {digest}).",
            )
    findings.sort(key=lambda item: (SEVERITY_RANK.get(item["severity"], 9), str(item["check"]), item["file"], item["where"], item["message"]))
    return findings, None


def lean_code_only(text: str) -> str:
    """Return the Lean source without comments, with whitespace runs collapsed."""
    out = []
    i, n, depth = 0, len(text), 0
    while i < n:
        if depth:
            if text.startswith("/-", i):
                depth, i = depth + 1, i + 2
            elif text.startswith("-/", i):
                depth, i = depth - 1, i + 2
            else:
                i += 1
            continue
        if text.startswith("/-", i):
            depth, i = 1, i + 2
            out.append(" ")
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = n if end < 0 else end
        elif text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            out.append(text[i : j + 1])
            i = j + 1
        else:
            out.append(text[i])
            i += 1
    return " ".join("".join(out).split())


def coverage_warnings(root: Path, ledger, ledger_file):
    findings = []
    labels = ledger.get("labels") if isinstance(ledger.get("labels"), dict) else {}
    reviews = ledger.get("reviews") if isinstance(ledger.get("reviews"), dict) else {}
    nodes = {}
    notebooks = set()
    for info in labels.values():
        if isinstance(info, dict) and isinstance(info.get("notebook"), str):
            notebooks.add(info["notebook"])
    for key in reviews:
        if isinstance(key, str) and "/" in key:
            notebooks.add(key.split("/", 1)[0])
    for notebook_id in notebooks:
        for sid, node in load_notebook_statements(root, notebook_id).items():
            nodes[(notebook_id, sid)] = node
    for label, info in labels.items():
        if not isinstance(info, dict) or info.get("status") != "migrated":
            continue
        if label_kind(label) not in THEORY_KINDS:
            continue
        notebook_id = info.get("notebook")
        sid = info.get("statement")
        if not isinstance(notebook_id, str) or not isinstance(sid, str):
            continue
        node = nodes.get((notebook_id, sid))
        if node is None or not link_paths_of(node):
            continue
        anchor = f"{notebook_id}/{sid}"
        review = reviews.get(anchor)
        if not isinstance(review, dict):
            add(findings, "warning", "coverage-unreviewed", ledger_file, anchor, f"Migrated theory-node {label} ({anchor}) has a Lean link and no coverage review.")
            continue
        if review.get("verdict") == "fail":
            listed = review.get("findings") if isinstance(review.get("findings"), list) else []
            text = "; ".join(str(item) for item in listed) or "(no findings recorded)"
            add(findings, "warning", "coverage-open", ledger_file, anchor, f"The coverage review of {anchor} failed: {text}.")
        changes = []
        if review.get("statementSha256") != statement_sha256(node):
            changes.append("the statement")
        live_paths = link_paths_of(node)
        recorded = review.get("modules") if isinstance(review.get("modules"), dict) else {}
        if set(recorded) != set(live_paths):
            changes.append("the set of linked modules")
        else:
            for path, digest in recorded.items():
                file = root / path
                if not file.is_file() or not isinstance(digest, str) or sha256(file).lower() != digest.lower():
                    changes.append(path)
        if changes:
            add(findings, "warning", "coverage-stale", ledger_file, anchor, f"The coverage review of {anchor} is stale: {', '.join(changes)} changed.")
    for key in reviews:
        if not isinstance(key, str) or "/" not in key:
            continue
        notebook_id, sid = key.split("/", 1)
        if (notebook_id, sid) not in nodes:
            add(findings, "warning", "coverage-orphan", ledger_file, key, f"The coverage review {key} names a statement that is not in the workspace.")
    return findings


def record_review(root: Path, ledger_path: Path, ledger, anchor: str, verdict: str, finding_text):
    if not re.fullmatch(r"[A-Za-z0-9_-]{21}/[A-Za-z0-9_-]{21}", anchor):
        return 2, f"setup error: {anchor} is not a notebook/statement anchor"
    if verdict == "fail" and not finding_text:
        return 2, "setup error: --verdict fail requires at least one --finding"
    notebook_id, sid = anchor.split("/", 1)
    node = load_notebook_statements(root, notebook_id).get(sid)
    if node is None:
        return 2, f"setup error: statement {anchor} does not exist"
    paths = link_paths_of(node)
    if not paths:
        return 2, f"setup error: statement {anchor} has no mklib:link lean= comment"
    modules = {}
    for path in paths:
        file = root / path
        if not file.is_file():
            return 2, f"setup error: linked module {path} is missing"
        modules[path] = sha256(file)
    label = None
    labels = ledger.get("labels") if isinstance(ledger.get("labels"), dict) else {}
    for key, info in labels.items():
        if isinstance(info, dict) and info.get("notebook") == notebook_id and info.get("statement") == sid:
            label = key
            break
    entry = {
        "label": label,
        "verdict": verdict,
        "findings": list(finding_text),
        "reviewed": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "statementSha256": statement_sha256(node),
        "modules": modules,
    }
    reviews = ledger.get("reviews")
    if not isinstance(reviews, dict):
        reviews = {}
        ledger["reviews"] = reviews
    reviews[anchor] = entry
    ledger_path.write_text(json.dumps(ledger, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(entry, ensure_ascii=False, indent=2))
    return 0, None


def reconcile(ledger, inventory, ledger_file):
    findings = []
    outline = ledger.get("outline")
    labels = ledger.get("labels") if isinstance(ledger.get("labels"), dict) else {}
    modules = ledger.get("modules") if isinstance(ledger.get("modules"), dict) else {}
    source = ledger.get("source") if isinstance(ledger.get("source"), dict) else {}
    _by_label, rows = index_outline(outline if isinstance(outline, list) else [])
    statements = index_statements(inventory)
    pages = known_pages(inventory)
    live_modules = inventory.get("modules") if isinstance(inventory.get("modules"), dict) else {}

    if not isinstance(ledger.get("outline"), list):
        add(findings, "error", "outline", ledger_file, "outline", "The ledger outline is not a list.")
    if not isinstance(ledger.get("labels"), dict):
        add(findings, "error", "label", ledger_file, "labels", "The ledger labels object is missing.")
    if not isinstance(ledger.get("modules"), dict):
        add(findings, "error", "module-path", ledger_file, "modules", "The ledger modules object is missing.")

    counts = Counter()
    without_status = 0
    for index, entry, notebook_id in rows:
        status = entry.get("status")
        if isinstance(status, str):
            counts[status] += 1
        else:
            without_status += 1
        if status != "migrated" or entry.get("kind") == "part":
            continue
        page = entry.get("page")
        label = entry.get("texLabel") if isinstance(entry.get("texLabel"), str) else f"outline[{index}]"
        if not isinstance(page, str) or (notebook_id, page) not in pages:
            shown_page = page if isinstance(page, str) else "(none)"
            shown_notebook = notebook_id or "(none)"
            add(
                findings,
                "error",
                "outline",
                ledger_file,
                label,
                f"Outline entry {label} has status migrated, but page {shown_page} does not exist in notebook {shown_notebook}.",
            )

    count_text = ", ".join(f"{key}={counts[key]}" for key in sorted(counts)) or "none"
    add(
        findings,
        "info",
        "outline-counts",
        ledger_file,
        "outline",
        f"Outline entries by status: {count_text}. Entries without a status: {without_status}.",
    )

    paths_by_label = defaultdict(set)
    for old_key, module in modules.items():
        if isinstance(module, dict) and isinstance(module.get("label"), str) and isinstance(module.get("path"), str):
            paths_by_label[module["label"]].add(norm(module["path"]))

    for label, info in labels.items():
        where = label if isinstance(label, str) else "(label)"
        if not isinstance(info, dict):
            add(findings, "error", "label", ledger_file, where, f"Label {where} is not an object.")
            continue
        notebook_id = info.get("notebook")
        sid = info.get("statement")
        status = info.get("status")
        anchor = (notebook_id, sid) if isinstance(notebook_id, str) and isinstance(sid, str) else None
        live = statements.get(anchor) if anchor else None
        if status == "migrated":
            if live is None:
                shown = sid if isinstance(sid, str) else "(none)"
                shown_notebook = notebook_id if isinstance(notebook_id, str) else "(none)"
                add(
                    findings,
                    "error",
                    "label",
                    ledger_file,
                    where,
                    f"Label {where} has status migrated, but statement {shown} is not in notebook {shown_notebook} (deleted or moved by the human?).",
                )
            elif label_kind(where) in THEORY_KINDS:
                live_paths = live_link_paths(live)
                expected = paths_by_label.get(where, set())
                if live_paths != expected:
                    add(
                        findings,
                        "warning",
                        "lean-set",
                        ledger_file,
                        where,
                        "Label "
                        + where
                        + " is a migrated theory-node, but its live mklib:link paths {"
                        + ", ".join(sorted(live_paths))
                        + "} differ from the ledger modules {"
                        + ", ".join(sorted(expected))
                        + "}.",
                    )
        elif status == "reserved":
            if live is not None:
                add(
                    findings,
                    "warning",
                    "reserved-stale",
                    ledger_file,
                    where,
                    f"Statement {sid} is present in notebook {notebook_id} while the ledger still marks {where} as reserved.",
                )
            else:
                shown = sid if isinstance(sid, str) else "(none)"
                add(
                    findings,
                    "info",
                    "reserved-unused",
                    ledger_file,
                    where,
                    f"Reserved label {where} (statement {shown}) is not yet used.",
                )

    repo = source.get("repo") if isinstance(source.get("repo"), str) else ""
    commit = source.get("commit") if isinstance(source.get("commit"), str) else ""
    for old_key, module in modules.items():
        where = old_key if isinstance(old_key, str) else "(module)"
        if not isinstance(module, dict):
            add(findings, "error", "module-path", ledger_file, where, f"Module {where} is not an object.")
            continue
        new_path = module.get("path") if isinstance(module.get("path"), str) else ""
        if not new_path:
            add(findings, "error", "module-path", ledger_file, where, f"Module {where} has no new path.")
            continue
        live = live_modules.get(new_path)
        if live is None:
            # A lexical mismatch of "./" still counts as the same module.
            for candidate, record in live_modules.items():
                if norm(candidate) == norm(new_path):
                    live = record
                    break
        root = workspace_root()
        full = root / new_path
        if module.get("marker") in ("page", "foundation"):
            add(
                findings,
                "error",
                "module-marker",
                new_path or ledger_file,
                where,
                f"Module {where} has ledger marker {module.get('marker')}, which is abolished. A workspace module uses marker workspace.",
            )
        if not full.is_file():
            add(
                findings,
                "error",
                "module-path",
                new_path,
                where,
                f"Module {where} records path {new_path}, which is missing.",
            )
        elif module.get("marker") not in ("page", "foundation"):
            exp_kind, exp_value = expected_anchor(module, labels)
            got_kind = live.get("kind") if isinstance(live, dict) else None
            got_value = live.get("value") if isinstance(live, dict) else None
            if got_kind != exp_kind or got_value != exp_value:
                add(
                    findings,
                    "error",
                    "module-marker",
                    new_path,
                    where,
                    f"Module {where} has header {marker_text(got_kind, got_value)}, but the ledger expects {marker_text(exp_kind, exp_value)}.",
                )
        if module.get("marker") == "pending":
            label = module.get("label")
            info = labels.get(label) if isinstance(label, str) else None
            if isinstance(info, dict) and info.get("status") == "migrated":
                add(
                    findings,
                    "error",
                    "pending-migrated",
                    new_path or ledger_file,
                    where,
                    f"Module {where} is still pending for {label}, whose status is migrated; the header should now be node=.",
                )
        if isinstance(old_key, str) and repo:
            source_file = Path(repo) / old_key
            recorded = module.get("sourceSha256")
            recorded_text = recorded.lower() if isinstance(recorded, str) else ""
            if not source_file.is_file():
                add(
                    findings,
                    "warning",
                    "source-hash",
                    old_key,
                    where,
                    f"Source file {old_key} is missing, so its SHA-256 cannot match the recorded sourceSha256.",
                )
            else:
                try:
                    digest = sha256(source_file)
                except OSError as exc:
                    add(
                        findings,
                        "warning",
                        "source-hash",
                        old_key,
                        where,
                        f"Source file {old_key} could not be hashed ({exc}).",
                    )
                else:
                    if digest.lower() != recorded_text:
                        add(
                            findings,
                            "warning",
                            "source-hash",
                            old_key,
                            where,
                            f"Source file {old_key} has SHA-256 {digest}, which differs from the recorded sourceSha256 {recorded_text or '(none)'}.",
                        )
        elif isinstance(old_key, str) and not repo:
            add(
                findings,
                "warning",
                "source-hash",
                old_key,
                where,
                f"The ledger has no source.repo, so {old_key} cannot be hashed.",
            )

    ledger_paths = set()
    for module in modules.values():
        if isinstance(module, dict) and isinstance(module.get("path"), str):
            ledger_paths.add(norm(module["path"]))
    for path in sorted(live_modules):
        if norm(path) not in ledger_paths:
            add(
                findings,
                "info",
                "unlisted-module",
                path,
                "",
                f"Lean module {path} is not in the ledger.",
            )

    if repo:
        try:
            proc = subprocess.run(
                ["git", "-C", repo, "rev-parse", "HEAD"],
                capture_output=True,
                text=True,
            )
        except OSError as exc:
            add(findings, "info", "source-commit", repo, "source.commit", f"The source HEAD could not be read ({exc}).")
        else:
            if proc.returncode != 0:
                detail = (proc.stderr or proc.stdout or "git failed").strip()
                add(findings, "info", "source-commit", repo, "source.commit", f"The source HEAD could not be read ({detail}).")
            else:
                head = proc.stdout.strip()
                if head != commit:
                    add(
                        findings,
                        "info",
                        "source-commit",
                        repo,
                        "source.commit",
                        f"Source HEAD {head} differs from ledger source.commit {commit or '(none)'}.",
                    )
    else:
        add(findings, "info", "source-commit", ledger_file, "source.commit", "The ledger has no source.repo, so HEAD was not compared.")

    findings.extend(coverage_warnings(workspace_root(), ledger, ledger_file))
    findings.sort(key=lambda item: (SEVERITY_RANK.get(item["severity"], 9), str(item["check"]), item["file"], item["where"], item["message"]))
    return findings


def emit_text(findings):
    if not findings:
        print("No findings.")
    for severity in ("error", "warning", "info"):
        group = [finding for finding in findings if finding["severity"] == severity]
        if not group:
            continue
        print(f"{severity} ({len(group)})")
        for finding in group:
            where = f" [{finding['where']}]" if finding["where"] else ""
            location = finding["file"] or "(ledger)"
            print(f"  {finding['check']}: {location}{where}: {finding['message']}")
    errors = sum(1 for finding in findings if finding["severity"] == "error")
    warnings = sum(1 for finding in findings if finding["severity"] == "warning")
    infos = sum(1 for finding in findings if finding["severity"] == "info")
    print(f"{errors} error(s), {warnings} warning(s), {infos} info(s).")


def run(argv=None):
    parser = argparse.ArgumentParser(description="Compare the migration ledger with the workspace and the source.")
    parser.add_argument("--json", action="store_true", help="print findings as JSON")
    parser.add_argument("--ledger", type=Path, default=None, help="path to ledger.json (default: beside this skill)")
    parser.add_argument("--section", default=None, help="fidelity check of one migrated section label")
    parser.add_argument("--record-review", default=None, help="notebook/statement anchor to record a coverage review for")
    parser.add_argument("--verdict", choices=("pass", "fail"), default=None)
    parser.add_argument("--finding", action="append", default=[], help="one coverage finding; repeat for several")
    args = parser.parse_args(argv)

    root = workspace_root()
    if not root.is_dir():
        print(f"setup error: workspace root {root} is not a directory", file=sys.stderr)
        return 2
    ledger_path = args.ledger if args.ledger is not None else Path(__file__).resolve().parent.parent / "ledger.json"
    ledger, error = load_ledger(ledger_path)
    if error is not None:
        print(f"setup error: {ledger_path} {error}", file=sys.stderr)
        return 2
    if args.record_review or args.verdict:
        if not args.record_review or not args.verdict:
            print("setup error: --record-review and --verdict are used together", file=sys.stderr)
            return 2
        if args.section:
            print("setup error: --record-review and --section are separate commands", file=sys.stderr)
            return 2
        code, message = record_review(root, ledger_path, ledger, args.record_review, args.verdict, args.finding)
        if message:
            print(message, file=sys.stderr)
        return code
    if args.section:
        findings, error = check_fidelity(root, ledger, args.section)
        if error:
            print(f"setup error: {error}", file=sys.stderr)
            return 2
        if args.json:
            json.dump({"findings": findings}, sys.stdout, ensure_ascii=False, indent=2)
            sys.stdout.write("\n")
        else:
            emit_text(findings)
        return 1 if any(item["severity"] == "error" for item in findings) else 0
    inventory, error = run_check(root)
    if error is not None:
        print(f"setup error: {error}", file=sys.stderr)
        return 2

    try:
        ledger_file = ledger_path.resolve().relative_to(root.resolve()).as_posix()
    except ValueError:
        ledger_file = ledger_path.as_posix()
    findings = reconcile(ledger, inventory, ledger_file)
    if args.json:
        json.dump({"findings": findings}, sys.stdout, ensure_ascii=False, indent=2)
        sys.stdout.write("\n")
    else:
        emit_text(findings)
    if any(finding["severity"] == "error" for finding in findings):
        return 1
    return 0


def main(argv=None):
    try:
        return run(argv)
    except SystemExit:
        raise
    except Exception as exc:
        print(f"setup error: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
