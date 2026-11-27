#!/usr/bin/env python3
"""Check pages and Lean headers of a Phereclus workspace. Read-only.

    python3 .agents/skills/user/library-check/scripts/check.py
    python3 .agents/skills/user/library-check/scripts/check.py --inventory
    python3 .agents/skills/user/library-check/scripts/check.py --json

Exit 0 when there is no error, 1 when there is at least one error, and 2 on a
setup error. Warnings do not change the exit code. The workspace is the
directory five levels above this file.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
from pathlib import Path

ID_RE = re.compile(r"^[A-Za-z0-9_-]{21}$")
ANCHOR_RE = r"[A-Za-z0-9_-]{21}/[A-Za-z0-9_-]{21}"
THEORY_KINDS = {"axiom", "definition", "theorem", "lemma", "corollary"}

# The closed list of workspace modules. See .agents/rules/user/theory-node.md § Pairing.
WORKSPACE_MODULES = (
    "assets/lean/MkLib/Primitives.lean",
    "assets/lean/MkLib/IsElement.lean",
    "assets/lean/MkLib/MemImpliesIsElement.lean",
)

LINK_RE = re.compile(r"^mklib:link lean=(\S+)$")
EX_VER_RE = re.compile(r"^mklib:example-verification status=verified lean=(\S+)$")
EX_OOS_RE = re.compile(r"^mklib:example-verification status=out-of-scope reason=(.+)$")

MARKER_RES = (
    ("node", re.compile(rf"^mklib:link node=({ANCHOR_RE})$")),
    ("pending", re.compile(r"^mklib:link pending=(.+)$")),
    ("companion", re.compile(r"^mklib:companion of=(\S+)$")),
    ("example-verification", re.compile(rf"^mklib:example-verification status=verified node=({ANCHOR_RE})$")),
    ("workspace", re.compile(r"^mklib:link (workspace)$")),
)

SEVERITY_RANK = {"error": 0, "warning": 1, "info": 2}


def workspace_root() -> Path:
    return Path(__file__).resolve().parents[5]


def rel_of(root: Path, path: Path) -> str:
    try:
        return path.resolve().relative_to(root.resolve()).as_posix()
    except ValueError:
        return path.as_posix()


def is_real_dir(path: Path) -> bool:
    return path.is_dir() and not path.is_symlink()


def is_real_file(path: Path) -> bool:
    return path.is_file() and not path.is_symlink()


def read_json(path: Path):
    try:
        return json.loads(path.read_text(encoding="utf-8")), None
    except OSError as exc:
        return None, f"could not be read ({exc})"
    except json.JSONDecodeError as exc:
        return None, f"is not valid JSON ({exc})"


def canonical_rel(path: str) -> str:
    parts = []
    for part in path.replace("\\", "/").split("/"):
        if part in ("", "."):
            continue
        if part == ".." and parts:
            parts.pop()
            continue
        if part == "..":
            continue
        parts.append(part)
    return "/".join(parts)


def is_workspace_module(path: str) -> bool:
    return canonical_rel(path) in {canonical_rel(item) for item in WORKSPACE_MODULES}


def safe_under(root: Path, rel: str) -> Path | None:
    if not rel or rel.startswith("/") or "\\" in rel:
        return None
    full = (root / rel).resolve()
    try:
        full.relative_to(root.resolve())
    except ValueError:
        return None
    return full


def excerpt(text: str, start: int, end: int, radius: int = 16) -> str:
    left = max(0, start - radius)
    right = min(len(text), end + radius)
    frag = text[left:right].replace("\n", "\\n")
    if left > 0:
        frag = "…" + frag
    if right < len(text):
        frag = frag + "…"
    return frag


def scan_typography(text: str):
    """Yield (severity, label, start, end) for each typography offence."""
    i = 0
    n = len(text)
    while i < n:
        if text.startswith("''", i):
            yield ("error", "a TeX closing quote ''", i, i + 2)
            i += 2
            continue
        if text.startswith("--", i):
            j = i + 2
            while j < n and text[j] == "-":
                j += 1
            yield ("error", "a TeX dash --", i, j)
            i = j
            continue
        char = text[i]
        if char == '"':
            yield ("error", "a straight double quote", i, i + 1)
        elif char == "`":
            yield ("error", "a backtick", i, i + 1)
        elif char == "~":
            yield ("error", "a tilde ~", i, i + 1)
        elif char == "$":
            yield ("error", "a dollar sign $", i, i + 1)
        elif char == "\\":
            match = re.match(r"\\[A-Za-z]+", text[i:])
            if match:
                command = match.group(0)
                yield ("error", f"a TeX command {command}", i, i + len(command))
                i += len(command)
                continue
        elif char == "'":
            yield ("warning", "an ASCII apostrophe", i, i + 1)
        i += 1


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


def check_typography_string(findings, text, file, where):
    if not isinstance(text, str) or text == "":
        return
    for severity, label, start, end in scan_typography(text):
        add(
            findings,
            severity,
            4,
            file,
            where,
            f"Text contains {label}: {excerpt(text, start, end)}",
        )


def walk_typography(findings, node, file, path, in_code):
    if not isinstance(node, dict):
        return
    node_type = node.get("type")
    if node_type == "codeBlock":
        in_code = True
    if node_type == "text" and not in_code:
        marks = node.get("marks") or []
        coded = any(isinstance(mark, dict) and mark.get("type") == "code" for mark in marks)
        if not coded:
            check_typography_string(findings, node.get("text", ""), file, f"{path}.text")
    if node_type == "footnote" and not in_code:
        attrs = node.get("attrs") if isinstance(node.get("attrs"), dict) else {}
        check_typography_string(findings, attrs.get("text", ""), file, f"{path}.attrs.text")
    content = node.get("content")
    if isinstance(content, list):
        child_code = in_code
        for index, child in enumerate(content):
            walk_typography(findings, child, file, f"{path}.content[{index}]", child_code)


def plain_name(node):
    content = node.get("content") if isinstance(node, dict) else None
    if not isinstance(content, list):
        return ""
    parts = []
    for child in content:
        if isinstance(child, dict) and child.get("type") == "text" and isinstance(child.get("text"), str):
            parts.append(child["text"])
    return "".join(parts)


def classify_comment(text):
    if not isinstance(text, str) or not text.startswith("mklib:"):
        return ("note",)
    match = LINK_RE.fullmatch(text)
    if match:
        return ("link", match.group(1))
    match = EX_VER_RE.fullmatch(text)
    if match:
        return ("example-verified", match.group(1))
    match = EX_OOS_RE.fullmatch(text)
    if match:
        return ("example-out-of-scope", match.group(1))
    return ("bad",)


def comment_list(node):
    attrs = node.get("attrs")
    if not isinstance(attrs, dict) or "comments" not in attrs:
        return None
    comments = attrs.get("comments")
    if not isinstance(comments, list) or not all(isinstance(item, str) for item in comments):
        return "invalid"
    return comments


def extract_header(text):
    """Return (body, start_line, closed) for the first block comment before the first import."""
    i = 0
    n = len(text)
    line = 1
    first = None
    closed = True
    while i < n:
        if text.startswith("--", i):
            newline = text.find("\n", i)
            if newline < 0:
                break
            i = newline + 1
            line += 1
            continue
        if text.startswith("/-", i):
            start_line = line
            depth = 1
            i += 2
            body_start = i
            while i < n and depth:
                if text.startswith("/-", i):
                    depth += 1
                    i += 2
                    continue
                if text.startswith("-/", i):
                    depth -= 1
                    if depth == 0:
                        body = text[body_start:i]
                        if first is None:
                            first = (body, start_line)
                        i += 2
                        break
                    i += 2
                    continue
                if text[i] == "\n":
                    line += 1
                i += 1
            else:
                closed = False
                if first is None:
                    first = (text[body_start:], start_line)
            if first is not None and text.startswith("import", i):
                # An import may follow immediately; keep scanning only until it.
                pass
            continue
        if text.startswith("import", i) and (i == 0 or text[i - 1] in " \t\n"):
            after = i + len("import")
            if after >= n or text[after] in " \t\n":
                return first, closed
        if text[i] == "\n":
            line += 1
        i += 1
    return first, closed


def header_line_number(body, start_line, index_in_body):
    return start_line + body[:index_in_body].count("\n")


def parse_header_markers(body, start_line):
    """Return (markers, mktex_line). markers are dicts kind/value/line/raw."""
    markers = []
    mktex_line = None
    offset = 0
    for raw_line in body.splitlines(keepends=True):
        stripped = raw_line.strip()
        line_no = header_line_number(body, start_line, offset)
        if mktex_line is None and "mk-tex:" in raw_line:
            mktex_line = line_no
        if stripped.startswith("mklib:"):
            parsed = None
            for kind, pattern in MARKER_RES:
                match = pattern.fullmatch(stripped)
                if match:
                    value = match.group(1) if match.lastindex else None
                    parsed = {"kind": kind, "value": value, "line": line_no, "raw": stripped}
                    break
            if parsed is None:
                parsed = {"kind": None, "value": None, "line": line_no, "raw": stripped}
            markers.append(parsed)
        offset += len(raw_line)
    return markers, mktex_line


def parse_module(root, path: Path):
    rel = rel_of(root, path)
    try:
        text = path.read_text(encoding="utf-8")
    except OSError as exc:
        return {"rel": rel, "kind": None, "value": None, "error": f"could not be read ({exc})", "line": None}
    except UnicodeError as exc:
        return {"rel": rel, "kind": None, "value": None, "error": f"is not UTF-8 ({exc})", "line": None}
    found, _closed = extract_header(text)
    if found is None:
        return {
            "rel": rel,
            "kind": None,
            "value": None,
            "error": "has no header comment before the first import",
            "line": None,
            "mktex": None,
            "marker_count": 0,
        }
    body, start_line = found
    markers, mktex_line = parse_header_markers(body, start_line)
    record = {
        "rel": rel,
        "kind": None,
        "value": None,
        "error": None,
        "line": None,
        "mktex": mktex_line,
        "marker_count": len(markers),
        "markers": markers,
    }
    if len(markers) == 1 and markers[0]["kind"] is not None:
        record["kind"] = markers[0]["kind"]
        record["value"] = markers[0]["value"]
        record["line"] = markers[0]["line"]
    elif len(markers) == 1:
        record["line"] = markers[0]["line"]
        record["error"] = f"has a malformed marker: {markers[0]['raw']}"
    elif len(markers) == 0:
        record["error"] = "header has no marker"
        record["line"] = start_line
    else:
        record["error"] = f"header has {len(markers)} markers; exactly one is required"
        record["line"] = markers[0]["line"]
    return record


def valid_sidebar_items(items) -> bool:
    if not isinstance(items, list):
        return False
    for item in items:
        if not isinstance(item, dict) or not isinstance(item.get("id"), str):
            return False
        children = item.get("children", [])
        if not valid_sidebar_items(children):
            return False
    return True


def walk_sidebar(items, pages, seen, ordered):
    if not isinstance(items, list):
        return
    for item in items:
        if not isinstance(item, dict):
            continue
        page_id = item.get("id")
        if isinstance(page_id, str) and page_id in pages and page_id not in seen:
            ordered.append(pages[page_id])
            seen.add(page_id)
        walk_sidebar(item.get("children", []), pages, seen, ordered)


def collect_document(findings, doc, file, notebook_id, page_id, statements, refs):
    """Walk one document. page_id is None for an introduction."""

    def visit(node, path):
        if not isinstance(node, dict):
            return
        node_type = node.get("type")
        if node_type == "statementRef":
            attrs = node.get("attrs") if isinstance(node.get("attrs"), dict) else {}
            target = attrs.get("target", "")
            if not isinstance(target, str):
                target = ""
            refs.append({"file": file, "target": target, "where": path, "notebook": notebook_id})
        if node_type == "statement":
            attrs = node.get("attrs") if isinstance(node.get("attrs"), dict) else {}
            kind = attrs.get("kind") if isinstance(attrs.get("kind"), str) else ""
            sid = attrs.get("id") if isinstance(attrs.get("id"), str) else ""
            name = ""
            content = node.get("content")
            if isinstance(content, list):
                for child in content:
                    if isinstance(child, dict) and child.get("type") == "statementName":
                        name = plain_name(child)
                        break
            statement = {
                "notebook": notebook_id,
                "page": page_id,
                "kind": kind,
                "id": sid,
                "name": name,
                "comments": [],
                "file": file,
                "where": path,
                "links": [],
                "examples": [],
                "id_bad": False,
                "comment_bad": False,
                "link_fail": False,
                "link_ok": False,
                "example_ok": False,
            }
            statements.append(statement)
            apply_comments(findings, node, file, path, statement=statement)
        else:
            apply_comments(findings, node, file, path, statement=None)

    def walk(node, path):
        visit(node, path)
        if isinstance(node, dict):
            content = node.get("content")
            if isinstance(content, list):
                for index, child in enumerate(content):
                    walk(child, f"{path}.content[{index}]")

    if isinstance(doc, dict):
        walk(doc, "doc")


def apply_comments(findings, node, file, path, statement):
    comments = comment_list(node)
    if comments is None:
        return
    if comments == "invalid":
        add(findings, "error", 5, file, f"{path}.attrs.comments", "The comments attribute is not an array of strings.")
        if statement is not None:
            statement["comment_bad"] = True
        return
    if statement is not None:
        statement["comments"] = list(comments)
    for index, text in enumerate(comments):
        where = f"{path}.attrs.comments[{index}]"
        kind = classify_comment(text)
        if kind[0] == "note":
            continue
        if kind[0] == "bad":
            add(findings, "error", 5, file, where, f"The comment is a malformed mklib marker: {text}")
            if statement is not None:
                statement["comment_bad"] = True
            continue
        if kind[0] == "link":
            on_theory = statement is not None and statement["kind"] in THEORY_KINDS
            if not on_theory:
                if statement is None:
                    host = "a non-statement block"
                else:
                    host = f"a statement of kind {statement['kind'] or '(none)'}"
                add(
                    findings,
                    "error",
                    5,
                    file,
                    where,
                    f"mklib:link stands on {host}; it is allowed only on a theory-node.",
                )
                if statement is not None:
                    statement["comment_bad"] = True
            if is_workspace_module(kind[1]):
                add(
                    findings,
                    "error",
                    7,
                    file,
                    where,
                    f"Workspace modules are not linked from pages ({kind[1]}).",
                )
                if statement is not None:
                    statement["link_fail"] = True
                continue
            if on_theory:
                statement["links"].append({"path": kind[1], "where": where})
            continue
        # example verification
        if statement is None or statement["kind"] != "example":
            host = "a non-statement block" if statement is None else f"a statement of kind {statement['kind'] or '(none)'}"
            add(findings, "error", 5, file, where, f"mklib:example-verification stands on {host}; it is allowed only on an example.")
            if statement is not None:
                statement["comment_bad"] = True
            continue
        if kind[0] == "example-verified":
            statement["examples"].append({"status": "verified", "path": kind[1], "where": where})
        else:
            statement["examples"].append({"status": "out-of-scope", "reason": kind[1], "where": where})


def statement_key(notebook_id, sid):
    return (notebook_id, sid)


def module_matches(module, kind, value):
    return module is not None and module.get("kind") == kind and module.get("value") == value


def linked_paths(statement, root):
    found = []
    for link in statement["links"]:
        full = safe_under(root, link["path"])
        if full is not None:
            found.append(full.resolve())
    return found


def check_ids(findings, statements):
    by_notebook = {}
    for statement in statements:
        by_notebook.setdefault(statement["notebook"], []).append(statement)
    for group in by_notebook.values():
        seen = {}
        for statement in group:
            sid = statement["id"]
            if statement["kind"] in THEORY_KINDS and sid == "":
                add(findings, "error", 2, statement["file"], statement["where"], "This theory-node has an empty id.")
                statement["id_bad"] = True
            elif sid != "" and not ID_RE.fullmatch(sid):
                add(
                    findings,
                    "error",
                    2,
                    statement["file"],
                    statement["where"],
                    f"The statement id {sid!r} does not match the id grammar.",
                )
                statement["id_bad"] = True
            if sid == "":
                continue
            if sid in seen:
                add(
                    findings,
                    "error",
                    2,
                    statement["file"],
                    statement["where"],
                    f"The statement id {sid} is duplicated in this notebook.",
                )
                statement["id_bad"] = True
                first = seen[sid]
                if not first.get("_dup_reported"):
                    add(
                        findings,
                        "error",
                        2,
                        first["file"],
                        first["where"],
                        f"The statement id {sid} is duplicated in this notebook.",
                    )
                    first["id_bad"] = True
                    first["_dup_reported"] = True
            else:
                seen[sid] = statement


def check_refs(findings, refs, statements, reserved, migration):
    present = {}
    owners = {}
    for statement in statements:
        if statement["id"]:
            present.setdefault(statement["notebook"], set()).add(statement["id"])
            owners.setdefault(statement["id"], set()).add(statement["notebook"])
    reserved_notebooks = {}
    for notebook_id, sid in reserved:
        reserved_notebooks.setdefault(sid, set()).add(notebook_id)
    for ref in refs:
        target = ref["target"]
        notebook_ids = present.get(ref["notebook"], set())
        if target and target in notebook_ids:
            continue
        if migration and target and (ref["notebook"], target) in reserved:
            add(
                findings,
                "warning",
                3,
                ref["file"],
                ref["where"],
                f"The statementRef target {target} is reserved in the migration ledger and is not yet a statement.",
            )
            continue
        others = sorted(owners.get(target, set()) - {ref["notebook"]}) if target else []
        if others:
            add(
                findings,
                "warning",
                3,
                ref["file"],
                ref["where"],
                f"The statementRef target {target} names a statement in notebook {', '.join(others)}, not in this notebook.",
            )
            continue
        if migration and target and reserved_notebooks.get(target) and ref["notebook"] not in reserved_notebooks[target]:
            shown = ", ".join(sorted(reserved_notebooks[target]))
            add(
                findings,
                "warning",
                3,
                ref["file"],
                ref["where"],
                f"The statementRef target {target} is reserved in notebook {shown} and is not yet a statement in this notebook.",
            )
            continue
        shown = target if target else "(empty)"
        add(
            findings,
            "error",
            3,
            ref["file"],
            ref["where"],
            f"The statementRef target {shown} does not name a statement in this notebook.",
        )


def load_reserved(findings, root, migration):
    reserved = set()
    if not migration:
        return reserved
    ledger_path = root / ".agents" / "skills" / "user" / "migrate-from-tex" / "ledger.json"
    data, error = read_json(ledger_path)
    if error is not None or not isinstance(data, dict):
        detail = error or "is not a JSON object"
        add(
            findings,
            "warning",
            3,
            rel_of(root, ledger_path),
            "",
            f"The migration ledger {detail}; reserved-id relaxation was skipped.",
        )
        return reserved
    labels = data.get("labels")
    if not isinstance(labels, dict):
        return reserved
    for info in labels.values():
        if not isinstance(info, dict) or info.get("status") != "reserved":
            continue
        notebook_id = info.get("notebook")
        sid = info.get("statement")
        if isinstance(notebook_id, str) and isinstance(sid, str):
            reserved.add((notebook_id, sid))
    return reserved


def lookup_module(root, modules, cache, full: Path):
    """Resolve a Lean file to a parsed header. Files outside the MkLib scan stay out of `modules`."""
    rel = rel_of(root, full)
    if rel in modules:
        return modules[rel]
    if rel in cache:
        return cache[rel]
    if full.suffix != ".lean" or not is_real_file(full):
        return None
    record = parse_module(root, full)
    cache[rel] = record
    return record


def check_agreement(findings, root, statements, modules):
    by_anchor = {}
    for statement in statements:
        if statement["id"]:
            by_anchor[statement_key(statement["notebook"], statement["id"])] = statement

    outside = {}

    def resolve_module(path_str):
        full = safe_under(root, path_str)
        if full is None or not is_real_file(full):
            return None, full
        return lookup_module(root, modules, outside, full), full

    for statement in statements:
        anchor = f"{statement['notebook']}/{statement['id']}" if statement["id"] else statement["notebook"] + "/"
        for link in statement["links"]:
            module, full = resolve_module(link["path"])
            if module is None:
                add(
                    findings,
                    "error",
                    7,
                    statement["file"],
                    link["where"],
                    f"The linked module {link['path']} does not exist.",
                )
                statement["link_fail"] = True
                continue
            if is_workspace_module(link["path"]) or module.get("kind") == "workspace":
                add(
                    findings,
                    "error",
                    7,
                    statement["file"],
                    link["where"],
                    f"Workspace modules are not linked from pages ({link['path']}).",
                )
                statement["link_fail"] = True
                continue
            if not module_matches(module, "node", anchor):
                got = module.get("kind") or "no marker"
                value = module.get("value")
                shown = f"{got}={value}" if value else got
                add(
                    findings,
                    "error",
                    7,
                    statement["file"],
                    link["where"],
                    f"The header of {module['rel']} is {shown}, not node={anchor}.",
                )
                statement["link_fail"] = True
            else:
                statement["link_ok"] = True
        for example in statement["examples"]:
            if example["status"] != "verified":
                continue
            module, full = resolve_module(example["path"])
            if module is None:
                add(
                    findings,
                    "error",
                    7,
                    statement["file"],
                    example["where"],
                    f"The verification module {example['path']} does not exist.",
                )
                statement["link_fail"] = True
                continue
            if not module_matches(module, "example-verification", anchor):
                got = module.get("kind") or "no marker"
                value = module.get("value")
                shown = f"{got}={value}" if value else got
                add(
                    findings,
                    "error",
                    7,
                    statement["file"],
                    example["where"],
                    f"The header of {module['rel']} is {shown}, not example-verification node={anchor}.",
                )
                statement["link_fail"] = True
            else:
                statement["example_ok"] = True

    for module in modules.values():
        kind = module.get("kind")
        value = module.get("value")
        where = f"line {module['line']}" if module.get("line") else "header"
        if kind == "workspace":
            continue
        if kind == "node":
            notebook_id, sid = value.split("/", 1)
            statement = by_anchor.get((notebook_id, sid))
            if statement is None:
                add(
                    findings,
                    "error",
                    7,
                    module["rel"],
                    where,
                    f"The marker node={value} does not name a statement in that notebook.",
                )
                continue
            if statement["kind"] not in THEORY_KINDS:
                add(
                    findings,
                    "error",
                    7,
                    module["rel"],
                    where,
                    f"The marker node={value} names a statement of kind {statement['kind'] or '(none)'}, which is not a theory-node.",
                )
                statement["link_fail"] = True
                continue
            resolved = linked_paths(statement, root)
            this_file = (root / module["rel"]).resolve()
            if this_file not in resolved:
                add(
                    findings,
                    "error",
                    7,
                    module["rel"],
                    where,
                    f"The statement {value} does not carry mklib:link lean={module['rel']}.",
                )
                statement["link_fail"] = True
        elif kind == "example-verification":
            notebook_id, sid = value.split("/", 1)
            statement = by_anchor.get((notebook_id, sid))
            if statement is None or statement["kind"] != "example":
                kind_shown = statement["kind"] if statement is not None else "missing"
                add(
                    findings,
                    "error",
                    7,
                    module["rel"],
                    where,
                    f"The marker example-verification node={value} does not name an example statement ({kind_shown}).",
                )
                if statement is not None:
                    statement["link_fail"] = True
                continue
            ok = False
            this_file = (root / module["rel"]).resolve()
            for example in statement["examples"]:
                if example["status"] != "verified":
                    continue
                full = safe_under(root, example["path"])
                if full is not None and full.resolve() == this_file:
                    ok = True
                    break
            if not ok:
                add(
                    findings,
                    "error",
                    7,
                    module["rel"],
                    where,
                    f"The example {value} does not carry mklib:example-verification status=verified lean={module['rel']}.",
                )
                statement["link_fail"] = True


def check_unpaired(findings, statements):
    for statement in statements:
        if statement["kind"] not in THEORY_KINDS:
            continue
        if statement["links"]:
            continue
        anchor = f"{statement['notebook']}/{statement['id']}" if statement["id"] else statement["where"]
        add(
            findings,
            "warning",
            8,
            statement["file"],
            statement["where"],
            f"The theory-node {anchor} has no mklib:link comment (unpaired).",
        )


def assign_status(statement):
    if statement["id_bad"] or statement["comment_bad"] or statement["link_fail"]:
        return "malformed"
    if statement["link_ok"] or statement["example_ok"]:
        return "paired"
    return "unpaired"


def check_modules(findings, modules, migration):
    for module in modules.values():
        where = f"line {module['line']}" if module.get("line") else "header"
        if module.get("mktex"):
            add(
                findings,
                "error",
                6,
                module["rel"],
                f"line {module['mktex']}",
                "The header still contains mk-tex:.",
            )
        if module.get("error"):
            add(findings, "error", 6, module["rel"], where, f"The module {module['error']}.")
            continue
        kind = module.get("kind")
        if is_workspace_module(module["rel"]):
            if kind != "workspace":
                shown = kind or "no marker"
                add(
                    findings,
                    "error",
                    6,
                    module["rel"],
                    where,
                    f"This module is a workspace module and must carry mklib:link workspace, not {shown}.",
                )
            continue
        if kind == "workspace":
            add(
                findings,
                "error",
                6,
                module["rel"],
                where,
                "The marker mklib:link workspace is allowed only on the workspace modules.",
            )
            continue
        if kind == "pending":
            if migration:
                add(
                    findings,
                    "warning",
                    6,
                    module["rel"],
                    where,
                    f"The marker pending={module['value']} is provisional while migrate-from-tex exists.",
                )
            else:
                add(
                    findings,
                    "error",
                    6,
                    module["rel"],
                    where,
                    f"The marker pending={module['value']} is not allowed once migrate-from-tex is removed.",
                )


def schema_check(findings, root, files):
    editor = os.environ.get("PHERECLUS_EDITOR", "").strip()
    if not editor:
        add(
            findings,
            "warning",
            9,
            "",
            "",
            "PHERECLUS_EDITOR is not set; the schema check was skipped.",
        )
        return
    editor_path = Path(editor)
    vite = editor_path / "node_modules" / ".bin" / "vite-node"
    check_ts = editor_path / "src" / "document" / "check.ts"
    script = Path(__file__).resolve().parent / "schema-check.ts"
    if not editor_path.is_dir():
        add(findings, "warning", 9, "", "", f"PHERECLUS_EDITOR ({editor}) is not a directory; the schema check was skipped.")
        return
    if not vite.is_file():
        add(findings, "warning", 9, "", "", f"vite-node was not found at {vite}; the schema check was skipped.")
        return
    if not check_ts.is_file():
        add(findings, "warning", 9, "", "", f"check.ts was not found at {check_ts}; the schema check was skipped.")
        return
    if not script.is_file():
        add(findings, "warning", 9, "", "", f"schema-check.ts was not found at {script}; the schema check was skipped.")
        return
    if not files:
        return
    cmd = [
        str(vite),
        "--config",
        str(editor_path / "vite.config.ts"),
        "--root",
        str(editor_path),
        str(script),
        "--",
        *files,
    ]
    try:
        proc = subprocess.run(
            cmd,
            cwd=str(editor_path),
            capture_output=True,
            text=True,
            timeout=120,
            env=os.environ.copy(),
        )
    except (OSError, subprocess.TimeoutExpired) as exc:
        add(findings, "warning", 9, "", "", f"The schema check could not be run ({exc}); it was skipped.")
        return
    stdout = proc.stdout.strip()
    if proc.returncode != 0 or not stdout:
        detail = (proc.stderr or proc.stdout or "no output").strip().splitlines()
        tail = " ".join(detail[-4:])[:500]
        add(
            findings,
            "warning",
            9,
            "",
            "",
            f"The schema check failed to run (exit {proc.returncode}: {tail}); it was skipped.",
        )
        return
    try:
        payload = json.loads(stdout)
    except json.JSONDecodeError as exc:
        add(findings, "warning", 9, "", "", f"The schema check did not return JSON ({exc}); it was skipped.")
        return
    results = payload.get("results") if isinstance(payload, dict) else None
    if not isinstance(results, list):
        add(findings, "warning", 9, "", "", "The schema check returned no results list; it was skipped.")
        return
    if len(results) != len(files):
        add(
            findings,
            "warning",
            9,
            "",
            "",
            f"The schema check returned {len(results)} result(s) for {len(files)} document(s).",
        )
    for result in results:
        if not isinstance(result, dict):
            continue
        if result.get("ok"):
            continue
        file = result.get("file") or ""
        try:
            shown = rel_of(root, Path(file)) if file else ""
        except OSError:
            shown = file
        add(findings, "error", 9, shown, "doc", result.get("error") or "The document was rejected.")


def discover_pages(notebook_dir):
    pages = {}
    for child in notebook_dir.iterdir():
        if not is_real_dir(child) or not ID_RE.fullmatch(child.name):
            continue
        pages[child.name] = child
    return pages


def load_sidebar(findings, root, notebook_dir):
    path = notebook_dir / "sidebar.json"
    file = rel_of(root, path)
    if not is_real_file(path):
        add(findings, "error", 1, file, "", "sidebar.json is missing.")
        return []
    data, error = read_json(path)
    if error is not None:
        add(findings, "error", 1, file, "", f"sidebar.json {error}.")
        return []
    if not isinstance(data, dict) or data.get("version") != 1 or not valid_sidebar_items(data.get("items")):
        add(findings, "error", 1, file, "", "sidebar.json is not a version-1 sidebar of id and children entries.")
        return []
    return data.get("items") or []


def load_doc_file(findings, root, path, label):
    """Return (doc, ok_for_schema). ok_for_schema means JSON parsed and doc is an object."""
    file = rel_of(root, path)
    if not is_real_file(path):
        add(findings, "error", 1, file, "", f"{label} is missing.")
        return None, False
    data, error = read_json(path)
    if error is not None:
        add(findings, "error", 1, file, "", f"{label} {error}.")
        return None, False
    if not isinstance(data, dict):
        add(findings, "error", 1, file, "", f"{label} is not a JSON object.")
        return None, False
    if data.get("version") != 1:
        add(findings, "error", 1, file, "version", f"{label} does not have version 1.")
    doc = data.get("doc")
    if not isinstance(doc, dict):
        add(findings, "error", 1, file, "doc", f"{label} has no document.")
        return None, False
    return doc, True


def check_meta(findings, root, path):
    file = rel_of(root, path)
    if not is_real_file(path):
        add(findings, "error", 1, file, "", "meta.json is missing.")
        return {}
    data, error = read_json(path)
    if error is not None:
        add(findings, "error", 1, file, "", f"meta.json {error}.")
        return {}
    if not isinstance(data, dict):
        add(findings, "error", 1, file, "", "meta.json is not a JSON object.")
        return {}
    title = data.get("title", "")
    if isinstance(title, str):
        check_typography_string(findings, title, file, "title")
    brief = data.get("brief", "")
    if isinstance(brief, str):
        check_typography_string(findings, brief, file, "brief")
    deck = data.get("deck", "")
    if isinstance(deck, str):
        check_typography_string(findings, deck, file, "deck")
    elif isinstance(deck, dict):
        walk_typography(findings, deck, file, "deck", False)
    elif isinstance(deck, list):
        for index, child in enumerate(deck):
            walk_typography(findings, child, file, f"deck[{index}]", False)
    return data


def page_title(meta):
    title = meta.get("title") if isinstance(meta, dict) else ""
    if isinstance(title, str) and title:
        return title
    return "Untitled"


def run(argv=None):
    parser = argparse.ArgumentParser(description="Check pages and Lean headers of this Phereclus workspace.")
    parser.add_argument("--inventory", action="store_true", help="list every statement with its Lean paths and status")
    parser.add_argument("--json", action="store_true", help="print findings and inventory as JSON")
    args = parser.parse_args(argv)

    root = workspace_root()
    if not root.is_dir():
        print(f"setup error: workspace root {root} is not a directory", file=sys.stderr)
        return 2

    findings = []
    migration = is_real_dir(root / ".agents" / "skills" / "user" / "migrate-from-tex")
    reserved = load_reserved(findings, root, migration)

    notebooks_out = []
    all_statements = []
    all_refs = []
    schema_files = []

    notebook_dirs = []
    for child in sorted(root.iterdir(), key=lambda path: path.name):
        if not is_real_dir(child) or not ID_RE.fullmatch(child.name):
            continue
        if is_real_file(child / "notebook.json"):
            notebook_dirs.append(child)

    for notebook_dir in notebook_dirs:
        notebook_id = notebook_dir.name
        notebook_file = rel_of(root, notebook_dir / "notebook.json")
        meta_data, error = read_json(notebook_dir / "notebook.json")
        title = ""
        if error is not None:
            add(findings, "error", 1, notebook_file, "", f"notebook.json {error}.")
        elif not isinstance(meta_data, dict):
            add(findings, "error", 1, notebook_file, "", "notebook.json is not a JSON object.")
        else:
            raw_title = meta_data.get("title", "")
            if isinstance(raw_title, str):
                title = raw_title
                check_typography_string(findings, title, notebook_file, "title")
        if not title:
            title = "Untitled"

        items = load_sidebar(findings, root, notebook_dir)
        pages = discover_pages(notebook_dir)
        seen = set()
        ordered_dirs = []
        walk_sidebar(items, pages, seen, ordered_dirs)
        for page_id in sorted(pages):
            if page_id not in seen:
                ordered_dirs.append(pages[page_id])

        page_entries = []
        intro_path = notebook_dir / "intro.json"
        if intro_path.exists():
            doc, _parsed = load_doc_file(findings, root, intro_path, "intro.json")
            intro_file = rel_of(root, intro_path)
            intro_statements = []
            if doc is not None:
                schema_files.append(str(intro_path.resolve()))
                walk_typography(findings, doc, intro_file, "doc", False)
                collect_document(findings, doc, intro_file, notebook_id, None, intro_statements, all_refs)
            all_statements.extend(intro_statements)
            page_entries.append({"id": None, "title": "Introduction", "statements": intro_statements, "dir": None})

        for page_dir in ordered_dirs:
            page_id = page_dir.name
            meta = check_meta(findings, root, page_dir / "meta.json")
            doc, _parsed = load_doc_file(findings, root, page_dir / "body.json", "body.json")
            body_file = rel_of(root, page_dir / "body.json")
            page_statements = []
            if doc is not None:
                schema_files.append(str((page_dir / "body.json").resolve()))
                walk_typography(findings, doc, body_file, "doc", False)
                collect_document(
                    findings,
                    doc,
                    body_file,
                    notebook_id,
                    page_id,
                    page_statements,
                    all_refs,
                )
            all_statements.extend(page_statements)
            page_entries.append(
                {
                    "id": page_id,
                    "title": page_title(meta),
                    "statements": page_statements,
                    "dir": page_dir,
                }
            )
        notebooks_out.append({"id": notebook_id, "title": title, "pages": page_entries})

    check_ids(findings, all_statements)
    check_refs(findings, all_refs, all_statements, reserved, migration)

    modules = {}
    lean_root = root / "assets" / "lean" / "MkLib"
    if is_real_dir(lean_root):
        for path in sorted(lean_root.rglob("*.lean")):
            if path.is_symlink() or not path.is_file():
                continue
            relative = path.relative_to(root)
            if ".lake" in relative.parts:
                continue
            modules[relative.as_posix()] = parse_module(root, path)

    check_modules(findings, modules, migration)
    check_agreement(findings, root, all_statements, modules)
    check_unpaired(findings, all_statements)
    schema_check(findings, root, schema_files)

    for statement in all_statements:
        statement["status"] = assign_status(statement)

    inventory = {
        "notebooks": [],
        "modules": {
            rel: {"kind": module.get("kind"), "value": module.get("value")}
            for rel, module in sorted(modules.items())
        },
        "refs": [{"file": ref["file"], "target": ref["target"], "where": ref["where"]} for ref in all_refs],
    }
    for notebook in notebooks_out:
        pages_json = []
        for page in notebook["pages"]:
            statements_json = []
            for statement in page["statements"]:
                lean_paths = [link["path"] for link in statement["links"]]
                lean_paths.extend(example["path"] for example in statement["examples"] if example["status"] == "verified")
                statements_json.append(
                    {
                        "kind": statement["kind"],
                        "id": statement["id"],
                        "name": statement["name"],
                        "page": statement["page"],
                        "comments": statement["comments"],
                        "lean": lean_paths,
                        "status": statement["status"],
                    }
                )
            pages_json.append({"id": page["id"], "title": page["title"], "statements": statements_json})
        inventory["notebooks"].append({"id": notebook["id"], "title": notebook["title"], "pages": pages_json})

    findings.sort(key=lambda item: (SEVERITY_RANK.get(item["severity"], 9), item["check"], item["file"], item["where"], item["message"]))

    if args.json:
        json.dump({"findings": findings, "inventory": inventory}, sys.stdout, ensure_ascii=False, indent=2)
        sys.stdout.write("\n")
    else:
        if not findings:
            print("No findings.")
        for finding in findings:
            where = f" [{finding['where']}]" if finding["where"] else ""
            location = finding["file"] or "(workspace)"
            print(f"{finding['severity']}: check {finding['check']}: {location}{where}: {finding['message']}")
        errors = sum(1 for finding in findings if finding["severity"] == "error")
        warnings = sum(1 for finding in findings if finding["severity"] == "warning")
        print(f"{errors} error(s), {warnings} warning(s).")
        if args.inventory:
            print()
            for notebook in inventory["notebooks"]:
                print(f"notebook: {notebook['title']} ({notebook['id']})")
                for page in notebook["pages"]:
                    page_id = page["id"] or "introduction"
                    print(f"  page: {page['title']} ({page_id})")
                    for statement in page["statements"]:
                        lean = ", ".join(statement["lean"]) if statement["lean"] else "-"
                        name = statement["name"] or "(unnamed)"
                        sid = statement["id"] or "(empty)"
                        print(f"    {statement['kind']}: {name} id={sid} lean={lean} status={statement['status']}")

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
