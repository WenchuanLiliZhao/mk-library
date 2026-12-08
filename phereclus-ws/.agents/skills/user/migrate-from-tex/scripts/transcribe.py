#!/usr/bin/env python3
"""Transcribe one pending section of the TeX skeleton into the workspace.

The conversion is the one stated in SKILL.md. The ledger is updated for that
section. Coverage reviews are not recorded here.

    python3 transcribe.py --section "section: cartesian product"
    python3 transcribe.py --next
"""

from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import re
import secrets
import sys
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
LEDGER_PATH = Path(__file__).resolve().parent.parent / "ledger.json"
SRC_REPO = Path("/Users/wenchuanzhao/Desktop/my-projects/submodules/foundations-of-mathematics/repo")
ALPHABET = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789_-"
KIND_WORD = {
    "axiom": "Axiom",
    "definition": "Definition",
    "theorem": "Theorem",
    "lemma": "Lemma",
    "corollary": "Corollary",
}
BLOCK_ENVS = {"enumerate", "itemize", "center", "tabular", "figure", "tikzpicture", "proof"}
HELPER_OF = {
    "lean/MkTex/SetTheory/Definitions/Classes/ClassUnion.lean": "assets/lean/MkLib/SetTheory/Definitions/Classes/ArbitraryUnion.lean",
    "lean/MkTex/SetTheory/Definitions/Functions/FunctionFromInto.lean": "assets/lean/MkLib/SetTheory/Definitions/Functions/FunctionFrom.lean",
    "lean/MkTex/SetTheory/Definitions/PairsAndProducts/MemRelPair.lean": "assets/lean/MkLib/SetTheory/Definitions/PairsAndProducts/OrderedPair.lean",
}
WORKSPACE_OLD = {
    "lean/MkTex/Primitives.lean",
    "lean/MkTex/IsElement.lean",
    "lean/MkTex/MemImpliesIsElement.lean",
}


def load_reconcile():
    path = Path(__file__).resolve().parent / "reconcile.py"
    spec = importlib.util.spec_from_file_location("reconcile", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


REC = load_reconcile()


def now_stamp() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%S.%f")[:-3] + "Z"


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    digest.update(path.read_bytes())
    return digest.hexdigest()


def write_json(path: Path, data) -> None:
    path.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def draw_id(used: set[str]) -> str:
    """Ids that start with '-' put '/-' into a Lean anchor and open a nested comment."""
    while True:
        sid = "".join(secrets.choice(ALPHABET) for _ in range(21))
        if sid in used or sid.startswith("-") or "-/" in sid:
            continue
        if re.fullmatch(r"[A-Za-z0-9_-]{21}", sid):
            used.add(sid)
            return sid


def collect_used_ids() -> set[str]:
    used = set()
    for child in ROOT.iterdir():
        if child.is_dir() and re.fullmatch(r"[A-Za-z0-9_-]{21}", child.name):
            used.add(child.name)
            for page in child.iterdir():
                if page.is_dir() and re.fullmatch(r"[A-Za-z0-9_-]{21}", page.name):
                    used.add(page.name)
                    body = page / "body.json"
                    if body.is_file():
                        try:
                            data = json.loads(body.read_text(encoding="utf-8"))
                        except (OSError, json.JSONDecodeError):
                            continue
                        doc = data.get("doc") if isinstance(data, dict) else None
                        if isinstance(doc, dict):
                            for node in REC.iter_nodes(doc):
                                if node.get("type") != "statement":
                                    continue
                                attrs = node.get("attrs") if isinstance(node.get("attrs"), dict) else {}
                                sid = attrs.get("id")
                                if isinstance(sid, str):
                                    used.add(sid)
    return used


def unicode_math(text: str) -> str:
    """Replace the simple mathematics the skill names, including when several symbols share one pair of dollars."""

    def repl(match):
        inner = match.group(1)
        inner = inner.replace(r"\mathbb{N}", "ℕ").replace(r"\mathbb N", "ℕ")
        inner = inner.replace(r"\omega", "ω")
        inner = inner.replace(r"\Ordinals", "𝒪")
        return inner

    return re.sub(r"\$([^$]*)\$", repl, text)


def plain_title(title: str) -> tuple[str, bool]:
    """Typography and the simple title mathematics named in the skill. The flag is whether the title changed."""
    text = title
    text = text.replace("---", "—").replace("--", "–")
    text = text.replace("~", " ")
    text = text.replace("'", "’")
    text = unicode_math(text)
    text = re.sub(r"\s+", " ", text).strip()
    return text, text != title.strip()


def math_name(name: str) -> tuple[str, bool]:
    """Statement names are plain text. Simple mathematics becomes Unicode, which the fidelity check then needs a deviation to accept."""
    text = REC.normalize_tex_name(name)
    converted = unicode_math(text)
    return converted, converted != text


def dedent_math(src: str) -> str:
    lines = src.strip("\n").split("\n")
    while lines and not lines[0].strip():
        lines.pop(0)
    while lines and not lines[-1].strip():
        lines.pop()
    return "\n".join(line.strip() for line in lines)


def read_group(text: str, i: int) -> tuple[str, int]:
    if i >= len(text) or text[i] != "{":
        return "", i
    depth = 0
    start = i
    while i < len(text):
        if text[i] == "\\" and i + 1 < len(text):
            i += 2
            continue
        if text[i] == "{":
            depth += 1
        elif text[i] == "}":
            depth -= 1
            if depth == 0:
                return text[start + 1 : i], i + 1
        i += 1
    return text[start + 1 :], i


def read_brackets(text: str, i: int) -> tuple[str, int]:
    if i >= len(text) or text[i] != "[":
        return "", i
    depth = 0
    start = i
    while i < len(text):
        if text[i] == "\\" and i + 1 < len(text):
            i += 2
            continue
        if text[i] == "[":
            depth += 1
        elif text[i] == "]":
            depth -= 1
            if depth == 0:
                return text[start + 1 : i], i + 1
        i += 1
    return text[start + 1 :], i


def skip_ws(text: str, i: int) -> int:
    while i < len(text) and text[i] in " \t\r\n":
        i += 1
    return i


def blank_between(text: str, start: int, end: int) -> bool:
    return re.search(r"\n[ \t]*\n", text[start:end]) is not None


class Transcriber:
    def __init__(self, tex: str, ledger: dict, notebook_id: str, used: set[str], section_label: str):
        self.tex = tex
        self.ledger = ledger
        self.notebook_id = notebook_id
        self.used = used
        self.section_label = section_label
        self.labels = ledger["labels"]
        self.deviations = ledger["deviations"]
        self.questions = ledger["questions"]
        self.label_env = REC.label_environments(tex)
        self.label_name = self._label_names(tex)
        self.label_line = {}
        for match in REC.LABEL_TOKEN.finditer(tex):
            self.label_line.setdefault(match.group(1).strip(), tex.count("\n", 0, match.start()) + 1)
        self.part_at = self._part_lines(tex, ledger)
        self._seen_dev = set()

    def _label_names(self, tex: str) -> dict:
        spans = [
            span
            for span in REC.match_environments(tex)
            if span["name"] in REC.STATEMENT_KINDS or span["name"] in ("para", "upara")
        ]
        found = {}
        for match in REC.LABEL_TOKEN.finditer(tex):
            label = match.group(1).strip()
            enclosing = [span for span in spans if span["content_start"] <= match.start() < span["inner_end"]]
            if not enclosing:
                continue
            innermost = max(enclosing, key=lambda span: span["start"])
            name, _pos = REC.parse_bracket_name(tex, innermost["content_start"])
            found[label] = REC.normalize_tex_name(name)
        return found

    def _part_lines(self, tex: str, ledger: dict) -> list:
        lines = tex.splitlines()
        marks = []
        notebook = None
        outline = ledger["outline"]
        parts = [item for item in outline if item.get("kind") == "part"]
        part_i = 0
        for number, line in enumerate(lines, 1):
            if re.match(r"\s*\\part\b", line):
                if part_i < len(parts):
                    notebook = parts[part_i].get("notebook")
                    part_i += 1
            marks.append(notebook)
        return marks

    def line_of(self, pos: int) -> int:
        return self.tex.count("\n", 0, pos) + 1

    def add_deviation(self, line: int | None, what: str, module: str | None = None) -> None:
        key = (self.section_label, line, what, module)
        if key in self._seen_dev:
            return
        self._seen_dev.add(key)
        item = {"section": self.section_label, "texLine": line, "what": what}
        if module:
            item["module"] = module
        self.deviations.append(item)

    def add_question(self, line: int | None, question: str) -> None:
        for item in self.questions:
            if item.get("section") == self.section_label and item.get("texLine") == line and item.get("question") == question:
                return
        self.questions.append(
            {"section": self.section_label, "texLine": line, "question": question, "status": "open"}
        )

    def notebook_of_label(self, label: str) -> str | None:
        line = self.label_line.get(label)
        if line is None or line < 1 or line > len(self.part_at):
            return self.notebook_id
        notebook = self.part_at[line - 1]
        return notebook if isinstance(notebook, str) else self.notebook_id

    def ensure_statement_id(self, label: str, status_if_new: str) -> str:
        info = self.labels.get(label)
        if isinstance(info, dict) and isinstance(info.get("statement"), str):
            return info["statement"]
        sid = draw_id(self.used)
        notebook = self.notebook_of_label(label)
        if not isinstance(notebook, str):
            notebook = self.notebook_id
        self.labels[label] = {"notebook": notebook, "statement": sid, "status": status_if_new}
        return sid

    def quoted_left_out(self, label: str) -> str:
        name = self.label_name.get(label) or ""
        if not name:
            name = label.split(":", 1)[1].strip() if ":" in label else label
        return "“" + name + "”"

    def ref_nodes(self, word: str | None, label: str, line: int) -> list:
        env = self.label_env.get(label)
        if env in REC.THEORY_KINDS:
            sid = self.ensure_statement_id(label, "reserved")
            target_notebook = self.notebook_of_label(label)
            info = self.labels.get(label)
            if isinstance(info, dict) and isinstance(info.get("notebook"), str):
                target_notebook = info["notebook"]
            if isinstance(target_notebook, str) and target_notebook != self.notebook_id:
                self.add_question(
                    line,
                    f"The reference to {label} names a theory-node of another notebook. It is transcribed as a statementRef. The library check warns that the target is not in this notebook.",
                )
            if word and word == KIND_WORD.get(env):
                return [{"type": "statementRef", "attrs": {"target": sid, "form": "full"}}]
            nodes = []
            if word:
                nodes.append({"type": "text", "text": word + " "})
            # A reference to an axiom uses form full, so it reads “Axiom n”.
            form = "full" if env == "axiom" else "number"
            nodes.append({"type": "statementRef", "attrs": {"target": sid, "form": form}})
            return nodes
        if env in REC.STATEMENT_KINDS or env in ("para", "upara"):
            shown = []
            if word:
                shown.append(word + " ")
            shown.append(self.quoted_left_out(label))
            rendered = "".join(shown)
            self.add_deviation(
                line,
                f"The reference to the left-out {env} {label} is transcribed as the text {rendered}, because a left-out statement, para, or upara is not a statementRef.",
            )
            return [{"type": "text", "text": rendered}]
        rendered = (word + " " if word else "") + "“" + label + "”"
        self.add_deviation(
            line,
            f"The reference \\ref{{{label}}} does not name a statement. It is transcribed as the text {rendered}.",
        )
        self.add_question(line, f"What should the reference to {label} become? It is not a statement, a para, or an upara.")
        return [{"type": "text", "text": rendered}]

    def parse_inline(self, text: str, base_pos: int, marks: list | None = None) -> list:
        nodes = []
        buf = []
        i = 0
        n = len(text)

        def emit_text():
            if not buf:
                return
            raw = "".join(buf)
            buf.clear()
            raw = re.sub(r"[ \t\r\n]+", " ", raw)
            if raw == "":
                return
            node = {"type": "text", "text": raw}
            if marks:
                node["marks"] = [dict(mark) for mark in marks]
            nodes.append(node)

        while i < n:
            if text.startswith("$$", i):
                break
            if text[i] == "$":
                emit_text()
                end = text.find("$", i + 1)
                if end < 0:
                    end = n
                    latex = text[i + 1 : end]
                    i = end
                else:
                    latex = text[i + 1 : end]
                    i = end + 1
                nodes.append({"type": "inlineMath", "attrs": {"latex": latex.strip()}})
                continue
            word_ref = re.match(r"([A-Za-z]+)~[ \t\n]*\\ref\{([^{}]*)\}", text[i:])
            if word_ref:
                emit_text()
                label = word_ref.group(2).strip()
                nodes.extend(self.ref_nodes(word_ref.group(1), label, self.line_of(base_pos + i)))
                i += word_ref.end()
                continue
            bare_ref = re.match(r"\\ref\{([^{}]*)\}", text[i:])
            if bare_ref:
                emit_text()
                nodes.extend(self.ref_nodes(None, bare_ref.group(1).strip(), self.line_of(base_pos + i)))
                i += bare_ref.end()
                continue
            if text.startswith("\\label{", i):
                _group, i2 = read_group(text, i + len("\\label"))
                i = i2
                continue
            if text.startswith("\\emph{", i) or text.startswith("\\textit{", i):
                emit_text()
                command = "\\emph" if text.startswith("\\emph{", i) else "\\textit"
                group, i = read_group(text, i + len(command))
                inner_marks = list(marks or []) + [{"type": "italic"}]
                nodes.extend(self.parse_inline(group, base_pos + i - len(group) - 1, inner_marks))
                continue
            if text.startswith("\\textbf{", i):
                emit_text()
                group, i = read_group(text, i + len("\\textbf"))
                self.add_deviation(
                    self.line_of(base_pos + i),
                    "\\textbf is transcribed with a bold mark. prose.md keeps bold out of running text.",
                )
                inner_marks = list(marks or []) + [{"type": "bold"}]
                nodes.extend(self.parse_inline(group, base_pos + i - len(group) - 1, inner_marks))
                continue
            if text.startswith("\\texttt{", i):
                emit_text()
                group, i = read_group(text, i + len("\\texttt"))
                inner_marks = list(marks or []) + [{"type": "code"}]
                nodes.extend(self.parse_inline(group, base_pos + i - len(group) - 1, inner_marks))
                continue
            if text.startswith("\\footnote{", i):
                emit_text()
                group, i = read_group(text, i + len("\\footnote"))
                note = self.footnote_text(group)
                nodes.append({"type": "footnote", "attrs": {"text": note}})
                continue
            if text.startswith("\\ldots", i):
                buf.append("…")
                i += len("\\ldots")
                continue
            if text.startswith("\\qedstep", i):
                emit_text()
                nodes.append({"type": "qed", "attrs": {"kind": "step"}})
                i += len("\\qedstep")
                continue
            if text.startswith("\\ ", i) or text.startswith("\\,", i) or text.startswith("\\;", i):
                buf.append(" ")
                i += 2
                continue
            if text[i] == "\\" and i + 1 < n and text[i + 1] in " \t\n":
                buf.append(" ")
                i += 2
                continue
            if text[i] == "~":
                buf.append(" ")
                i += 1
                continue
            if text.startswith("---", i):
                buf.append("—")
                i += 3
                continue
            if text.startswith("--", i):
                buf.append("–")
                i += 2
                continue
            if text.startswith("``", i):
                buf.append("“")
                i += 2
                continue
            if text.startswith("''", i):
                buf.append("”")
                i += 2
                continue
            if text[i] == "`":
                buf.append("‘")
                i += 1
                continue
            if text[i] == "'":
                buf.append("’")
                i += 1
                continue
            if text[i] == "\\" and i + 1 < n and text[i + 1].isalpha():
                command = re.match(r"\\[A-Za-z]+", text[i:]).group(0)
                self.add_question(
                    self.line_of(base_pos + i),
                    f"The text command {command} is not in the conversion table. It was left out of the text.",
                )
                self.add_deviation(
                    self.line_of(base_pos + i),
                    f"The text command {command} is not in the conversion table and was omitted.",
                )
                i += len(command)
                continue
            buf.append(text[i])
            i += 1
        emit_text()
        return self.merge_text(nodes)

    def footnote_text(self, group: str) -> str:
        parts = []
        for node in self.parse_inline(group, 0):
            if node.get("type") == "text":
                parts.append(node.get("text", ""))
            elif node.get("type") == "inlineMath":
                parts.append(node.get("attrs", {}).get("latex", ""))
        return re.sub(r"\s+", " ", "".join(parts)).strip()

    def merge_text(self, nodes: list) -> list:
        merged = []
        for node in nodes:
            if (
                node.get("type") == "text"
                and merged
                and merged[-1].get("type") == "text"
                and merged[-1].get("marks") == node.get("marks")
            ):
                merged[-1]["text"] += node["text"]
            else:
                merged.append(node)
        cleaned = []
        for node in merged:
            if node.get("type") == "text":
                node["text"] = re.sub(r"[ \t\r\n]+", " ", node["text"])
                if node["text"] == "":
                    continue
            cleaned.append(node)
        if cleaned and cleaned[0].get("type") == "text":
            cleaned[0]["text"] = cleaned[0]["text"].lstrip(" ")
            if cleaned[0]["text"] == "":
                cleaned.pop(0)
        if cleaned and cleaned[-1].get("type") == "text":
            cleaned[-1]["text"] = cleaned[-1]["text"].rstrip(" ")
            if cleaned[-1]["text"] == "":
                cleaned.pop()
        return cleaned

    def parse_blocks(self, text: str, base_pos: int) -> list:
        blocks = []
        i = 0
        n = len(text)
        while i < n:
            gap = i
            i = skip_ws(text, i)
            if i >= n:
                break
            preceded_by_blank = blank_between(text, gap, i)
            if text.startswith("$$", i):
                end = text.find("$$", i + 2)
                if end < 0:
                    end = n
                    latex = text[i + 2 : end]
                    i = end
                else:
                    latex = text[i + 2 : end]
                    i = end + 2
                blocks.append({"type": "blockMath", "attrs": {"latex": dedent_math(latex)}})
                continue
            begin = re.match(r"\\begin\{([A-Za-z*]+)\}", text[i:])
            if begin and begin.group(1) in BLOCK_ENVS:
                env = begin.group(1)
                node, i = self.parse_env(text, i, base_pos)
                if node is not None:
                    blocks.append(node)
                continue
            para_end = self.paragraph_end(text, i)
            chunk = text[i:para_end]
            inline = self.parse_inline(chunk, base_pos + i)
            i = para_end
            if not inline:
                continue
            paragraph = {"type": "paragraph", "content": inline}
            if preceded_by_blank and blocks and blocks[-1].get("type") == "blockMath":
                paragraph["attrs"] = {"opens": True}
            blocks.append(paragraph)
        return blocks

    def paragraph_end(self, text: str, i: int) -> int:
        n = len(text)
        depth = 0
        start = i
        while i < n:
            if depth == 0 and i > start and text.startswith("$$", i):
                return i
            if depth == 0 and i > start and text.startswith("\\begin{", i):
                name = re.match(r"\\begin\{([A-Za-z*]+)\}", text[i:])
                if name and name.group(1) in BLOCK_ENVS:
                    return i
            if text[i] == "\\" and i + 1 < n:
                i += 2
                continue
            if text[i] == "{":
                depth += 1
            elif text[i] == "}":
                depth = max(0, depth - 1)
            elif depth == 0 and text[i] == "\n":
                j = i + 1
                while j < n and text[j] in " \t":
                    j += 1
                if j < n and text[j] == "\n":
                    return i
            i += 1
        return n

    def parse_env(self, text: str, i: int, base_pos: int):
        match = re.match(r"\\begin\{([A-Za-z*]+)\}", text[i:])
        env = match.group(1)
        i += match.end()
        opt = ""
        if i < len(text) and text[i] == "[":
            opt, i = read_brackets(text, i)
        end_token = "\\end{" + env + "}"
        inner_start = i
        depth = 1
        while i < len(text):
            if text.startswith("\\begin{" + env + "}", i):
                depth += 1
                i += len("\\begin{" + env + "}")
                continue
            if text.startswith(end_token, i):
                depth -= 1
                if depth == 0:
                    inner = text[inner_start:i]
                    i += len(end_token)
                    break
                i += len(end_token)
                continue
            i += 1
        else:
            inner = text[inner_start:]
        if env == "center":
            children = self.parse_blocks(inner, base_pos + inner_start)
            return ("__unwrap__", children), i
        if env in ("figure", "tikzpicture"):
            self.add_question(
                self.line_of(base_pos + inner_start),
                f"A {env} environment stands inside a theory-node and was left out.",
            )
            return None, i
        if env == "tabular":
            self.add_deviation(
                self.line_of(base_pos + inner_start),
                "A tabular environment was transcribed as a table for review.",
            )
            return self.table_from_tabular(inner), i
        if env == "proof":
            return None, i
        if env == "enumerate":
            label = opt.strip()
            attrs = {}
            if label == "(i)":
                attrs["label"] = "(i)"
            elif label:
                shown, _changed = plain_title(label)
                shown = re.sub(r"\\bfseries\s*", "", shown).strip("{} ")
                attrs["label"] = shown
                self.add_deviation(
                    self.line_of(base_pos + inner_start),
                    f"The enumerate option [{opt}] is not [(i)]. The list label is {shown!r}.",
                )
            items = self.parse_items(inner, base_pos + inner_start)
            node = {"type": "orderedList", "content": items}
            if attrs:
                node["attrs"] = attrs
            return node, i
        if env == "itemize":
            items = self.parse_items(inner, base_pos + inner_start)
            return {"type": "bulletList", "content": items}, i
        self.add_question(self.line_of(base_pos + inner_start), f"The environment {env} is not in the conversion table and was left out.")
        return None, i

    def parse_blocks_unwrap(self, text: str, base_pos: int) -> list:
        """parse_blocks, but a center environment contributes its children."""
        raw = []
        i = 0
        n = len(text)
        while i < n:
            gap = i
            i = skip_ws(text, i)
            if i >= n:
                break
            preceded_by_blank = blank_between(text, gap, i)
            if text.startswith("$$", i):
                end = text.find("$$", i + 2)
                if end < 0:
                    latex = text[i + 2 :]
                    i = n
                else:
                    latex = text[i + 2 : end]
                    i = end + 2
                raw.append({"type": "blockMath", "attrs": {"latex": dedent_math(latex)}})
                continue
            begin = re.match(r"\\begin\{([A-Za-z*]+)\}", text[i:])
            if begin and begin.group(1) in BLOCK_ENVS:
                parsed, i = self.parse_env(text, i, base_pos)
                if parsed is None:
                    continue
                if isinstance(parsed, tuple) and parsed[0] == "__unwrap__":
                    raw.extend(parsed[1])
                else:
                    raw.append(parsed)
                continue
            para_end = self.paragraph_end(text, i)
            inline = self.parse_inline(text[i:para_end], base_pos + i)
            i = para_end
            if not inline:
                continue
            paragraph = {"type": "paragraph", "content": inline}
            if preceded_by_blank and raw and raw[-1].get("type") == "blockMath":
                paragraph["attrs"] = {"opens": True}
            raw.append(paragraph)
        return raw

    def parse_items(self, text: str, base_pos: int) -> list:
        items = []
        i = 0
        n = len(text)
        positions = []
        depth = 0
        while i < n:
            if text.startswith("\\begin{", i):
                depth += 1
                i += len("\\begin{")
                continue
            if text.startswith("\\end{", i):
                depth = max(0, depth - 1)
                i += len("\\end{")
                continue
            if depth == 0 and text.startswith("\\item", i):
                positions.append(i)
            i += 1
        if not positions:
            content = self.ensure_paragraph(self.parse_blocks_unwrap(text, base_pos))
            return [{"type": "listItem", "content": content or [{"type": "paragraph"}]}]
        positions.append(n)
        for index, start in enumerate(positions[:-1]):
            cursor = start + len("\\item")
            label = None
            if cursor < n and text[cursor] == "[":
                raw, cursor = read_brackets(text, cursor)
                label = REC.normalize_tex_name(raw)
            body = text[cursor : positions[index + 1]]
            content = self.ensure_paragraph(self.parse_blocks_unwrap(body, base_pos + cursor))
            if not content:
                content = [{"type": "paragraph"}]
            item = {"type": "listItem", "content": content}
            if label:
                item["attrs"] = {"label": label}
            items.append(item)
        return items

    def ensure_paragraph(self, blocks: list) -> list:
        if not blocks:
            return []
        if blocks[0].get("type") != "paragraph":
            return [{"type": "paragraph"}] + blocks
        return blocks

    def table_from_tabular(self, inner: str) -> dict:
        rows = []
        for raw in inner.split("\\\\"):
            cells = [cell.strip() for cell in raw.split("&")]
            if not any(cells):
                continue
            row_cells = []
            for cell in cells:
                inline = self.parse_inline(cell, 0) or [{"type": "text", "text": ""}]
                row_cells.append({"type": "tableCell", "content": [{"type": "paragraph", "content": inline}]})
            rows.append({"type": "tableRow", "content": row_cells})
        if not rows:
            rows = [{"type": "tableRow", "content": [{"type": "tableCell", "content": [{"type": "paragraph"}]}]}]
        return {"type": "table", "content": rows}

    def proof_environment(self, body: str, base_pos: int) -> dict:
        blocks = self.parse_blocks_unwrap(body, base_pos)
        blocks = [block for block in blocks if not (block.get("type") == "paragraph" and not block.get("content"))]
        self.ensure_qed(blocks)
        return {"type": "environment", "attrs": {"kind": "proof"}, "content": [{"type": "environmentHead"}] + blocks}

    def ensure_qed(self, blocks: list) -> None:
        if not blocks or blocks[-1].get("type") != "paragraph":
            blocks.append({"type": "paragraph", "content": [{"type": "qed", "attrs": {"kind": "end"}}]})
            return
        content = blocks[-1].setdefault("content", [])
        if content and content[-1].get("type") == "qed" and content[-1].get("attrs", {}).get("kind") == "end":
            return
        content.append({"type": "qed", "attrs": {"kind": "end"}})

    def statement_node(self, kind: str, name: str, sid: str, links: list[str], body: str, base_pos: int, line: int) -> dict:
        shown, math_changed = math_name(name)
        if math_changed:
            self.add_deviation(
                line,
                f"The statement name {name!r} contains simple mathematics and is written {shown!r}, because a statement name is plain text.",
            )
        content = []
        if shown:
            content.append({"type": "statementName", "content": [{"type": "text", "text": shown}]})
        else:
            content.append({"type": "statementName"})
        proofs = self.extract_proofs(body, base_pos)
        content.extend(self.parse_blocks_unwrap(proofs["body"], base_pos))
        if len(content) == 1:
            content.append({"type": "paragraph"})
        attrs = {"kind": kind, "id": sid}
        if links:
            attrs = {"comments": links, "kind": kind, "id": sid}
        node = {"type": "statement", "attrs": attrs, "content": content}
        return node, [self.proof_environment(item["body"], item["pos"]) for item in proofs["proofs"]]

    def extract_proofs(self, body: str, base_pos: int) -> dict:
        spans = [span for span in REC.match_environments(body) if span["name"] == "proof"]
        if not spans:
            return {"body": body, "proofs": []}
        spans.sort(key=lambda span: span["start"])
        pieces = []
        cursor = 0
        proofs = []
        for span in spans:
            pieces.append(body[cursor : span["start"]])
            proofs.append({"body": body[span["content_start"] : span["inner_end"]], "pos": base_pos + span["content_start"]})
            cursor = span["end"]
        pieces.append(body[cursor:])
        return {"body": "".join(pieces), "proofs": proofs}

    def comments_inside(self, body: str, base_pos: int) -> None:
        for match in re.finditer(r"(?m)^[ \t]*%(.*)$", body):
            text = match.group(1).strip()
            if not text or text.startswith("mk-tex:"):
                continue
            if set(text) <= {"-", "="}:
                continue
            self.add_deviation(
                self.line_of(base_pos + match.start()),
                f"A TeX comment inside the theory-node was not transcribed: {text}",
            )


def strip_comments_keep_newlines(text: str) -> str:
    return REC.strip_tex_comments(text)


def section_entry(ledger: dict, label: str):
    notebook = None
    chapter = None
    part = None
    for item in ledger["outline"]:
        if item.get("kind") == "part":
            part = item
            notebook = item.get("notebook") if isinstance(item.get("notebook"), str) else None
            chapter = None
        elif item.get("kind") == "chapter":
            chapter = item
        elif item.get("texLabel") == label and item.get("kind") == "section":
            return part, chapter, item, notebook
    return None, None, None, None


def ensure_label(entry: dict, ledger: dict) -> str:
    if isinstance(entry.get("texLabel"), str) and entry["texLabel"]:
        return entry["texLabel"]
    title = entry.get("title") or "untitled"
    slug = re.sub(r"\$[^$]*\$", " ", title)
    slug = re.sub(r"[^A-Za-z0-9]+", " ", slug).strip().lower()
    slug = re.sub(r"\s+", " ", slug)
    label = "section: " + slug
    entry["texLabel"] = label
    ledger["questions"].append(
        {
            "section": label,
            "texLine": entry.get("texLine"),
            "question": f"The manuscript has no \\label on the section “{title}”. The ledger label {label} was taken from the title so the section check can name it.",
            "status": "open",
        }
    )
    return label


def empty_doc() -> dict:
    return {"version": 1, "doc": {"type": "doc", "content": [{"type": "paragraph"}]}}


def meta(title: str, stamp: str) -> dict:
    return {"title": title, "aliases": [], "brief": "", "deck": "", "created": stamp, "updated": stamp}


def create_notebook(ledger: dict, part: dict, used: set[str], stamp: str) -> str:
    template = json.loads((ROOT / "OOmU2-javcTjXeumC1sWZ" / "notebook.json").read_text(encoding="utf-8"))
    title, changed = plain_title(part["title"])
    notebook_id = draw_id(used)
    template["title"] = title
    template["created"] = stamp
    template["updated"] = stamp
    directory = ROOT / notebook_id
    directory.mkdir()
    write_json(directory / "notebook.json", template)
    write_json(directory / "sidebar.json", {"version": 1, "items": []})
    part["notebook"] = notebook_id
    if changed:
        ledger["deviations"].append(
            {
                "section": part.get("texLabel") or "",
                "texLine": part.get("texLine"),
                "what": f"The part title {part['title']!r} is written {title!r}. Typography, and simple mathematics in a title, are converted as prose.md states.",
            }
        )
    return notebook_id


def create_chapter(notebook_id: str, chapter: dict, used: set[str], stamp: str, ledger: dict) -> str:
    page_id = draw_id(used)
    title, changed = plain_title(chapter["title"])
    directory = ROOT / notebook_id / page_id
    directory.mkdir()
    write_json(directory / "meta.json", meta(title, stamp))
    write_json(directory / "body.json", empty_doc())
    sidebar_path = ROOT / notebook_id / "sidebar.json"
    sidebar = json.loads(sidebar_path.read_text(encoding="utf-8"))
    sidebar["items"].append({"id": page_id, "children": []})
    write_json(sidebar_path, sidebar)
    chapter["page"] = page_id
    chapter["status"] = "migrated"
    if changed:
        ledger["deviations"].append(
            {
                "section": chapter.get("texLabel") or "",
                "texLine": chapter.get("texLine"),
                "what": f"The chapter title {chapter['title']!r} is written {title!r}. Typography, and simple mathematics in a title, are converted as prose.md states.",
            }
        )
    notebook = json.loads((ROOT / notebook_id / "notebook.json").read_text(encoding="utf-8"))
    notebook["updated"] = stamp
    write_json(ROOT / notebook_id / "notebook.json", notebook)
    return page_id


def add_section_page(notebook_id: str, chapter_page: str, page_id: str) -> None:
    sidebar_path = ROOT / notebook_id / "sidebar.json"
    sidebar = json.loads(sidebar_path.read_text(encoding="utf-8"))
    placed = False
    for item in sidebar["items"]:
        if item.get("id") == chapter_page:
            item.setdefault("children", []).append({"id": page_id, "children": []})
            placed = True
            break
    if not placed:
        sidebar["items"].append({"id": page_id, "children": []})
    write_json(sidebar_path, sidebar)


def source_header_label(text: str) -> str | None:
    match = re.search(r"mk-tex:link\s+tex=\S+::(.+)", text)
    if not match:
        return None
    return match.group(1).strip()


def rewrite_lean_comments(text: str) -> str:
    def rewrite_segment(segment: str) -> str:
        segment = segment.replace("outputs/skeletons/foundations-skeleton.tex", "the theory-node")
        segment = segment.replace("docs/mk-skeleton.tex", "the theory-node")
        return segment

    out = []
    i = 0
    n = len(text)
    while i < n:
        if text.startswith("/-", i) or text.startswith("/--", i):
            start = i
            i += 2
            depth = 1
            while i < n and depth:
                if text.startswith("/-", i):
                    depth += 1
                    i += 2
                    continue
                if text.startswith("-/", i):
                    depth -= 1
                    i += 2
                    continue
                i += 1
            out.append(rewrite_segment(text[start:i]))
            continue
        if text.startswith("--", i):
            end = text.find("\n", i)
            end = n if end < 0 else end
            out.append(rewrite_segment(text[i:end]))
            i = end
            continue
        if text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            out.append(text[i : j + 1])
            i = j + 1
            continue
        out.append(text[i])
        i += 1
    return "".join(out)


def replace_header(text: str, marker: str) -> str:
    stripped = text.lstrip()
    leading = text[: len(text) - len(stripped)]
    prose = []
    rest = stripped
    if stripped.startswith("/-"):
        end = 2
        depth = 1
        while end < len(stripped) and depth:
            if stripped.startswith("/-", end):
                depth += 1
                end += 2
                continue
            if stripped.startswith("-/", end):
                depth -= 1
                end += 2
                if depth == 0:
                    break
                continue
            end += 1
        header = stripped[2 : end - 2 if stripped[end - 2 : end] == "-/" else end]
        rest = stripped[end:]
        if rest.startswith("\n"):
            rest = rest[1:]
        for line in header.splitlines():
            if "mk-tex:" in line:
                continue
            if line.strip():
                prose.append(line.strip())
    lines = ["/-", "  " + marker]
    for line in prose:
        lines.append("  " + line)
    lines.append("-/")
    lines.append("")
    return leading + "\n".join(lines) + rest


def marker_for(old_rel: str, source_text: str, transcriber: Transcriber, current_labels: set[str]) -> tuple[str, str, str]:
    """Return (marker kind, ledger label field, header marker line)."""
    label = source_header_label(source_text)
    if old_rel in WORKSPACE_OLD:
        return "workspace", transcriber.section_label, "mklib:link workspace"
    if not label:
        existing = transcriber.ledger["modules"].get(old_rel)
        if isinstance(existing, dict) and existing.get("marker") == "companion" and isinstance(existing.get("label"), str):
            of = existing["label"]
            return "companion", of, f"mklib:companion of={of}"
        of = HELPER_OF.get(old_rel, "")
        if not of:
            imports = lean_imports(source_text)
            of = REC.tex_path_to_new(imports[0]) if imports else "assets/lean/MkLib.lean"
        transcriber.add_question(
            None,
            f"The module {old_rel} has no mk-tex:link and is imported by a theory-node. It is copied with mklib:companion of={of}.",
        )
        transcriber.add_deviation(
            None,
            f"The module {old_rel} has no TeX label. Its header is mklib:companion of={of}.",
            module=REC.tex_path_to_new(old_rel),
        )
        return "companion", of, f"mklib:companion of={of}"
    env = transcriber.label_env.get(label)
    if env in REC.STATEMENT_KINDS and env not in REC.THEORY_KINDS:
        if old_rel in transcriber.ledger["modules"]:
            return "pending", label, f"mklib:link pending={label}"
        transcriber.add_question(
            transcriber.label_line.get(label),
            f"The module {old_rel} is linked to the left-out {env} {label} and is imported by a theory-node. Its header stays mklib:link pending={label}.",
        )
        return "pending", label, f"mklib:link pending={label}"
    info = transcriber.labels.get(label)
    section_migrated = label in current_labels or (isinstance(info, dict) and info.get("status") == "migrated")
    if section_migrated and isinstance(info, dict) and isinstance(info.get("statement"), str):
        anchor = f"{info['notebook']}/{info['statement']}"
        return "node", label, f"mklib:link node={anchor}"
    if label not in transcriber.labels:
        transcriber.ensure_statement_id(label, "reserved")
    return "pending", label, f"mklib:link pending={label}"


def lean_imports(text: str) -> list[str]:
    found = []
    for match in re.finditer(r"(?m)^import Mk(?:Tex|Lib)\.(\S+)\s*$", text):
        found.append("lean/MkTex/" + match.group(1).replace(".", "/") + ".lean")
    return found


def copy_module(old_rel: str, transcriber: Transcriber, current_labels: set[str], seen: set[str]) -> None:
    if old_rel in seen:
        return
    seen.add(old_rel)
    source = SRC_REPO / old_rel
    if not source.is_file():
        transcriber.add_question(None, f"The import {old_rel} does not exist in the source tree.")
        return
    new_rel = REC.tex_path_to_new(old_rel)
    new_path = ROOT / new_rel
    source_text = source.read_text(encoding="utf-8")
    kind, ledger_label, marker = marker_for(old_rel, source_text, transcriber, current_labels)
    if old_rel in WORKSPACE_OLD:
        if old_rel not in transcriber.ledger["modules"]:
            transcriber.ledger["modules"][old_rel] = {
                "path": new_rel,
                "marker": "workspace",
                "label": transcriber.section_label,
                "sourceSha256": sha256(source),
            }
        for child in lean_imports(source_text):
            copy_module(child, transcriber, current_labels, seen)
        return
    if new_path.is_file():
        record = transcriber.ledger["modules"].get(old_rel)
        if isinstance(record, dict) and record.get("marker") == "pending" and kind == "node":
            text = new_path.read_text(encoding="utf-8")
            text2 = re.sub(
                r"mklib:link pending=.*",
                marker,
                text,
                count=1,
            )
            if text2 != text:
                new_path.write_text(text2, encoding="utf-8")
            record["marker"] = "node"
            record["label"] = ledger_label
        for child in lean_imports(new_path.read_text(encoding="utf-8")):
            copy_module(child, transcriber, current_labels, seen)
        return
    body = source_text.replace("MkTex", "MkLib")
    body = rewrite_lean_comments(body)
    body = replace_header(body, marker)
    if "mk-tex:" in body.split("import", 1)[-1]:
        body = body.replace("mk-tex:", "mklib:")
    new_path.parent.mkdir(parents=True, exist_ok=True)
    new_path.write_text(body, encoding="utf-8")
    transcriber.ledger["modules"][old_rel] = {
        "path": new_rel,
        "marker": kind,
        "label": ledger_label,
        "sourceSha256": sha256(source),
    }
    for child in lean_imports(source_text):
        copy_module(child, transcriber, current_labels, seen)


def sync_barrel() -> None:
    barrel_src = (SRC_REPO / "lean" / "MkTex.lean").read_text(encoding="utf-8")
    wanted = []
    for match in re.finditer(r"(?m)^import MkTex\.(\S+)\s*$", barrel_src):
        old = "lean/MkTex/" + match.group(1).replace(".", "/") + ".lean"
        new = REC.tex_path_to_new(old)
        if "Verifications/" in new:
            continue
        if (ROOT / new).is_file():
            wanted.append("import " + new[len("assets/lean/") :].replace("/", ".").removesuffix(".lean"))
    dest = ROOT / "assets" / "lean" / "MkLib.lean"
    text = dest.read_text(encoding="utf-8")
    head, _imports = text.split("import ", 1)
    # head includes everything before the first import, but split removed the word import.
    if not head.endswith("\n"):
        head += "\n"
    dest.write_text(head + "\n".join(wanted) + "\n", encoding="utf-8")


def migrate(section_label: str) -> dict:
    ledger = json.loads(LEDGER_PATH.read_text(encoding="utf-8"))
    tex = (SRC_REPO / ledger["source"]["tex"]).read_text(encoding="utf-8")
    part, chapter, entry, notebook_id = section_entry(ledger, section_label)
    if entry is None:
        # A section may have a null label that this call already rewrote only in memory.
        raise SystemExit(f"unknown section {section_label}")
    if entry.get("status") == "migrated":
        raise SystemExit(f"section {section_label} is already migrated")
    used = collect_used_ids()
    for info in ledger["labels"].values():
        if isinstance(info, dict) and isinstance(info.get("statement"), str):
            used.add(info["statement"])
    stamp = now_stamp()
    if part is not None and not isinstance(part.get("notebook"), str):
        notebook_id = create_notebook(ledger, part, used, stamp)
    if not isinstance(notebook_id, str):
        raise SystemExit(f"section {section_label} has no notebook")
    if chapter is not None and chapter.get("status") != "migrated":
        create_chapter(notebook_id, chapter, used, stamp, ledger)
    chapter_page = chapter.get("page") if chapter else None
    bounded = REC.section_bounds(tex, entry["texLine"])
    body, base = bounded
    parsed = REC.parse_section_tex(body, base)
    transcriber = Transcriber(tex, ledger, notebook_id, used, section_label)
    # Assign ids before transcription so a node can refer to a later node of the same section.
    id_of = {}
    for statement in parsed["statements"]:
        label = statement.get("label")
        if not label:
            sid = draw_id(used)
            transcriber.add_question(statement["line"], "This theory-node has no \\label. A new statement id was drawn and not recorded under a label.")
        else:
            info = ledger["labels"].get(label)
            if isinstance(info, dict) and info.get("status") == "migrated" and info.get("notebook") == notebook_id:
                sid = info["statement"]
            else:
                sid = transcriber.ensure_statement_id(label, "migrated")
                info = ledger["labels"][label]
                info["status"] = "migrated"
                info["notebook"] = notebook_id
                info["statement"] = sid
        id_of[id(statement)] = sid
    current_labels = {statement["label"] for statement in parsed["statements"] if statement.get("label")}
    # Labels of this section are migrated even before their modules are copied.
    content = []
    linked = []
    for statement in parsed["statements"]:
        label = statement.get("label")
        sid = id_of[id(statement)]
        # Locate the environment body in the section text.
        spans = REC.match_environments(body)
        span = None
        for candidate in spans:
            if candidate["name"] != statement["kind"]:
                continue
            if REC.line_of(body, candidate["start"], base) != statement["line"]:
                continue
            span = candidate
            break
        if span is None:
            raise SystemExit(f"could not locate {statement['kind']} at line {statement['line']}")
        inner = body[span["content_start"] : span["inner_end"]]
        abs_pos = len("\n".join(tex.splitlines()[: base - 1]))
        if base > 1:
            abs_pos += 1
        abs_pos += span["content_start"]
        transcriber.comments_inside(inner, abs_pos)
        inner_clean = strip_comments_keep_newlines(inner)
        links = [f"mklib:link lean={REC.tex_path_to_new(path)}" for path in statement["links"]]
        node, proofs = transcriber.statement_node(
            statement["kind"], statement["name"], sid, links, inner_clean, abs_pos, statement["line"]
        )
        content.append(node)
        content.extend(proofs)
        linked.append({"label": label, "id": sid, "links": links, "line": statement["line"]})
    for item in parsed["left_out"]:
        label = item.get("label")
        if not label:
            continue
        ledger["labels"][label] = {"status": "skipped"}
    title, title_changed = plain_title(entry["title"])
    if title_changed:
        transcriber.add_deviation(
            entry["texLine"],
            f"The section title {entry['title']!r} is written {title!r}. Typography, and simple mathematics in a title, are converted as prose.md states.",
        )
    if not content:
        document = empty_doc()
    else:
        document = {"version": 1, "doc": {"type": "doc", "content": content + [{"type": "paragraph"}]}}
    page_id = entry.get("page") if isinstance(entry.get("page"), str) else draw_id(used)
    page_dir = ROOT / notebook_id / page_id
    page_dir.mkdir(parents=True, exist_ok=True)
    write_json(page_dir / "meta.json", meta(title, stamp))
    write_json(page_dir / "body.json", document)
    if isinstance(chapter_page, str):
        add_section_page(notebook_id, chapter_page, page_id)
    entry["page"] = page_id
    entry["status"] = "migrated"
    entry["reviewed"] = False
    notebook = json.loads((ROOT / notebook_id / "notebook.json").read_text(encoding="utf-8"))
    notebook["updated"] = stamp
    write_json(ROOT / notebook_id / "notebook.json", notebook)
    seen = set()
    for statement in parsed["statements"]:
        for old in statement["links"]:
            copy_module(old, transcriber, current_labels, seen)
    sync_barrel()
    write_json(LEDGER_PATH, ledger)
    return {
        "section": section_label,
        "notebook": notebook_id,
        "page": page_id,
        "title": title,
        "nodes": linked,
        "leftOut": [item.get("label") for item in parsed["left_out"] if item.get("label")],
    }


def next_section(ledger: dict) -> str | None:
    for item in ledger["outline"]:
        if item.get("kind") == "section" and item.get("status") != "migrated":
            if not item.get("texLabel"):
                return ensure_label(item, ledger)
            return item["texLabel"]
    return None


def main(argv=None) -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--section", default=None)
    parser.add_argument("--next", action="store_true")
    args = parser.parse_args(argv)
    if args.next:
        ledger = json.loads(LEDGER_PATH.read_text(encoding="utf-8"))
        label = next_section(ledger)
        if label is None:
            print("No pending section.")
            return 0
        if not any(item.get("texLabel") == label for item in ledger["outline"]):
            write_json(LEDGER_PATH, ledger)
        else:
            # ensure_label may have mutated a null label; persist before migrate reloads.
            write_json(LEDGER_PATH, ledger)
        print(json.dumps(migrate(label), ensure_ascii=False, indent=2))
        return 0
    if not args.section:
        print("name a --section or pass --next", file=sys.stderr)
        return 2
    print(json.dumps(migrate(args.section), ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except SystemExit:
        raise
    except Exception as exc:
        print(f"transcribe error: {exc}", file=sys.stderr)
        raise
