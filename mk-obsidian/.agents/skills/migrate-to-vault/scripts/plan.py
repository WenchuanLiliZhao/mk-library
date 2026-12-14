#!/usr/bin/env python3
"""Read-only planner for migrating theory statements into the vault.

The tool reads a JSON workspace, a TeX skeleton, a label map, and the vault
ledger. It never writes a file.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from collections import defaultdict, deque
from dataclasses import dataclass, field
from pathlib import Path


TEX_THEORY = {"axiom", "definition", "theorem", "lemma", "corollary"}
TEX_FOLLOW = {"notation", "remark"}
APOSTROPHES = str.maketrans({"\u2019": "'", "\u2018": "'"})
LOCAL_DEFINITIONS = frozenset(
    {
        "newcommand",
        "renewcommand",
        "providecommand",
        "def",
        "gdef",
        "edef",
        "let",
        "DeclareMathOperator",
    }
)
ALLOWED_CONTROL_SYMBOLS = frozenset({",", ";", ":", "!", " ", "\\", "&", "_", "#", "%"})
ENV_COMMANDS = frozenset({"begin", "end"})
ALPHABET_COMMANDS = frozenset({"mathcal", "mathscr", "mathfrak", "mathbb", "mathbf", "mathrm", "mathsf", "mathit"})
ENV_TOKEN = re.compile(r"\\(begin|end)\{([^}]+)\}")
LABEL_TOKEN = re.compile(r"\\label\{([^}]*)\}")
LEAN_LINK = re.compile(r"mklib:link\s+lean=assets/lean/(\S+)")
IMPORT_LINE = re.compile(
    r"(?m)^\s*(?:public\s+|private\s+|meta\s+)?import\s+(\S+)"
)
HEADER_RE = re.compile(r"\s*/-(.*?)-\/", re.S)


class PlanError(Exception):
    """A resolution or setup failure. The process exits 2."""


def default_vault() -> Path:
    """Vault root: scripts -> migrate-to-vault -> skills -> .agents -> vault."""
    return Path(__file__).resolve().parents[4]


def default_config() -> Path:
    return Path(__file__).resolve().parents[1] / "config.json"


def norm_key(value: str) -> str:
    """Trim, fold case, and treat ’ and ‘ as '."""
    return value.translate(APOSTROPHES).strip().casefold()


def fold_text(value: str) -> str:
    """Fold case and treat ’ and ‘ as ', keeping internal spaces."""
    return value.translate(APOSTROPHES).casefold()


@dataclass
class NotationRules:
    macros: set[str]
    standard: set[str]
    environments: set[str]
    bare: dict[str, list[str]]
    braced: dict[tuple[str, str], list[str]]


def iter_controls(text: str, start: int, end: int):
    """Yield ``(offset, kind, token)`` for each TeX control in ``text[start:end]``."""
    index = start
    while index < end:
        if text[index] != "\\":
            index += 1
            continue
        if index + 1 >= end:
            yield index, "trailing", ""
            return
        nxt = text[index + 1]
        if ("A" <= nxt <= "Z") or ("a" <= nxt <= "z"):
            cursor = index + 2
            while cursor < end and (("A" <= text[cursor] <= "Z") or ("a" <= text[cursor] <= "z")):
                cursor += 1
            yield index, "word", text[index + 1 : cursor]
            index = cursor
            continue
        yield index, "symbol", nxt
        index += 2


def match_group(text: str, open_index: int, limit: int) -> int | None:
    if open_index >= limit or text[open_index] != "{":
        return None
    depth = 0
    index = open_index
    while index < limit:
        char = text[index]
        if char == "\\" and index + 1 < limit:
            index += 2
            continue
        if char == "{":
            depth += 1
        elif char == "}":
            depth -= 1
            if depth == 0:
                return index + 1
        index += 1
    return None


def first_brace(text: str, index: int) -> str | None:
    while index < len(text) and text[index] in " \t\r\n":
        index += 1
    if index >= len(text) or text[index] != "{":
        return None
    closing = match_group(text, index, len(text))
    if closing is None:
        return None
    return text[index + 1 : closing - 1].strip()


def load_notation(vault: Path) -> NotationRules:
    spec_path = vault / ".agents" / "skills" / "library-check" / "config" / "spec.json"
    if not spec_path.is_file():
        raise PlanError(f"notation spec not found: {spec_path}")
    spec = load_json(spec_path)
    if not isinstance(spec, dict) or not isinstance(spec.get("notation"), dict):
        raise PlanError(f"notation spec is missing an object: {spec_path}")
    notation = spec["notation"]
    macros_file = notation.get("macrosFile")
    environments = notation.get("environments")
    commands = notation.get("standardCommands")
    if not isinstance(macros_file, str) or macros_file == "":
        raise PlanError("notation.macrosFile must be a path")
    if not isinstance(environments, list) or any(not isinstance(item, str) for item in environments):
        raise PlanError("notation.environments must be a list of strings")
    if not isinstance(commands, list) or any(not isinstance(item, str) for item in commands):
        raise PlanError("notation.standardCommands must be a list of strings")
    macros_path = resolve_under(vault, macros_file)
    if not macros_path.is_file():
        raise PlanError(f"notation macros not found: {macros_path}")
    data = load_json(macros_path)
    if not isinstance(data, dict) or not isinstance(data.get("macros"), list):
        raise PlanError(f"notation macros file has no macros list: {macros_path}")
    names: set[str] = set()
    bare: dict[str, list[str]] = {}
    braced: dict[tuple[str, str], list[str]] = {}
    for entry in data["macros"]:
        if not isinstance(entry, dict):
            continue
        raw_name = entry.get("name")
        if not isinstance(raw_name, str) or raw_name == "":
            continue
        names.add(raw_name)
        definition = entry.get("definition")
        if not isinstance(definition, str):
            continue
        for offset, kind, token in iter_controls(definition, 0, len(definition)):
            if kind == "trailing" or token == "":
                continue
            after = offset + (2 if kind == "symbol" else 1 + len(token))
            arg = first_brace(definition, after)
            bucket = bare.setdefault(token, [])
            if raw_name not in bucket:
                bucket.append(raw_name)
            if arg is not None:
                key = (token, re.sub(r"\s+", "", arg))
                braced_bucket = braced.setdefault(key, [])
                if raw_name not in braced_bucket:
                    braced_bucket.append(raw_name)
    return NotationRules(names, set(commands), set(environments), bare, braced)


def candidate_macros(rules: NotationRules, command: str, arg: str | None) -> list[str]:
    """Macros that supply this token.

    A braced token matches only a definition that contains that command with
    the same brace argument, ignoring whitespace. A token with no brace
    argument matches the bare command.
    """
    if command == "":
        return []
    if arg is None:
        return list(rules.bare.get(command, []))
    return list(rules.braced.get((command, re.sub(r"\s+", "", arg)), []))


def gap_tokens(latex: str, rules: NotationRules) -> list[tuple[str, str, str | None]]:
    """Return ``(display token, command, brace argument)`` for each disallowed control."""
    found = []
    limit = len(latex)
    for offset, kind, token in iter_controls(latex, 0, limit):
        if kind == "trailing":
            found.append(("\\", "", None))
            continue
        if kind == "symbol":
            after = offset + 2
        else:
            after = offset + 1 + len(token)
        arg = first_brace(latex, after)
        display = "\\" + token
        shown = display if arg is None else display + "{" + arg + "}"
        if kind == "symbol":
            if token not in ALLOWED_CONTROL_SYMBOLS:
                found.append((shown, token, arg))
            continue
        if token in LOCAL_DEFINITIONS:
            found.append((shown, token, arg))
            continue
        if token in ENV_COMMANDS:
            if arg is None:
                if token not in rules.macros and token not in rules.standard:
                    found.append((display, token, None))
            elif arg not in rules.environments:
                found.append((shown, token, arg))
            continue
        if token in rules.macros:
            continue
        if token in rules.standard:
            if arg is not None and (
                candidate_macros(rules, token, arg)
                or (token in ALPHABET_COMMANDS and len(re.sub(r"\s+", "", arg)) > 1)
            ):
                found.append((shown, token, arg))
            continue
        found.append((shown, token, arg))
    return found


def collect_latex(nodes) -> list[str]:
    found: list[str] = []

    def walk(node) -> None:
        if isinstance(node, dict):
            if node.get("type") in ("inlineMath", "blockMath"):
                latex = (node.get("attrs") or {}).get("latex")
                if isinstance(latex, str) and latex != "":
                    found.append(latex)
            for value in node.values():
                walk(value)
        elif isinstance(node, list):
            for item in node:
                walk(item)

    walk(nodes)
    return found


def formula_nodes(library: Library, sid: str) -> list:
    statement = library.statements[sid]
    span = library.spans.get(sid, {})
    nodes = [statement.block]
    if span.get("proof"):
        nodes.append(span["proof"])
    nodes.extend(span.get("remarks") or [])
    nodes.extend(span.get("after") or [])
    return nodes


def notation_gaps(library: Library, rules: NotationRules, sids: list[str]) -> list[dict]:
    groups: dict[str, dict] = {}
    order: list[str] = []
    for sid in sids:
        for latex in collect_latex(formula_nodes(library, sid)):
            for shown, command, arg in gap_tokens(latex, rules):
                group = groups.get(shown)
                if group is None:
                    group = {
                        "token": shown,
                        "count": 0,
                        "statements": [],
                        "candidateMacros": candidate_macros(rules, command, arg),
                    }
                    groups[shown] = group
                    order.append(shown)
                group["count"] += 1
                if sid not in group["statements"]:
                    group["statements"].append(sid)
    return [groups[token] for token in order]


def format_gap_line(gap: dict) -> str:
    hint = ", ".join(gap["candidateMacros"]) if gap["candidateMacros"] else "no macro"
    ids = ", ".join(gap["statements"]) if gap["statements"] else "(none)"
    return f"  {gap['token']}  count: {gap['count']}  statements: {ids}  hint: {hint}"


def format_notation_gaps(gaps: list[dict]) -> str:
    if not gaps:
        return "notation gaps: none\n"
    lines = ["notation gaps:"]
    lines.extend(format_gap_line(gap) for gap in gaps)
    return "\n".join(lines) + "\n"


def load_json(path: Path):
    try:
        text = path.read_text(encoding="utf-8")
    except FileNotFoundError as exc:
        raise PlanError(f"file not found: {path}") from exc
    except OSError as exc:
        raise PlanError(f"cannot read {path}: {exc}") from exc
    try:
        return json.loads(text)
    except json.JSONDecodeError as exc:
        raise PlanError(f"invalid JSON in {path}: {exc}") from exc


def resolve_under(vault: Path, value: str) -> Path:
    path = Path(value)
    if path.is_absolute():
        return path
    return vault / path


def emit(as_json: bool, data, text: str) -> None:
    if as_json:
        json.dump(data, sys.stdout, ensure_ascii=False, indent=2)
        sys.stdout.write("\n")
        return
    if not text.endswith("\n"):
        text += "\n"
    sys.stdout.write(text)


def strip_lean_comments(text: str) -> str:
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    text = re.sub(r"--.*?$", "", text, flags=re.M)
    return text


# Same tokenization as checkNoMetaLanguage in lean/lakefile.lean. Comments are included.
META_LANGUAGE_IDENTS = (
    "Nat",
    "Int",
    "List",
    "Array",
    "Finset",
    "Multiset",
    "Vector",
    "Option",
    "Bool",
    "String",
    "Char",
    "Prod",
    "Sum",
    "Sigma",
    "PSigma",
    "Subtype",
    "Type",
    "Sort",
    "omega",
    "decide",
)
CHOICE_IDENTS = ("choice", "epsilon", "indefiniteDescription", "some_spec")
CHOOSE_IDENTS = ("choose", "choose_spec")
DESCRIPTION_WITNESSES = (
    "(schemaOfClassComprehension",
    "(exists_output_of_mem_relationDomain",
)
META_LANGUAGE_EXEMPTIONS = (
    ("MkLib/Primitives.lean", "axiom Class : Type"),
    (
        "MkLib/SetTheory/Axioms/SchemaOfClassComprehension.lean",
        "axiom schemaOfClassComprehension {n : Nat} (φ : (Fin (n + 1) → Class) → Prop) :",
    ),
)
_LEAN_SPACE = " \t\r\n"


def _is_ident_char(char: str) -> bool:
    """Lean ``Char.isAlphanum`` plus the extra letters ``isIdentChar`` names."""
    code = ord(char)
    if 48 <= code <= 57 or 65 <= code <= 90 or 97 <= code <= 122:
        return True
    if char in "_'!?":
        return True
    if 0x370 <= code <= 0x3FF or 0x1D00 <= code <= 0x1DBF or 0x2080 <= code <= 0x209C:
        return True
    return False


def _lean_trim(value: str) -> str:
    """Lean ``String.trim``: only space, tab, carriage return, and newline."""
    start = 0
    end = len(value)
    while start < end and value[start] in _LEAN_SPACE:
        start += 1
    while end > start and value[end - 1] in _LEAN_SPACE:
        end -= 1
    return value[start:end]


def _ident_components(line: str) -> list[str]:
    components: list[str] = []
    chunk: list[str] = []

    def flush() -> None:
        if not chunk:
            return
        for piece in "".join(chunk).split("."):
            if piece != "":
                components.append(piece)
        chunk.clear()

    for char in line:
        if _is_ident_char(char) or char == ".":
            chunk.append(char)
        else:
            flush()
    flush()
    return components


def _is_meta_exempt(path: str, line: str) -> bool:
    trimmed = _lean_trim(line)
    return any(path.endswith(suffix) and trimmed == exact for suffix, exact in META_LANGUAGE_EXEMPTIONS)


def _is_description_use(line: str, nxt: str) -> bool:
    after = line.split("choose")[-1]
    if after.startswith("_spec"):
        after = after[5:]
    rest = _lean_trim(nxt) if _lean_trim(after) == "" else _lean_trim(after)
    return any(rest.startswith(prefix) for prefix in DESCRIPTION_WITNESSES)


def rule_conflicts(text: str, path: str | Path) -> list[tuple[int, str]]:
    """Return ``(line, token)`` for each metalanguage hit ``checkNoMetaLanguage`` would report.

    ``line`` is 1-based. ``path`` is matched by suffix against the exempt lines.
    """
    if isinstance(path, Path):
        path_text = path.as_posix()
    else:
        path_text = str(path).replace("\\", "/")
    lines = text.split("\n")
    last = len(lines) - 1
    found: list[tuple[int, str]] = []
    for index, line in enumerate(lines):
        nxt = lines[index + 1] if index < last else ""
        if _is_meta_exempt(path_text, line):
            continue
        idents = set(_ident_components(line))
        hits = [name for name in META_LANGUAGE_IDENTS if name in idents]
        hits.extend(name for name in CHOICE_IDENTS if name in idents)
        chooses = [name for name in CHOOSE_IDENTS if name in idents]
        if chooses and not _is_description_use(line, nxt):
            hits.extend(chooses)
        found.extend((index + 1, token) for token in hits)
    return found


@dataclass
class Page:
    notebook: str
    id: str
    title: str
    role: str
    chapter_id: str
    section_id: str | None
    parent: str | None
    blocks: list


@dataclass
class Statement:
    id: str
    kind: str
    name: str
    aliases: list[str]
    notebook: str
    page_id: str
    chapter_id: str
    section_id: str | None
    reading: int
    module_rels: list[str]
    block: dict


@dataclass
class Module:
    rel: str
    kind: str
    statement_id: str | None
    imports: list[str]
    markers: list[str]
    header_raw: str


@dataclass
class Library:
    vault: Path
    source: Path
    theory_kinds: set[str]
    type_of_kind: dict[str, str]
    notebooks: list[dict]
    pages: dict[str, Page]
    statements: dict[str, Statement]
    reading: list[Statement]
    modules: dict[str, Module]
    labels: dict
    tex_envs: list[dict]
    migrated: dict[str, str]
    spans: dict[str, dict] = field(default_factory=dict)
    import_rewrites: dict[str, str] = field(default_factory=dict)
    _conflict_cache: dict[str, list[dict]] = field(default_factory=dict)
    _owned: dict[str, set[str]] | None = None
    _reach: dict[str, frozenset[str]] = field(default_factory=dict)
    _visiting: set[str] = field(default_factory=set)
    _sreach: dict[str, frozenset[str]] = field(default_factory=dict)
    _direct: dict[str, set[str]] = field(default_factory=dict)

    def vault_type(self, kind: str) -> str:
        return self.type_of_kind.get(kind, kind)

    def owned_files(self, sid: str) -> set[str]:
        if self._owned is None:
            owned: dict[str, set[str]] = defaultdict(set)
            for st in self.statements.values():
                for rel in st.module_rels:
                    owned[st.id].add(rel)
            for rel, mod in self.modules.items():
                if mod.statement_id and mod.statement_id in self.statements:
                    owned[mod.statement_id].add(rel)
            self._owned = owned
        return self._owned.get(sid, set())

    def reachable_from(self, rel: str) -> frozenset[str]:
        cached = self._reach.get(rel)
        if cached is not None:
            return cached
        if rel in self._visiting:
            return frozenset()
        mod = self.modules.get(rel)
        if mod is None:
            self._reach[rel] = frozenset()
            return self._reach[rel]
        self._visiting.add(rel)
        acc = {rel}
        for imp in mod.imports:
            acc |= set(self.reachable_from(imp))
        self._visiting.remove(rel)
        self._reach[rel] = frozenset(acc)
        return self._reach[rel]

    def statement_reach(self, sid: str) -> frozenset[str]:
        cached = self._sreach.get(sid)
        if cached is not None:
            return cached
        acc: set[str] = set()
        for rel in self.owned_files(sid):
            acc |= set(self.reachable_from(rel))
        self._sreach[sid] = frozenset(acc)
        return self._sreach[sid]

    def direct_deps(self, sid: str) -> set[str]:
        cached = self._direct.get(sid)
        if cached is not None:
            return cached
        found: set[str] = set()
        seen: set[str] = set()
        stack = list(self.owned_files(sid))
        while stack:
            rel = stack.pop()
            if rel in seen:
                continue
            seen.add(rel)
            mod = self.modules.get(rel)
            if mod is None:
                continue
            for imp in mod.imports:
                owner = self.modules[imp].statement_id if imp in self.modules else None
                if owner and owner in self.statements and owner != sid:
                    found.add(owner)
                else:
                    stack.append(imp)
        self._direct[sid] = found
        return found

    def ordered_deps(self, sid: str) -> list[str]:
        return sorted(self.direct_deps(sid), key=lambda i: self.statements[i].reading)

    def missing_vaults(self, rels: set[str] | None = None) -> list[str]:
        if rels is None:
            rels = {rel for rel, mod in self.modules.items() if mod.kind == "workspace"}
        missing = []
        for rel in rels:
            mod = self.modules.get(rel)
            if mod is None or mod.kind != "workspace":
                continue
            if not (self.vault / "lean" / rel).is_file():
                missing.append(rel)
        return sorted(missing)

    def all_missing_vaults(self) -> list[str]:
        return self.missing_vaults(None)

    def descendant_pages(self, pid: str) -> set[str]:
        children: dict[str, list[str]] = defaultdict(list)
        for page in self.pages.values():
            if page.parent:
                children[page.parent].append(page.id)
        ids = {pid}
        stack = [pid]
        while stack:
            cur = stack.pop()
            for child in children[cur]:
                if child not in ids:
                    ids.add(child)
                    stack.append(child)
        return ids

    def statements_for_page(self, page: Page) -> list[Statement]:
        if page.role == "chapter":
            return [s for s in self.reading if s.chapter_id == page.id]
        if page.role == "section":
            return [s for s in self.reading if s.section_id == page.id]
        ids = self.descendant_pages(page.id)
        return [s for s in self.reading if s.page_id in ids]


def plain_inline(nodes) -> str:
    parts = []
    for node in nodes or []:
        if not isinstance(node, dict):
            continue
        kind = node.get("type")
        if kind == "text":
            parts.append(node.get("text") or "")
        elif kind == "inlineMath":
            parts.append((node.get("attrs") or {}).get("latex") or "")
        elif kind == "hardBreak":
            parts.append(" ")
    return "".join(parts)


def parse_header(text: str) -> tuple[str, list[str]]:
    match = HEADER_RE.match(text)
    if not match:
        return "", []
    if re.search(r"(?m)^\s*import\b", text[: match.start()]):
        return "", []
    raw = text[match.start() : match.end()]
    markers = []
    for line in match.group(1).splitlines():
        stripped = line.strip()
        if stripped.startswith("mklib:"):
            markers.append(stripped)
    return raw, markers


def classify_marker(marker: str) -> tuple[str, str | None]:
    if marker.startswith("mklib:link node="):
        rest = marker.split("=", 1)[1].strip()
        if "/" not in rest:
            return "other", None
        return "node", rest.split("/", 1)[1].strip()
    if marker.startswith("mklib:link workspace"):
        return "workspace", None
    if marker.startswith("mklib:companion"):
        return "companion", None
    return "other", None


def parse_tex(text: str) -> list[dict]:
    stack = []
    recorded = []
    for token in ENV_TOKEN.finditer(text):
        kind, name = token.group(1), token.group(2).strip()
        if kind == "begin":
            inside = any(frame["theory"] for frame in stack)
            stack.append(
                {
                    "name": name,
                    "start": token.start(),
                    "theory": name in TEX_THEORY,
                    "record": (name in TEX_THEORY or name in TEX_FOLLOW) and not inside,
                }
            )
            continue
        index = None
        for i in range(len(stack) - 1, -1, -1):
            if stack[i]["name"] == name:
                index = i
                break
        if index is None:
            continue
        frame = stack[index]
        del stack[index:]
        if not frame["record"]:
            continue
        chunk = text[frame["start"] : token.end()]
        recorded.append(
            {"name": name, "text": chunk, "labels": LABEL_TOKEN.findall(chunk)}
        )
    envs = []
    for i, env in enumerate(recorded):
        if env["name"] not in TEX_THEORY:
            continue
        follow = []
        for later in recorded[i + 1 :]:
            if later["name"] in TEX_THEORY:
                break
            if later["name"] in TEX_FOLLOW:
                follow.append(later)
        env["follow"] = follow
        envs.append(env)
    return envs


def is_theory_block(block, kinds: set[str]) -> bool:
    return (
        isinstance(block, dict)
        and block.get("type") == "statement"
        and (block.get("attrs") or {}).get("kind") in kinds
    )


def is_remark_block(block) -> bool:
    return (
        isinstance(block, dict)
        and block.get("type") == "statement"
        and (block.get("attrs") or {}).get("kind") == "remark"
    )


def is_proof_block(block) -> bool:
    return (
        isinstance(block, dict)
        and block.get("type") == "environment"
        and (block.get("attrs") or {}).get("kind") == "proof"
    )


def split_blocks(blocks: list, kinds: set[str]) -> list[dict]:
    """Attach the immediate proof, later remarks, and the expository neighbourhood."""
    records = []
    index = 0
    count = len(blocks)
    prefix: list = []
    while index < count:
        block = blocks[index]
        if not is_theory_block(block, kinds):
            prefix.append(block)
            index += 1
            continue
        before = prefix
        index += 1
        proof = None
        if index < count and is_proof_block(blocks[index]):
            proof = blocks[index]
            index += 1
        remarks = []
        after = []
        while index < count and not is_theory_block(blocks[index], kinds):
            if is_remark_block(blocks[index]):
                remarks.append(blocks[index])
            else:
                after.append(blocks[index])
            index += 1
        records.append(
            {
                "block": block,
                "before": before,
                "proof": proof,
                "remarks": remarks,
                "after": after,
            }
        )
        prefix = list(after)
    return records


def walk_sidebar(notebook: str, items: list) -> tuple[dict, list[dict], list[str]]:
    pages: dict = {}
    chapters: list[dict] = []
    order: list[str] = []

    def walk(nodes, chapter_id, section_id, parent):
        for item in nodes:
            if not isinstance(item, dict) or "id" not in item:
                raise PlanError("sidebar item has no id")
            pid = item["id"]
            order.append(pid)
            if chapter_id is None:
                role, chapter, section = "chapter", pid, None
            elif section_id is None:
                role, chapter, section = "section", chapter_id, pid
            else:
                role, chapter, section = "page", chapter_id, section_id
            pages[pid] = {
                "notebook": notebook,
                "id": pid,
                "role": role,
                "chapter_id": chapter,
                "section_id": section,
                "parent": parent,
            }
            children = item.get("children") or []
            if role == "chapter":
                chapters.append({"id": pid, "sections": [c.get("id") for c in children]})
                walk(children, pid, None, pid)
            elif role == "section":
                walk(children, chapter_id, pid, pid)
            else:
                walk(children, chapter_id, section_id, pid)

    walk(items, None, None, None)
    return pages, chapters, order


def load_library(config: dict, vault: Path) -> Library:
    required = (
        "sourceWorkspace",
        "sourceTex",
        "labelMap",
        "ledger",
        "notebooks",
        "theoryKinds",
        "typeOfKind",
    )
    missing = [key for key in required if key not in config]
    if missing:
        raise PlanError("config is missing: " + ", ".join(missing))
    if not isinstance(config["notebooks"], dict):
        raise PlanError("config notebooks must be an object")
    source = resolve_under(vault, config["sourceWorkspace"])
    tex_path = resolve_under(vault, config["sourceTex"])
    label_path = resolve_under(vault, config["labelMap"])
    ledger_path = resolve_under(vault, config["ledger"])
    if not source.is_dir():
        raise PlanError(f"source workspace not found: {source}")
    if not tex_path.is_file():
        raise PlanError(f"TeX file not found: {tex_path}")
    if not label_path.is_file():
        raise PlanError(f"label map not found: {label_path}")
    theory_kinds = set(config["theoryKinds"])
    type_of_kind = dict(config["typeOfKind"])
    import_rewrites = config.get("importRewrites") or {}
    if not isinstance(import_rewrites, dict) or not all(
        isinstance(k, str) and isinstance(v, str) for k, v in import_rewrites.items()
    ):
        raise PlanError("config importRewrites must map module names to module names")
    label_doc = load_json(label_path)
    if not isinstance(label_doc, dict):
        raise PlanError(f"label map is not an object: {label_path}")
    labels = label_doc.get("labels") or {}
    if not isinstance(labels, dict):
        raise PlanError(f"label map has no labels object: {label_path}")
    tex_envs = parse_tex(tex_path.read_text(encoding="utf-8"))
    migrated: dict[str, str] = {}
    if ledger_path.is_file():
        ledger = load_json(ledger_path)
        if not isinstance(ledger, dict):
            raise PlanError(f"ledger is not an object: {ledger_path}")
        for unit in ledger.get("units") or []:
            if not isinstance(unit, dict):
                continue
            source_info = unit.get("source") or {}
            if not isinstance(source_info, dict):
                continue
            sid = source_info.get("statement")
            if isinstance(sid, str) and sid and sid not in migrated:
                node = unit.get("node")
                migrated[sid] = node if isinstance(node, str) else ""

    pages: dict[str, Page] = {}
    notebooks = []
    statements: dict[str, Statement] = {}
    reading_counter = 0
    page_orders: list[tuple[str, list[str]]] = []

    for notebook_id in config["notebooks"]:
        notebook_dir = source / notebook_id
        if not notebook_dir.is_dir():
            raise PlanError(f"notebook not found: {notebook_id}")
        notebook_meta = load_json(notebook_dir / "notebook.json")
        title = ""
        if isinstance(notebook_meta, dict):
            title = notebook_meta.get("title") or ""
        sidebar = load_json(notebook_dir / "sidebar.json")
        if not isinstance(sidebar, dict):
            raise PlanError(f"sidebar is not an object: {notebook_id}")
        raw_pages, chapters, order = walk_sidebar(notebook_id, sidebar.get("items") or [])
        page_orders.append((notebook_id, order))
        for pid, info in raw_pages.items():
            page_dir = notebook_dir / pid
            meta_path = page_dir / "meta.json"
            body_path = page_dir / "body.json"
            if not meta_path.is_file() or not body_path.is_file():
                raise PlanError(f"page is incomplete: {notebook_id}/{pid}")
            meta = load_json(meta_path)
            body = load_json(body_path)
            page_title = meta.get("title") or "" if isinstance(meta, dict) else ""
            if not isinstance(body, dict) or not isinstance(body.get("doc"), dict):
                raise PlanError(f"body is not a document: {notebook_id}/{pid}")
            blocks = body["doc"].get("content") or []
            pages[pid] = Page(
                notebook=notebook_id,
                id=pid,
                title=page_title,
                role=info["role"],
                chapter_id=info["chapter_id"],
                section_id=info["section_id"],
                parent=info["parent"],
                blocks=blocks,
            )
        for chapter in chapters:
            chapter["title"] = pages[chapter["id"]].title if chapter["id"] in pages else ""
            for sid in chapter["sections"]:
                if sid not in pages:
                    raise PlanError(f"sidebar names a missing page: {sid}")
        notebooks.append(
            {
                "id": notebook_id,
                "title": title,
                "chapters": chapters,
                "order": order,
            }
        )

    for notebook_id, order in page_orders:
        for pid in order:
            page = pages[pid]
            for block in page.blocks:
                if not is_theory_block(block, theory_kinds):
                    continue
                attrs = block.get("attrs") or {}
                sid = attrs.get("id") or ""
                if sid in statements:
                    raise PlanError(f"duplicate statement id: {sid}")
                content = block.get("content") or []
                if content and content[0].get("type") == "statementName":
                    name = plain_inline(content[0].get("content"))
                else:
                    name = ""
                rels = []
                for comment in attrs.get("comments") or []:
                    match = LEAN_LINK.search(comment)
                    if match:
                        rels.append(match.group(1))
                aliases = [a for a in (attrs.get("aliases") or []) if isinstance(a, str)]
                statements[sid] = Statement(
                    id=sid,
                    kind=attrs.get("kind") or "",
                    name=name,
                    aliases=aliases,
                    notebook=notebook_id,
                    page_id=pid,
                    chapter_id=page.chapter_id,
                    section_id=page.section_id,
                    reading=reading_counter,
                    module_rels=rels,
                    block=block,
                )
                reading_counter += 1

    modules: dict[str, Module] = {}
    lean_root = source / "assets" / "lean" / "MkLib"
    if lean_root.is_dir():
        for path in sorted(lean_root.rglob("*.lean")):
            if ".lake" in path.parts:
                continue
            rel = path.relative_to(source / "assets" / "lean").as_posix()
            text = path.read_text(encoding="utf-8")
            header_raw, markers = parse_header(text)
            kind, sid = "other", None
            if markers:
                kind, sid = classify_marker(markers[0])
            imports = []
            for match in IMPORT_LINE.finditer(strip_lean_comments(text)):
                mod = match.group(1)
                if mod.startswith("MkLib"):
                    imports.append(mod.replace(".", "/") + ".lean")
            modules[rel] = Module(
                rel=rel,
                kind=kind,
                statement_id=sid,
                imports=imports,
                markers=markers,
                header_raw=header_raw,
            )

    for st in statements.values():
        for rel in st.module_rels:
            mod = modules.get(rel)
            if mod is None:
                continue
            if mod.statement_id is None and mod.kind != "workspace":
                mod.statement_id = st.id
                if mod.kind == "other":
                    mod.kind = "node"

    library = Library(
        vault=vault,
        source=source,
        theory_kinds=theory_kinds,
        type_of_kind=type_of_kind,
        notebooks=notebooks,
        pages=pages,
        statements=statements,
        reading=sorted(statements.values(), key=lambda s: s.reading),
        modules=modules,
        labels=labels,
        tex_envs=tex_envs,
        migrated=migrated,
        import_rewrites=dict(import_rewrites),
    )
    for notebook in notebooks:
        for pid in notebook["order"]:
            page = pages[pid]
            for rec in split_blocks(page.blocks, theory_kinds):
                sid = (rec["block"].get("attrs") or {}).get("id") or ""
                if sid in statements:
                    library.spans[sid] = rec
    return library


class Renderer:
    def __init__(self, library: Library):
        self.library = library

    def inline(self, nodes) -> str:
        parts = []
        for node in nodes or []:
            if not isinstance(node, dict):
                continue
            kind = node.get("type")
            if kind == "text":
                parts.append(self._marks(node.get("text") or "", node.get("marks")))
            elif kind == "inlineMath":
                latex = (node.get("attrs") or {}).get("latex") or ""
                parts.append(f"${latex}$")
            elif kind == "statementRef":
                attrs = node.get("attrs") or {}
                parts.append(self._ref(attrs.get("target") or ""))
            elif kind == "pageRef":
                attrs = node.get("attrs") or {}
                parts.append(self._page_ref(attrs.get("target") or ""))
            elif kind == "footnote":
                parts.append("[^" + ((node.get("attrs") or {}).get("text") or "") + "]")
            elif kind == "hardBreak":
                parts.append("\n")
            elif kind:
                parts.append(f"[{kind}]")
        return "".join(parts)

    def _marks(self, text: str, marks) -> str:
        for mark in marks or []:
            if not isinstance(mark, dict):
                continue
            kind = mark.get("type")
            if kind == "italic":
                text = f"_{text}_"
            elif kind == "bold":
                text = f"**{text}**"
            elif kind == "code":
                text = f"`{text}`"
        return text

    def _ref(self, sid: str) -> str:
        st = self.library.statements.get(sid)
        if st is None:
            label = "UNKNOWN"
        else:
            label = st.name.strip() or st.kind
        if sid in self.library.migrated:
            status = self.library.migrated[sid] or "MIGRATED"
        else:
            status = "NOT MIGRATED"
        return f"[[REF {sid} | {label} | {status}]]"

    def _page_ref(self, pid: str) -> str:
        page = self.library.pages.get(pid)
        title = page.title if page else ""
        return f"[[PAGE {pid} | {title}]]"

    def blocks(self, nodes, indent: str) -> str:
        return "".join(self.block(node, indent) for node in nodes or [])

    def block(self, node, indent: str) -> str:
        if not isinstance(node, dict):
            return ""
        kind = node.get("type")
        attrs = node.get("attrs") or {}
        if kind == "paragraph":
            return indent + self.inline(node.get("content")) + "\n"
        if kind == "heading":
            level = attrs.get("level") or 2
            return indent + ("#" * int(level)) + " " + self.inline(node.get("content")) + "\n"
        if kind == "blockMath":
            latex = attrs.get("latex") or ""
            body = "\n".join(indent + line if line else "" for line in latex.split("\n"))
            return f"{indent}$$\n{body}\n{indent}$$\n"
        if kind in ("bulletList", "orderedList"):
            return self._list(node, indent)
        if kind == "taskList":
            return self._tasks(node, indent)
        if kind == "blockquote":
            inner = self.blocks(node.get("content"), "")
            lines = []
            for line in inner.splitlines():
                lines.append(f"{indent}> {line}\n" if line else f"{indent}>\n")
            return "".join(lines)
        if kind == "codeBlock":
            return self._code(node, indent)
        if kind == "table":
            return self._table(node, indent)
        if kind == "figure":
            return self._figure(node, indent)
        if kind == "horizontalRule":
            return indent + "---\n"
        if kind == "figcaption":
            return indent + self.inline(node.get("content")) + "\n"
        if kind == "statement":
            return self.statement(node).rstrip("\n") + "\n"
        if kind == "environment":
            return self.environment(node).rstrip("\n") + "\n"
        return indent + f"[{kind}]\n"

    def _list(self, node, indent: str) -> str:
        ordered = node.get("type") == "orderedList"
        attrs = node.get("attrs") or {}
        start = attrs.get("start") if attrs.get("start") is not None else 1
        out = []
        for i, item in enumerate(node.get("content") or []):
            mark = f"{start + i}." if ordered else "-"
            body = self.blocks((item or {}).get("content") or [], indent + "  ")
            lines = body.split("\n")
            if lines and lines[-1] == "":
                lines = lines[:-1]
            if not lines:
                out.append(f"{indent}{mark}\n")
                continue
            pad = indent + "  "
            first = lines[0][len(pad) :] if lines[0].startswith(pad) else lines[0]
            out.append(f"{indent}{mark} {first}\n")
            for extra in lines[1:]:
                out.append(extra + "\n")
        return "".join(out)

    def _tasks(self, node, indent: str) -> str:
        out = []
        for item in node.get("content") or []:
            checked = (item.get("attrs") or {}).get("checked")
            mark = "- [x]" if checked else "- [ ]"
            body = self.blocks(item.get("content") or [], indent + "  ")
            lines = body.split("\n")
            if lines and lines[-1] == "":
                lines = lines[:-1]
            first = lines[0] if lines else ""
            pad = indent + "  "
            if first.startswith(pad):
                first = first[len(pad) :]
            out.append(f"{indent}{mark} {first}\n")
            for extra in lines[1:]:
                out.append(extra + "\n")
        return "".join(out)

    def _code(self, node, indent: str) -> str:
        attrs = node.get("attrs") or {}
        lang = attrs.get("language") or ""
        content = node.get("content") or []
        if isinstance(content, str):
            text = content
        else:
            text = "".join(
                (c.get("text") or "") for c in content if isinstance(c, dict) and c.get("type") == "text"
            )
        return f"{indent}```{lang}\n{text}\n{indent}```\n"

    def _table(self, node, indent: str) -> str:
        rows = []
        for row in node.get("content") or []:
            cells = []
            for cell in row.get("content") or []:
                text = self.blocks(cell.get("content") or [], "").replace("\n", " ").strip()
                cells.append(text)
            rows.append(cells)
        if not rows:
            return ""
        width = max(len(row) for row in rows)
        for row in rows:
            while len(row) < width:
                row.append("")
        def fmt(row):
            return indent + "| " + " | ".join(row) + " |\n"
        out = fmt(rows[0])
        out += indent + "| " + " | ".join("---" for _ in rows[0]) + " |\n"
        for row in rows[1:]:
            out += fmt(row)
        return out

    def _figure(self, node, indent: str) -> str:
        attrs = node.get("attrs") or {}
        caps = []
        for child in node.get("content") or []:
            if isinstance(child, dict) and child.get("type") == "figcaption":
                caps.append(self.inline(child.get("content")))
            else:
                caps.append(self.blocks([child], "").strip())
        caption = " ".join(part for part in caps if part).strip()
        form = attrs.get("form") or ""
        src = attrs.get("src") or ""
        return f"{indent}[figure {form}: {src}] {caption}\n"

    def statement(self, block) -> str:
        content = block.get("content") or []
        if content and content[0].get("type") == "statementName":
            name = plain_inline(content[0].get("content")).strip()
            body = content[1:]
        else:
            name = ""
            body = content
        title = name or (block.get("attrs") or {}).get("kind") or "statement"
        md = self.blocks(body, "").strip("\n")
        if md:
            return f"### {title}\n\n{md}"
        return f"### {title}"

    def environment(self, block) -> str:
        content = block.get("content") or []
        head = ""
        body = content
        if content and content[0].get("type") == "environmentHead":
            head = self.inline(content[0].get("content")).strip()
            body = content[1:]
        md = self.blocks(body, "").strip("\n")
        if head and md:
            return head + "\n\n" + md
        return head or md

    def flow(self, blocks) -> str:
        parts = []
        for block in blocks or []:
            if not isinstance(block, dict):
                continue
            kind = block.get("type")
            if kind == "statement":
                rendered = self.statement(block)
            elif kind == "environment":
                rendered = self.environment(block)
            else:
                rendered = self.blocks([block], "").strip("\n")
            if rendered:
                parts.append(rendered)
        return "\n\n".join(parts)


def _unique(query: str, hits: list[Statement]) -> list[Statement]:
    uniq = []
    seen = set()
    for st in hits:
        if st.id not in seen:
            seen.add(st.id)
            uniq.append(st)
    if len(uniq) > 1:
        lines = [f"ambiguous target: {query}"]
        for st in sorted(uniq, key=lambda s: s.reading):
            lines.append(f"  statement {st.id} ({st.name or st.kind})")
        raise PlanError("\n".join(lines))
    return uniq


def match_modules(library: Library, query: str) -> list[str]:
    raw = query.strip().replace("\\", "/")
    files = list(library.modules)

    def eq(left: str, right: str) -> bool:
        return left.casefold() == right.casefold()

    dotted = "." in raw and "/" not in raw and not raw.casefold().endswith(".lean")
    if dotted:
        rel = raw.replace(".", "/") + ".lean"
        return [path for path in files if eq(path, rel)]
    looks_path = (
        "/" in raw
        or raw.casefold().endswith(".lean")
        or raw.casefold().startswith("assets/")
        or raw.casefold().startswith("lean/")
    )
    if not looks_path:
        return [path for path in files if Path(path).stem.casefold() == raw.casefold()]
    text = raw
    if text.casefold().startswith("assets/lean/"):
        text = text[len("assets/lean/") :]
    if text.casefold().startswith("lean/"):
        text = text[len("lean/") :]
    rel = text if text.casefold().endswith(".lean") else text + ".lean"
    hits = [path for path in files if eq(path, rel)]
    if hits:
        return hits
    if "/" not in raw and raw.casefold().endswith(".lean"):
        stem = Path(raw).stem
        return [path for path in files if Path(path).stem.casefold() == stem.casefold()]
    return []


def describe_module(library: Library, rel: str) -> str:
    mod = library.modules.get(rel)
    sid = mod.statement_id if mod else None
    if sid and sid in library.statements:
        st = library.statements[sid]
        return f"statement {st.id} ({st.name or st.kind}) [{rel}]"
    return f"module {rel} (no statement)"


def resolve_target(library: Library, query: str) -> list[Statement]:
    text = query.strip()
    if not text:
        raise PlanError("empty target")
    folded = text.casefold()
    key = norm_key(text)

    id_hits = [st for st in library.statements.values() if st.id.casefold() == folded]
    if id_hits:
        return _unique(text, id_hits)

    label_hits = []
    for label, info in library.labels.items():
        if norm_key(str(label)) != key:
            continue
        if not isinstance(info, dict):
            raise PlanError(f"label {label} is not an object")
        sid = info.get("statement")
        if not isinstance(sid, str) or not sid:
            raise PlanError(f"label {label} has no statement")
        if sid not in library.statements:
            raise PlanError(
                f"label {label} points at statement {sid}, which is not in an enacted notebook"
            )
        label_hits.append(library.statements[sid])
    if label_hits:
        return _unique(text, label_hits)

    files = match_modules(library, text)
    if files:
        if len(files) > 1:
            lines = [f"ambiguous target: {text}"]
            for rel in sorted(files, key=str.casefold):
                lines.append("  " + describe_module(library, rel))
            raise PlanError("\n".join(lines))
        rel = files[0]
        mod = library.modules[rel]
        sid = mod.statement_id
        if not sid or sid not in library.statements:
            raise PlanError(f"module {rel} is not paired with a statement")
        return [library.statements[sid]]

    name_hits = []
    for st in library.statements.values():
        candidates = [st.name, *st.aliases]
        if any(item.strip() and norm_key(item) == key for item in candidates):
            name_hits.append(st)
    if name_hits:
        return _unique(text, name_hits)

    page_hits = []
    seen_pages = set()
    for page in library.pages.values():
        matched = page.id.casefold() == folded or (
            bool(page.title.strip()) and norm_key(page.title) == key
        )
        if matched and page.id not in seen_pages:
            seen_pages.add(page.id)
            page_hits.append(page)
    if page_hits:
        if len(page_hits) > 1:
            lines = [f"ambiguous target: {text}"]
            for page in sorted(page_hits, key=lambda p: (p.notebook, p.id)):
                lines.append(f"  page {page.id} ({page.title})")
            raise PlanError("\n".join(lines))
        return library.statements_for_page(page_hits[0])

    raise PlanError(unresolved_message(library, text))


def _contains(haystack: str, needle: str) -> bool:
    folded = fold_text(needle)
    if folded == "":
        return False
    return folded in fold_text(haystack)


def _statement_label(library: Library, statement: Statement, needle: str) -> str | None:
    if statement.name.strip() and _contains(statement.name, needle):
        return statement.name.strip()
    for alias in statement.aliases:
        if alias.strip() and _contains(alias, needle):
            return alias.strip()
    for label, info in library.labels.items():
        if not isinstance(info, dict) or info.get("statement") != statement.id:
            continue
        if _contains(str(label), needle):
            return str(label)
    return None


def unresolved_message(library: Library, text: str) -> str:
    """Exit text for a target that matches nothing, with up to ten substrings."""
    found: list[tuple[str, str, str]] = []
    seen: set[tuple[str, str]] = set()

    def add(kind: str, ident: str, title: str) -> None:
        if len(found) >= 10:
            return
        key = (kind, ident)
        if key in seen:
            return
        seen.add(key)
        found.append((kind, ident, title))

    for statement in library.reading:
        title = _statement_label(library, statement, text)
        if title is not None:
            add("statement", statement.id, title)
    for notebook in library.notebooks:
        for pid in notebook["order"]:
            page = library.pages[pid]
            if not page.title.strip() or not _contains(page.title, text):
                continue
            kind = "chapter" if page.role == "chapter" else "section"
            add(kind, page.id, page.title)
    lines = [f"cannot resolve target: {text}"]
    for kind, ident, title in found:
        lines.append(f"  {kind} {ident} {title}")
    return "\n".join(lines)


def expand(library: Library, seeds: list[str]) -> tuple[set[str], set[str]]:
    stmts = set(seeds)
    vaults: set[str] = set()
    queue: deque[str] = deque()
    queued: set[str] = set()

    def add(rel: str) -> None:
        if rel and rel not in queued:
            queued.add(rel)
            queue.append(rel)

    for sid in seeds:
        for rel in library.owned_files(sid):
            add(rel)
    while queue:
        rel = queue.popleft()
        mod = library.modules.get(rel)
        if mod is None:
            continue
        if mod.kind == "workspace":
            vaults.add(rel)
        sid = mod.statement_id
        if sid and sid in library.statements and sid not in stmts:
            stmts.add(sid)
            for extra in library.owned_files(sid):
                add(extra)
        for imp in mod.imports:
            add(imp)
    return stmts, vaults


def statement_reason(library: Library, sid: str, seeds: set[str], closure: set[str], printed: set[str]) -> str:
    if sid in seeds:
        return "target"
    parents = [p for p in closure if p != sid and sid in library.direct_deps(p)]
    live = [p for p in parents if p in printed]
    pool = live or parents
    if not pool:
        for parent in closure:
            if parent == sid:
                continue
            if any(rel in library.statement_reach(parent) for rel in library.owned_files(sid)):
                pool.append(parent)
        live = [p for p in pool if p in printed]
        pool = live or pool
    if not pool:
        return "dependency of unknown"
    pool.sort(key=lambda item: library.statements[item].reading)
    return f"dependency of {pool[0]}"


def vault_reason(library: Library, rel: str, closure: set[str], printed: set[str]) -> str:
    users = [sid for sid in closure if rel in library.statement_reach(sid)]
    live = [sid for sid in users if sid in printed]
    pool = live or users
    if not pool:
        return "dependency of unknown"
    pool.sort(key=lambda item: library.statements[item].reading)
    return f"dependency of {pool[0]}"


def sort_key(library: Library, node: tuple[str, str], printed: set[str]):
    if node[0] == "statement":
        st = library.statements[node[1]]
        return (st.reading, 1, st.id)
    rel = node[1]
    users = [
        library.statements[sid].reading
        for sid in printed
        if rel in library.statement_reach(sid)
    ]
    index = min(users) if users else 10**12
    return (index, 0, rel)


def order_units(library: Library, printed: set[str], missing: list[str]) -> list[tuple[str, str]]:
    nodes = [("statement", sid) for sid in printed]
    nodes += [("vault", rel) for rel in missing]
    node_set = set(nodes)
    succ: dict[tuple[str, str], set[tuple[str, str]]] = defaultdict(set)
    indeg = {node: 0 for node in nodes}

    def add_edge(before: tuple[str, str], after: tuple[str, str]) -> None:
        if before == after or before not in node_set or after not in node_set:
            return
        if after not in succ[before]:
            succ[before].add(after)
            indeg[after] += 1

    for sid in printed:
        reach = library.statement_reach(sid)
        for other in printed:
            if other != sid and any(rel in reach for rel in library.owned_files(other)):
                add_edge(("statement", other), ("statement", sid))
        for rel in missing:
            if rel in reach:
                add_edge(("vault", rel), ("statement", sid))
    for rel in missing:
        reach = library.reachable_from(rel)
        for other in missing:
            if other != rel and other in reach:
                add_edge(("vault", other), ("vault", rel))

    ready = [node for node in nodes if indeg[node] == 0]
    order = []
    while ready:
        ready.sort(key=lambda node: sort_key(library, node, printed))
        node = ready.pop(0)
        order.append(node)
        for nxt in succ[node]:
            indeg[nxt] -= 1
            if indeg[nxt] == 0:
                ready.append(nxt)
    if len(order) != len(nodes):
        left = [node for node in nodes if node not in set(order)]
        names = []
        for kind, ident in left:
            names.append(ident if kind == "statement" else f"vault {ident}")
        raise PlanError("import cycle among units: " + ", ".join(names))
    return order


def place_fields(library: Library, st: Statement) -> dict:
    chapter = library.pages[st.chapter_id]
    section = library.pages[st.section_id] if st.section_id else None
    modules = [
        {"from": f"assets/lean/{rel}", "to": f"lean/{rel}"} for rel in st.module_rels
    ]
    return {
        "id": st.id,
        "kind": st.kind,
        "type": library.vault_type(st.kind),
        "name": st.name,
        "aliases": list(st.aliases),
        "chapter": {"id": chapter.id, "title": chapter.title},
        "section": None if section is None else {"id": section.id, "title": section.title},
        "page": st.page_id,
        "unpaired": not st.module_rels,
        "modules": modules,
        "depends": library.ordered_deps(st.id),
    }


def plan_units(library: Library, targets: list[str]) -> tuple[list[dict], str | None]:
    resolved: list[Statement] = []
    seen = set()
    for target in targets:
        for st in resolve_target(library, target):
            if st.id not in seen:
                seen.add(st.id)
                resolved.append(st)
    seeds = [st.id for st in resolved]
    closure, vaults = expand(library, seeds)
    missing = library.missing_vaults(vaults)
    printed = {sid for sid in closure if sid not in library.migrated}
    if not printed and not missing:
        return [], "nothing to migrate for this target"
    seed_set = set(seeds)
    ordered = order_units(library, printed, missing)
    units = []
    for position, (kind, ident) in enumerate(ordered, 1):
        if kind == "vault":
            units.append(
                {
                    "position": position,
                    "role": "vault-module",
                    "source": f"assets/lean/{ident}",
                    "target": f"lean/{ident}",
                    "reason": vault_reason(library, ident, closure, printed),
                }
            )
            continue
        st = library.statements[ident]
        unit = place_fields(library, st)
        unit["position"] = position
        unit["role"] = "statement"
        unit["reason"] = statement_reason(library, ident, seed_set, closure, printed)
        units.append(unit)
    return units, None


def conflicts_for_module(library: Library, rel: str) -> list[dict]:
    """Hits in one source module, as ``module``, ``line``, and ``token``."""
    if not rel:
        return []
    cache = library._conflict_cache
    cached = cache.get(rel)
    if cached is not None:
        return cached
    path = library.source / "assets" / "lean" / rel
    if not path.is_file():
        cache[rel] = []
        return []
    module = f"assets/lean/{rel}"
    text = path.read_text(encoding="utf-8")
    hits = [
        {"module": module, "line": line, "token": token}
        for line, token in rule_conflicts(text, path.as_posix())
    ]
    cache[rel] = hits
    return hits


def conflicts_for_unit(library: Library, unit: dict) -> list[dict]:
    """Hits in the source modules a plan unit or a ``show`` listing names."""
    if unit.get("role") == "vault-module":
        source = unit.get("source") or ""
        prefix = "assets/lean/"
        rel = source[len(prefix) :] if source.startswith(prefix) else source
        return list(conflicts_for_module(library, rel))
    found: list[dict] = []
    for mod in unit.get("modules") or []:
        source = mod.get("from") or ""
        prefix = "assets/lean/"
        rel = source[len(prefix) :] if source.startswith(prefix) else source
        found.extend(conflicts_for_module(library, rel))
    return found


def annotate_redesign(library: Library, units: list[dict]) -> None:
    for unit in units:
        unit["redesign"] = conflicts_for_unit(library, unit)


def remaining_flagged(library: Library) -> list[tuple[str, list[dict]]]:
    """Remaining statements and missing vault modules whose source Lean conflicts."""
    flagged: list[tuple[str, list[dict]]] = []
    for statement in library.reading:
        if statement.id in library.migrated:
            continue
        hits: list[dict] = []
        for rel in statement.module_rels:
            hits.extend(conflicts_for_module(library, rel))
        if hits:
            flagged.append((statement.id, hits))
    for rel in library.all_missing_vaults():
        hits = conflicts_for_module(library, rel)
        if hits:
            flagged.append((f"assets/lean/{rel}", hits))
    return flagged


def _redesign_suffix(unit: dict) -> str:
    count = len(unit.get("redesign") or [])
    if not count:
        return ""
    return f" [redesign: {count} conflicts]"


def format_unit(unit: dict) -> str:
    if unit["role"] == "vault-module":
        return "\n".join(
            [
                f"{unit['position']}. vault-module{_redesign_suffix(unit)}",
                f"   source: {unit['source']} -> {unit['target']}",
                f"   reason: {unit['reason']}",
            ]
        )
    section = unit["section"]
    section_text = "(none)" if section is None else f"{section['title']} ({section['id']})"
    aliases = ", ".join(unit["aliases"]) if unit["aliases"] else "(none)"
    depends = ", ".join(unit["depends"]) if unit["depends"] else "(none)"
    lines = [
        f"{unit['position']}. {unit['id']}{_redesign_suffix(unit)}",
        f"   kind: {unit['kind']}",
        f"   type: {unit['type']}",
        f"   name: {unit['name']}",
        f"   aliases: {aliases}",
        f"   chapter: {unit['chapter']['title']} ({unit['chapter']['id']})",
        f"   section: {section_text}",
        f"   page: {unit['page']}",
        f"   unpaired: {'yes' if unit['unpaired'] else 'no'}",
    ]
    if unit["modules"]:
        for mod in unit["modules"]:
            lines.append(f"   modules: {mod['from']} -> {mod['to']}")
    else:
        lines.append("   modules: (none)")
    lines.append(f"   depends: {depends}")
    lines.append(f"   reason: {unit['reason']}")
    return "\n".join(lines)


def format_hit(hit: dict) -> str:
    return f"{hit['module']}:{hit['line']} {hit['token']}"


def format_redesign(units: list[dict]) -> str:
    flagged = [unit for unit in units if unit.get("redesign")]
    if not flagged:
        return ""
    lines = ["redesign"]
    for unit in flagged:
        label = unit["source"] if unit["role"] == "vault-module" else unit["id"]
        lines.append(label)
        lines.extend(f"  {format_hit(hit)}" for hit in unit["redesign"])
    return "\n".join(lines) + "\n"


def format_plan(units: list[dict], message: str | None, gaps: list[dict]) -> str:
    if message:
        head = message + "\n"
    elif units:
        head = "\n\n".join(format_unit(unit) for unit in units) + "\n"
    else:
        head = ""
    return head + format_notation_gaps(gaps) + format_redesign(units)


def group_counts(library: Library, pred) -> tuple[int, int, int]:
    chosen = [st for st in library.reading if pred(st)]
    theory = len(chosen)
    migrated = sum(1 for st in chosen if st.id in library.migrated)
    unpaired = sum(1 for st in chosen if not st.module_rels)
    return theory, migrated, unpaired


def remain_counts(library: Library, pred) -> tuple[int, int]:
    chosen = [
        st for st in library.reading if pred(st) and st.id not in library.migrated
    ]
    paired = sum(1 for st in chosen if st.module_rels)
    unpaired = sum(1 for st in chosen if not st.module_rels)
    return paired, unpaired


def outline_data(library: Library) -> dict:
    notebooks = []
    for notebook in library.notebooks:
        chapters = []
        for chapter in notebook["chapters"]:
            theory, migrated, unpaired = group_counts(
                library, lambda st, cid=chapter["id"]: st.page_id == cid
            )
            sections = []
            for sid in chapter["sections"]:
                page = library.pages[sid]
                s_theory, s_migrated, s_unpaired = group_counts(
                    library, lambda st, pid=sid: st.section_id == pid
                )
                sections.append(
                    {
                        "id": page.id,
                        "title": page.title,
                        "theory": s_theory,
                        "migrated": s_migrated,
                        "unpaired": s_unpaired,
                    }
                )
            chapters.append(
                {
                    "id": chapter["id"],
                    "title": chapter["title"],
                    "theory": theory,
                    "migrated": migrated,
                    "unpaired": unpaired,
                    "sections": sections,
                }
            )
        notebooks.append({"id": notebook["id"], "title": notebook["title"], "chapters": chapters})
    return {"notebooks": notebooks}


def format_outline(data: dict) -> str:
    lines = []
    for notebook in data["notebooks"]:
        lines.append(f"notebook {notebook['id']}")
        lines.append(f"title: {notebook['title']}")
        for chapter in notebook["chapters"]:
            lines.append(f"chapter {chapter['id']}")
            lines.append(f"  title: {chapter['title']}")
            lines.append(f"  theory: {chapter['theory']}")
            lines.append(f"  migrated: {chapter['migrated']}")
            lines.append(f"  unpaired: {chapter['unpaired']}")
            for section in chapter["sections"]:
                lines.append(f"  section {section['id']}")
                lines.append(f"    title: {section['title']}")
                lines.append(f"    theory: {section['theory']}")
                lines.append(f"    migrated: {section['migrated']}")
                lines.append(f"    unpaired: {section['unpaired']}")
    return "\n".join(lines) + "\n"


def remaining_data(library: Library) -> dict:
    groups = []
    for notebook in library.notebooks:
        for chapter in notebook["chapters"]:
            paired, unpaired = remain_counts(
                library, lambda st, cid=chapter["id"]: st.page_id == cid
            )
            groups.append(
                {
                    "role": "chapter",
                    "notebook": notebook["id"],
                    "id": chapter["id"],
                    "title": chapter["title"],
                    "paired": paired,
                    "unpaired": unpaired,
                }
            )
            for sid in chapter["sections"]:
                page = library.pages[sid]
                s_paired, s_unpaired = remain_counts(
                    library, lambda st, pid=sid: st.section_id == pid
                )
                groups.append(
                    {
                        "role": "section",
                        "notebook": notebook["id"],
                        "id": page.id,
                        "title": page.title,
                        "paired": s_paired,
                        "unpaired": s_unpaired,
                    }
                )
    missing = library.all_missing_vaults()
    groups.append(
        {
            "role": "vault-modules",
            "missing": len(missing),
            "modules": [
                {"source": f"assets/lean/{rel}", "target": f"lean/{rel}"} for rel in missing
            ],
        }
    )
    unmigrated = sum(1 for st in library.reading if st.id not in library.migrated)
    total = unmigrated + len(missing)
    data = {"groups": groups, "remaining": total}
    if total == 0:
        data["message"] = "nothing to migrate"
    return data


def format_remaining(data: dict, redesign_count: int = 0) -> str:
    lines = []
    for group in data["groups"]:
        if group["role"] == "vault-modules":
            lines.append("vault-modules")
            lines.append(f"  missing: {group['missing']}")
            for mod in group["modules"]:
                lines.append(f"  {mod['source']} -> {mod['target']}")
            continue
        lines.append(f"{group['role']} {group['id']}")
        lines.append(f"  title: {group['title']}")
        lines.append(f"  paired: {group['paired']}")
        lines.append(f"  unpaired: {group['unpaired']}")
    if data["remaining"] == 0:
        lines.append("nothing to migrate")
    if redesign_count:
        lines.append(f"redesign: {redesign_count}")
    lines.append(f"remaining: {data['remaining']}")
    return "\n".join(lines) + "\n"


def tex_for_statement(library: Library, sid: str) -> list[tuple[str, dict | None]]:
    found = []
    for label, info in library.labels.items():
        if not isinstance(info, dict) or info.get("statement") != sid:
            continue
        env = None
        for candidate in library.tex_envs:
            if label in candidate["labels"]:
                env = candidate
                break
        found.append((str(label), env))
    return found


def show_statement(library: Library, sid: str, rules: NotationRules) -> tuple[dict, str]:
    exact = [st for st in library.statements.values() if st.id == sid]
    if len(exact) == 1:
        st = exact[0]
    else:
        hits = [item for item in library.statements.values() if item.id.casefold() == sid.casefold()]
        if len(hits) == 1:
            st = hits[0]
        elif len(hits) > 1:
            raise PlanError(f"ambiguous statement id: {sid}")
        else:
            raise PlanError(f"statement not found: {sid}")
    page = library.pages[st.page_id]
    chapter = library.pages[st.chapter_id]
    section = library.pages[st.section_id] if st.section_id else None
    renderer = Renderer(library)
    span = library.spans.get(st.id, {})
    statement_md = renderer.statement(st.block)
    proof_md = renderer.environment(span["proof"]) if span.get("proof") else ""
    remark_md = [renderer.statement(block) for block in span.get("remarks") or []]
    before_md = renderer.flow(span.get("before") or [])
    after_md = renderer.flow(span.get("after") or [])
    redesign: list[dict] = []
    for rel in st.module_rels:
        redesign.extend(conflicts_for_module(library, rel))
    bundle = tex_for_statement(library, st.id)
    if not bundle:
        tex = None
    else:
        envs = []
        following = []
        seen = set()
        labels = []
        for label, env in bundle:
            labels.append(label)
            if env is None:
                envs.append(None)
            else:
                envs.append(env["text"])
                for follow in env.get("follow") or []:
                    if id(follow) not in seen:
                        seen.add(id(follow))
                        following.append(follow["text"])
        tex = {"labels": labels, "environments": envs, "following": following}
    lean = []
    for rel in st.module_rels:
        mod = library.modules.get(rel)
        rewrites = []
        for imp in mod.imports if mod else []:
            name = imp.removesuffix(".lean").replace("/", ".")
            if name in library.import_rewrites:
                rewrites.append({"from": name, "to": library.import_rewrites[name]})
        lean.append(
            {
                "source": f"assets/lean/{rel}",
                "target": f"lean/{rel}",
                "header": mod.header_raw if mod else "",
                "markers": list(mod.markers) if mod else [],
                "missing": mod is None,
                "importRewrites": rewrites,
            }
        )
    data = {
        "page": f"{st.notebook}/{st.page_id}",
        "pageTitle": page.title,
        "chapter": {"id": chapter.id, "title": chapter.title},
        "section": None if section is None else {"id": section.id, "title": section.title},
        "statement": {
            "id": st.id,
            "kind": st.kind,
            "type": library.vault_type(st.kind),
            "name": st.name,
            "aliases": list(st.aliases),
            "unpaired": not st.module_rels,
            "markdown": statement_md,
        },
        "proof": proof_md,
        "remarks": remark_md,
        "before": before_md,
        "after": after_md,
        "tex": tex,
        "lean": lean,
        "notationGaps": notation_gaps(library, rules, [st.id]),
        "redesign": redesign,
    }
    text = format_show(data)
    return data, text


def _or_none(text: str) -> str:
    body = (text or "").strip("\n")
    return body if body else "(none)"


def format_show(data: dict) -> str:
    section = data["section"]
    section_text = "(none)" if section is None else f"{section['title']} ({section['id']})"
    aliases = ", ".join(data["statement"]["aliases"]) if data["statement"]["aliases"] else "(none)"
    lines = [
        f"page: {data['page']}",
        f"page-title: {data['pageTitle']}",
        f"chapter: {data['chapter']['title']} ({data['chapter']['id']})",
        f"section: {section_text}",
        f"statement: {data['statement']['id']}",
        f"kind: {data['statement']['kind']}",
        f"type: {data['statement']['type']}",
        f"name: {data['statement']['name']}",
        f"aliases: {aliases}",
        f"unpaired: {'yes' if data['statement']['unpaired'] else 'no'}",
        "",
        "## statement",
        _or_none(data["statement"]["markdown"]),
        "",
        "## proof",
        _or_none(data["proof"]),
        "",
        "## remarks",
        _or_none("\n\n".join(data["remarks"])),
        "",
        "## before",
        _or_none(data["before"]),
        "",
        "## after",
        _or_none(data["after"]),
        "",
    ]
    tex = data["tex"]
    lines.append("## tex")
    if tex is None:
        lines.append("no TeX label")
        lines.append("")
        lines.append("## tex-after")
        lines.append("(none)")
    else:
        for label, env in zip(tex["labels"], tex["environments"]):
            lines.append(f"label: {label}")
            if env is None:
                lines.append("label not found in the TeX file")
            else:
                lines.append(env.strip("\n"))
        lines.append("")
        lines.append("## tex-after")
        if tex["following"]:
            lines.append("\n\n".join(chunk.strip("\n") for chunk in tex["following"]))
        else:
            lines.append("(none)")
    lines.append("")
    lines.append("## source modules (reference)")
    if not data["lean"]:
        lines.append("(none)")
    else:
        chunks = []
        for mod in data["lean"]:
            block = [f"module: {mod['source']} -> {mod['target']}"]
            if mod["missing"]:
                block.append("(missing source file)")
            elif mod["header"]:
                block.append(mod["header"].strip("\n"))
            else:
                block.append("(no header)")
            if mod["markers"]:
                block.append("markers: " + "; ".join(mod["markers"]))
            for rewrite in mod.get("importRewrites") or []:
                block.append(f"import rewrite: {rewrite['from']} -> {rewrite['to']}")
            chunks.append("\n".join(block))
        lines.append("\n\n".join(chunks))
    lines.append("")
    lines.append("## notation")
    gaps = data.get("notationGaps") or []
    if gaps:
        lines.extend(format_gap_line(gap) for gap in gaps)
    else:
        lines.append("none")
    lines.append("")
    lines.append("## redesign")
    hits = data.get("redesign") or []
    if hits:
        lines.extend(format_hit(hit) for hit in hits)
    else:
        lines.append("redesign: none")
    return "\n".join(lines) + "\n"


def split_args(argv: list[str]) -> tuple[dict, list[str]]:
    options = {"json": False, "config": None, "vault": None}
    rest = []
    index = 0
    while index < len(argv):
        arg = argv[index]
        if arg == "--json":
            options["json"] = True
        elif arg in ("--config", "--vault"):
            if index + 1 >= len(argv):
                raise PlanError(f"missing value for {arg}")
            options[arg[2:]] = argv[index + 1]
            index += 1
        elif arg.startswith("--config=") or arg.startswith("--vault="):
            key, value = arg.split("=", 1)
            options[key[2:]] = value
        else:
            rest.append(arg)
        index += 1
    return options, rest


def command_outline(library: Library, as_json: bool) -> None:
    data = outline_data(library)
    emit(as_json, data, format_outline(data))


def command_remaining(library: Library, as_json: bool) -> None:
    data = remaining_data(library)
    redesign_count = 0 if as_json else len(remaining_flagged(library))
    emit(as_json, data, format_remaining(data, redesign_count))


def command_plan(library: Library, targets: list[str], as_json: bool) -> None:
    if not targets:
        raise PlanError("plan requires a target")
    rules = load_notation(library.vault)
    units, message = plan_units(library, targets)
    annotate_redesign(library, units)
    sids = [unit["id"] for unit in units if unit.get("role") == "statement"]
    gaps = notation_gaps(library, rules, sids)
    data = {"units": units, "notationGaps": gaps}
    if message:
        data["message"] = message
    emit(as_json, data, format_plan(units, message, gaps))


def command_show(library: Library, sid: str, as_json: bool) -> None:
    rules = load_notation(library.vault)
    data, text = show_statement(library, sid, rules)
    emit(as_json, data, text)


def main(argv: list[str] | None = None) -> int:
    try:
        options, rest = split_args(sys.argv[1:] if argv is None else argv)
        if not rest or rest[0] in ("-h", "--help"):
            print(
                "usage: plan.py [--json] [--config PATH] [--vault PATH] "
                "outline | plan TARGET [TARGET ...] | show STATEMENT_ID | remaining",
                file=sys.stderr,
            )
            return 2 if not rest else 0
        vault = Path(options["vault"]).resolve() if options["vault"] else default_vault()
        config_path = Path(options["config"]).resolve() if options["config"] else default_config()
        if not config_path.is_file():
            raise PlanError(f"config not found: {config_path}")
        config = load_json(config_path)
        if not isinstance(config, dict):
            raise PlanError(f"config is not an object: {config_path}")
        library = load_library(config, vault)
        cmd = rest[0]
        if cmd == "outline":
            if len(rest) != 1:
                raise PlanError("outline takes no arguments")
            command_outline(library, options["json"])
        elif cmd == "remaining":
            if len(rest) != 1:
                raise PlanError("remaining takes no arguments")
            command_remaining(library, options["json"])
        elif cmd == "plan":
            command_plan(library, rest[1:], options["json"])
        elif cmd == "show":
            if len(rest) != 2:
                raise PlanError("show requires one statement id")
            command_show(library, rest[1], options["json"])
        else:
            raise PlanError(f"unknown command: {cmd}")
        return 0
    except PlanError as exc:
        print(str(exc), file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
