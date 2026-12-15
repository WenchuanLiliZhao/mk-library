#!/usr/bin/env python3
"""Check an Obsidian vault of wiki-nodes paired with Lean modules. Read-only.

    python3 .agents/skills/library-check/scripts/check.py
    python3 .agents/skills/library-check/scripts/check.py --inventory
    python3 .agents/skills/library-check/scripts/check.py --json

Exit 0 when there is no error, 1 when there is at least one error, and 2 on a
setup error. Warnings do not change the exit code. The vault root defaults to
four directories above the directory that contains this script.
"""

from __future__ import annotations

import argparse
import datetime
import json
import os
import re
import subprocess
import sys
from dataclasses import dataclass, field
from pathlib import Path

DATE_RE = re.compile(r"^\d{4}-\d{2}-\d{2}$")
KEY_RE = re.compile(r"^([A-Za-z_][A-Za-z0-9_-]*):(.*)$")
ITEM_RE = re.compile(r"^[ \t]+-[ \t]+(.*)$")
ATX_RE = re.compile(r"^(#{1,6})([ \t]+(.*))?$")
DECLARATION_ITEM_RE = re.compile(r"^- ([^:\n]+):(?: (.*))?$")
FENCE_OPEN_RE = re.compile(r"^( {0,3})(`{3,})(.*)$")
FENCE_CLOSE_RE = re.compile(r"^( {0,3})(`{3,})[ \t]*$")
ANNOTATION_OPEN_RE = re.compile(r"^[ \t]*>[ \t]*\[!(todo|issue)\]([ \t].*)?$")
ANNOTATION_CALLOUT_RE = re.compile(r"^[ \t]*>[ \t]*\[![A-Za-z]")
BLOCKQUOTE_LINE_RE = re.compile(r"^[ \t]*>")
IMPORT_RE = re.compile(r"^[ \t]*import[ \t]+(\S+)")
WIKILINK_RE = re.compile(r"\[\[([^\]\n]+)\]\]")
WIKILINK_ONLY_RE = re.compile(r"\[\[[^\]\n]+\]\]\Z")
LIST_ITEM_RE = re.compile(r"^[ \t]*(?:[-*+]|\d+\.)[ \t]+\S")
REVIEW_ITEM_RE = re.compile(r"^(\d+)\. ([A-Za-z]+): (\[\[[^\]\n]+\]\])$")
REVIEW_STATUS_RE = re.compile(r"^\t- (Drafted|Ready|Reviewed)$")
REVIEW_UNUSED_RE = re.compile(r"^\t- Unused$")
STATUS_VALUES = ("drafted", "ready", "reviewed")
AGENT_FILE_STEM = "AGENTS"
STATUS_LABEL = {"drafted": "Drafted", "ready": "Ready", "reviewed": "Reviewed"}
MODULE_REST_RE = re.compile(r"[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*\Z")

TEX_COMMANDS = ("\\emph{", "\\textit{", "\\textbf{")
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
MACRO_NAME_RE = re.compile(r"^[A-Za-z]+$")
HASH_ARG_RE = re.compile(r"(?<!\\)#(\d+)")
NOTATION_DRIFT = "notation changed since HEAD; the human reviews it"


class SetupError(Exception):
    """The check cannot start, for instance because the vault root is absent."""


@dataclass
class FieldValue:
    value: object
    line: int
    items: list[tuple[str, int]] | None = None


@dataclass
class Node:
    path: str
    text: str
    body: str
    body_offset: int
    fields: dict[str, FieldValue] | None
    front_error: str | None = None
    front_line: int | None = None


@dataclass
class ModuleInfo:
    path: str
    kind: str | None
    target: str | None
    marker_line: int | None
    marker_text: str | None
    imports: set[str] = field(default_factory=set)


@dataclass
class FileIndex:
    files: set[str]
    md_by_stem: dict[str, list[str]]
    non_md_by_name: dict[str, list[str]]


def spec_path() -> Path:
    return Path(__file__).resolve().parents[1] / "config" / "spec.json"


def default_root() -> Path:
    """Vault root: four directories above the script's directory."""
    return Path(__file__).resolve().parents[4]


def load_spec() -> dict:
    path = spec_path()
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
    except OSError as exc:
        raise SetupError(f"could not read {path} ({exc})") from exc
    except json.JSONDecodeError as exc:
        raise SetupError(f"spec.json is not valid JSON ({exc})") from exc
    required = (
        "fields",
        "types",
        "statuses",
        "sections",
        "requiredSections",
        "forbiddenSections",
        "declaration",
        "proofRequiredFor",
        "vaultModules",
        "barrel",
        "opening",
        "notation",
    )
    missing = [key for key in required if key not in data]
    if missing:
        raise SetupError("spec.json is missing " + ", ".join(missing))
    declaration_spec(data)
    return data


def opening_spec(spec: dict) -> dict:
    opening = spec.get("opening")
    if not isinstance(opening, dict):
        raise SetupError("spec.json opening must be an object")
    path = opening.get("path")
    type_name = opening.get("type")
    if not isinstance(path, str) or path == "":
        raise SetupError("spec.json opening.path must be a relative path")
    if not isinstance(type_name, str) or type_name == "":
        raise SetupError("spec.json opening.type must be a type name")
    if type_name not in spec["types"]:
        raise SetupError("spec.json opening.type is not an allowed type")
    return opening


def _non_negative_int(value: object) -> bool:
    return isinstance(value, int) and not isinstance(value, bool) and value >= 0


def declaration_spec(spec: dict) -> list[dict]:
    """Return the declaration labels in order.

    A malformed ``declaration`` key is a setup error. Each entry is
    ``{"label", "min", "max"}``, and ``max`` is an int or None.
    """
    declaration = spec.get("declaration")
    if not isinstance(declaration, dict):
        raise SetupError("spec.json declaration must be an object")
    raw = declaration.get("labels")
    if not isinstance(raw, list):
        raise SetupError("spec.json declaration.labels must be a list")
    labels: list[dict] = []
    seen: set[str] = set()
    for entry in raw:
        if not isinstance(entry, dict) or not {"label", "min", "max"} <= entry.keys():
            raise SetupError("spec.json declaration.labels entries need label, min, and max")
        label = entry["label"]
        minimum = entry["min"]
        maximum = entry["max"]
        if not isinstance(label, str) or label == "" or ":" in label:
            raise SetupError("spec.json declaration label must be a non-empty string without a colon")
        if label in seen:
            raise SetupError(f"spec.json declaration label '{label}' is repeated")
        seen.add(label)
        if not _non_negative_int(minimum):
            raise SetupError(f"spec.json declaration label '{label}' min must be a non-negative integer")
        if maximum is not None and not _non_negative_int(maximum):
            raise SetupError(f"spec.json declaration label '{label}' max must be a non-negative integer or null")
        if isinstance(maximum, int) and maximum < minimum:
            raise SetupError(f"spec.json declaration label '{label}' max must be at least min")
        labels.append({"label": label, "min": minimum, "max": maximum})
    return labels


def add(findings: list[dict], severity: str, check: int, path: str, line: int | None, message: str) -> None:
    findings.append(
        {
            "severity": severity,
            "check": check,
            "path": path,
            "line": line,
            "message": message,
        }
    )


def unquote_scalar(value: str) -> str:
    if len(value) >= 2 and value[0] == value[-1] and value[0] in "'\"":
        return value[1:-1]
    return value


def split_lines(text: str) -> list[tuple[int, str]]:
    """Return ``(byte offset, line without its newline)`` for each line."""
    lines: list[tuple[int, str]] = []
    pos = 0
    for part in text.splitlines(keepends=True):
        line = part[:-1] if part.endswith("\n") else part
        if line.endswith("\r"):
            line = line[:-1]
        lines.append((pos, line))
        pos += len(part)
    return lines


def line_number(text: str, offset: int) -> int:
    return text.count("\n", 0, offset) + 1


def parse_yaml(lines: list[tuple[int, str]]) -> tuple[dict[str, FieldValue], str | None, int | None]:
    """Parse the restricted front-matter subset. On failure the fields are empty."""
    fields: dict[str, FieldValue] = {}
    index = 0
    total = len(lines)
    while index < total:
        lineno, line = lines[index]
        if line.strip() == "":
            index += 1
            continue
        if line[0] in " \t" or line.lstrip().startswith("-"):
            return {}, "unsupported YAML", lineno
        match = KEY_RE.match(line)
        if not match:
            return {}, "unsupported YAML", lineno
        key, rest = match.group(1), match.group(2)
        if key in fields:
            return {}, "unsupported YAML", lineno
        rest_stripped = rest.strip()
        if rest_stripped == "[]":
            fields[key] = FieldValue([], lineno, [])
            index += 1
            continue
        if rest_stripped == "":
            items: list[tuple[str, int]] = []
            cursor = index + 1
            while cursor < total:
                item_line, item_text = lines[cursor]
                if item_text.strip() == "":
                    cursor += 1
                    continue
                if item_text[0] not in " \t":
                    break
                item_match = ITEM_RE.match(item_text)
                if not item_match:
                    return {}, "unsupported YAML", item_line
                items.append((unquote_scalar(item_match.group(1).strip()), item_line))
                cursor += 1
            if not items:
                return {}, "unsupported YAML", lineno
            fields[key] = FieldValue([value for value, _item_line in items], lineno, items)
            index = cursor
            continue
        fields[key] = FieldValue(unquote_scalar(rest_stripped), lineno, None)
        index += 1
    return fields, None, None


def split_front_matter(text: str) -> tuple[dict[str, FieldValue] | None, str, int, str | None, int | None]:
    """Return fields, body, body offset, error, and error line.

    A missing or unreadable front matter yields ``fields is None``. An empty
    but well-formed document yields an empty field map and no error.
    """
    if text.startswith("\ufeff"):
        text = text[1:]
    if not text.startswith("---"):
        return None, text, 0, "missing front matter", 1
    first_nl = text.find("\n")
    if first_nl == -1 or text[:first_nl].strip() != "---":
        return None, text, 0, "missing front matter", 1
    position = first_nl + 1
    closing: int | None = None
    body_start = len(text)
    while position <= len(text):
        newline = text.find("\n", position)
        if newline == -1:
            line = text[position:]
            if line.strip() == "---":
                closing = position
                body_start = len(text)
            break
        line = text[position:newline]
        if line.endswith("\r"):
            line = line[:-1]
        if line.strip() == "---":
            closing = position
            body_start = newline + 1
            break
        position = newline + 1
    if closing is None:
        return None, text, 0, "unclosed front matter", 1
    yaml_lines = []
    for offset, line in split_lines(text):
        if offset <= first_nl:
            continue
        if offset >= closing:
            break
        yaml_lines.append((line_number(text, offset), line))
    fields, error, error_line = parse_yaml(yaml_lines)
    if error:
        return None, text[body_start:], body_start, error, error_line
    return fields, text[body_start:], body_start, None, None


def section_heading(name: str) -> str:
    return f"## _{name}_"


def skip_formula(text: str, ignore: list[bool], index: int) -> int:
    """Return the index after the formula that opens at ``index``.

    ``index`` points at ``$``. A closed ``$$...$$`` or ``$...$`` is consumed
    whole. An unclosed ``$$`` advances by two characters and an unclosed ``$``
    by one, as the formula mask does, so those dollars are not read again.
    """
    limit = len(text)
    if index + 1 < limit and not ignore[index + 1] and text[index + 1] == "$":
        cursor = index + 2
        while cursor + 1 < limit:
            if not ignore[cursor] and not ignore[cursor + 1] and text.startswith("$$", cursor):
                return cursor + 2
            cursor += 1
        return index + 2
    cursor = index + 1
    while cursor < limit:
        if ignore[cursor]:
            cursor += 1
            continue
        if text[cursor] == "$":
            return cursor + 1
        cursor += 1
    return index + 1


def find_token(text: str, ignore: list[bool], start: int, token: str) -> int | None:
    """Return the next ``token`` at or after ``start``, outside code and formulas.

    Characters already marked in ``ignore``, and ``$...$`` or ``$$...$$``
    formulas, are not searched. Every character of the token must lie outside
    ``ignore``.
    """
    index = start
    limit = len(text)
    size = len(token)
    while index < limit:
        if ignore[index]:
            index += 1
            continue
        if text[index] == "$":
            index = skip_formula(text, ignore, index)
            continue
        if index + size <= limit and text.startswith(token, index) and not any(ignore[index + delta] for delta in range(size)):
            return index
        index += 1
    return None


def iter_comments(text: str, ignore: list[bool]):
    """Yield ``(open, close)`` offsets of ``%%`` comments outside ``ignore``.

    ``close`` is the offset of the closing ``%%``, or ``None`` when the comment
    never ends. A ``%%`` inside a fence, inline code, or a formula is not a
    comment delimiter.
    """
    index = 0
    limit = len(text)
    while index < limit:
        open_at = find_token(text, ignore, index, "%%")
        if open_at is None:
            return
        close_at = find_token(text, ignore, open_at + 2, "%%")
        yield open_at, close_at
        index = limit if close_at is None else close_at + 2


def annotation_line_flags(lines: list[str]) -> list[bool]:
    """Return whether each line belongs to a todo block or an issue block.

    A block opens on ``> [!todo]`` or ``> [!issue]``, and a title may follow.
    Each further line that begins with ``>`` belongs to it. A blank line, a
    line that does not, or a line that opens another callout ends the block.
    Another todo or issue line starts a new block.
    """
    flags = [False] * len(lines)
    index = 0
    total = len(lines)
    while index < total:
        if ANNOTATION_OPEN_RE.match(lines[index]) is None:
            index += 1
            continue
        flags[index] = True
        index += 1
        while index < total:
            line = lines[index]
            if ANNOTATION_OPEN_RE.match(line) is not None:
                break
            if ANNOTATION_CALLOUT_RE.match(line) is not None:
                break
            if BLOCKQUOTE_LINE_RE.match(line) is None:
                break
            flags[index] = True
            index += 1
    return flags


def mask_annotation_blocks(text: str, ignore: list[bool]) -> None:
    """Mark characters of a todo block or an issue block. A newline stays unmarked."""
    parsed = split_lines(text)
    flags = annotation_line_flags([line for _offset, line in parsed])
    for (offset, line), flagged in zip(parsed, flags, strict=True):
        if not flagged:
            continue
        for index in range(len(line)):
            ignore[offset + index] = True


def mask_regions(
    text: str,
    *,
    inline_code: bool,
    display_math: bool,
    inline_math: bool,
    comments: bool = True,
    blocks: bool = False,
) -> list[bool]:
    """Mark characters that typography, headings, or links must ignore.

    Fenced code is always masked. ``comments`` also masks an Obsidian comment
    from its opening ``%%`` through its closing ``%%``; pass false when the
    caller itself reads those comments. A ``%%`` inside a fence, inline code,
    or a formula is not a comment. An unclosed comment is masked through the
    end of the text. ``blocks`` also masks a todo block or an issue block, as
    fenced code is masked.
    """
    ignore = [False] * len(text)
    lines = text.splitlines(keepends=True)
    position = 0
    in_fence = False
    fence_len = 0
    for raw in lines:
        line = raw[:-1] if raw.endswith("\n") else raw
        if line.endswith("\r"):
            line = line[:-1]
        if not in_fence:
            match = FENCE_OPEN_RE.match(line)
            if match:
                in_fence = True
                fence_len = len(match.group(2))
                for index in range(len(line)):
                    ignore[position + index] = True
        else:
            for index in range(len(line)):
                ignore[position + index] = True
            match = FENCE_CLOSE_RE.match(line)
            if match and len(match.group(2)) >= fence_len and match.group(1) == match.group(1):
                # A closing fence has no info string; FENCE_CLOSE_RE already requires that.
                if len(match.group(2)) >= fence_len:
                    in_fence = False
        position += len(raw)

    if blocks:
        mask_annotation_blocks(text, ignore)

    if inline_code:
        index = 0
        limit = len(text)
        while index < limit:
            if ignore[index] or text[index] != "`":
                index += 1
                continue
            end = index
            while end < limit and text[end] == "`" and not ignore[end]:
                end += 1
            if end - index != 1:
                index = end
                continue
            cursor = end
            found: int | None = None
            while cursor < limit:
                if ignore[cursor] or text[cursor] != "`":
                    cursor += 1
                    continue
                run = cursor
                while run < limit and text[run] == "`" and not ignore[run]:
                    run += 1
                if run == cursor + 1:
                    found = cursor
                    break
                cursor = run
            if found is None:
                index = end
                continue
            for cursor in range(index, found + 1):
                ignore[cursor] = True
            index = found + 1

    if display_math or inline_math:
        index = 0
        limit = len(text)
        while index < limit:
            if ignore[index]:
                index += 1
                continue
            if display_math and index + 1 < limit and text.startswith("$$", index) and not ignore[index + 1]:
                cursor = index + 2
                found = None
                while cursor + 1 < limit:
                    if not ignore[cursor] and not ignore[cursor + 1] and text.startswith("$$", cursor):
                        found = cursor
                        break
                    cursor += 1
                if found is None:
                    index += 2
                    continue
                for cursor in range(index, found + 2):
                    ignore[cursor] = True
                index = found + 2
                continue
            if inline_math and text[index] == "$":
                cursor = index + 1
                found = None
                while cursor < limit:
                    if ignore[cursor]:
                        cursor += 1
                        continue
                    if text[cursor] == "$":
                        found = cursor
                        break
                    cursor += 1
                if found is None:
                    index += 1
                    continue
                for cursor in range(index, found + 1):
                    ignore[cursor] = True
                index = found + 1
                continue
            index += 1
    if comments:
        for open_at, close_at in iter_comments(text, ignore):
            stop = len(text) if close_at is None else close_at + 2
            for cursor in range(open_at, stop):
                ignore[cursor] = True
    return ignore


def line_ignored(ignore: list[bool], offset: int, line: str) -> bool:
    return bool(line) and all(ignore[offset + index] for index in range(len(line)))


def visible_line(ignore: list[bool], offset: int, line: str) -> str:
    chars = []
    for index, char in enumerate(line):
        chars.append(" " if ignore[offset + index] else char)
    return "".join(chars)


def is_h3(line: str) -> bool:
    stripped = line.strip()
    if not stripped.startswith("###"):
        return False
    rest = stripped[3:]
    return bool(rest) and rest[0] in " \t" and rest.strip() != ""


def atx_level(line: str) -> int:
    match = ATX_RE.match(line.strip())
    if not match:
        return 0
    return len(match.group(1))


def declaration_item(line: str) -> tuple[str, str] | None:
    """Return the label and text of a top-level declaration item."""
    match = DECLARATION_ITEM_RE.match(line)
    if match is None:
        return None
    text = match.group(2)
    return match.group(1), "" if text is None else text


def blank_block_comments(text: str) -> str:
    chars = list(text)
    index = 0
    limit = len(text)
    while index < limit:
        if text.startswith("/-", index):
            start = index
            index += 2
            depth = 1
            while index < limit and depth:
                if text.startswith("/-", index):
                    depth += 1
                    index += 2
                elif text.startswith("-/", index):
                    depth -= 1
                    index += 2
                else:
                    index += 1
            for cursor in range(start, min(index, limit)):
                if chars[cursor] != "\n":
                    chars[cursor] = " "
        else:
            index += 1
    return "".join(chars)


def parse_header(text: str) -> tuple[str | None, str | None, int | None, str | None]:
    """Return kind, target, marker line, and marker text.

    ``kind`` is ``None`` when the header has no marker, ``unclosed`` when the
    opening comment never ends, and ``multiple`` when more than one marker
    stands in the header.
    """
    index = 0
    limit = len(text)
    while index < limit and text[index] in " \t\r\n":
        index += 1
    if not text.startswith("/-", index):
        return None, None, None, None
    start = index
    index += 2
    depth = 1
    while index < limit and depth:
        if text.startswith("/-", index):
            depth += 1
            index += 2
        elif text.startswith("-/", index):
            depth -= 1
            index += 2
        else:
            index += 1
    end = index
    unclosed = depth != 0
    markers: list[tuple[int, str]] = []
    for offset, line in split_lines(text):
        if offset >= end:
            break
        if offset < start:
            continue
        stripped = line.strip()
        if stripped.startswith("mklib:"):
            markers.append((line_number(text, offset), stripped))
    if unclosed and not markers:
        return "unclosed", None, line_number(text, start), None
    if len(markers) > 1:
        return "multiple", None, markers[0][0], markers[0][1]
    if unclosed:
        return "unclosed", None, line_number(text, start), None
    if not markers:
        return None, None, None, None
    kind, target = classify_marker(markers[0][1])
    return kind, target, markers[0][0], markers[0][1]


def classify_marker(text: str) -> tuple[str, str | None]:
    if text == "mklib:link vault":
        return "vault", None
    node_prefix = "mklib:link node="
    if text.startswith(node_prefix):
        target = text[len(node_prefix) :].strip()
        if target:
            return "node", target
        return "unrecognized", None
    companion_prefix = "mklib:companion of="
    if text.startswith(companion_prefix):
        target = text[len(companion_prefix) :].strip()
        if target:
            return "companion", target
        return "unrecognized", None
    example_prefix = "mklib:example-verification status=verified node="
    if text.startswith(example_prefix):
        target = text[len(example_prefix) :].strip()
        if target:
            return "example", target
        return "unrecognized", None
    return "unrecognized", None


def barrel_module_name(barrel: str) -> str:
    stem = barrel[: -len(".lean")] if barrel.endswith(".lean") else barrel
    return stem.rsplit("/", 1)[-1]


def import_to_rel(name: str, barrel: str) -> str | None:
    module = barrel_module_name(barrel)
    root = barrel[: -len(".lean")] if barrel.endswith(".lean") else barrel
    token = name.strip()
    if token == module:
        return barrel
    prefix = module + "."
    if not token.startswith(prefix):
        return None
    rest = token[len(prefix) :]
    if not MODULE_REST_RE.fullmatch(rest):
        return None
    return root + "/" + rest.replace(".", "/") + ".lean"


def module_imports(text: str, barrel: str) -> set[str]:
    blank = blank_block_comments(text)
    found: set[str] = set()
    for line in blank.splitlines():
        match = IMPORT_RE.match(line)
        if not match:
            continue
        rel = import_to_rel(match.group(1), barrel)
        if rel:
            found.add(rel)
    return found


def transitive(direct: dict[str, set[str]]) -> dict[str, set[str]]:
    nodes = set(direct)
    for deps in direct.values():
        nodes.update(deps)
    reach = {node: set(direct.get(node, ())) for node in nodes}
    changed = True
    while changed:
        changed = False
        for node in nodes:
            extra: set[str] = set()
            for dep in reach[node]:
                extra.update(reach.get(dep, ()))
            extra.difference_update(reach[node])
            if extra:
                reach[node].update(extra)
                changed = True
    return reach


def under_root(root: Path, rel: str) -> Path | None:
    if not rel or rel.startswith("/") or "\\" in rel:
        return None
    parts = rel.split("/")
    if any(part in ("", ".", "..") for part in parts):
        return None
    path = root.joinpath(*parts)
    try:
        path.resolve().relative_to(root.resolve())
    except ValueError:
        return None
    return path


def read_text(path: Path) -> str:
    return path.read_text(encoding="utf-8")


def walk_files(root: Path) -> list[Path]:
    found: list[Path] = []
    for dirpath, dirnames, filenames in os.walk(root):
        dirnames[:] = sorted(name for name in dirnames if not name.startswith("."))
        for name in sorted(filenames):
            path = Path(dirpath) / name
            if path.is_symlink() or not path.is_file():
                continue
            found.append(path)
    return found


def relative(root: Path, path: Path) -> str:
    return path.relative_to(root).as_posix()


def build_index(root: Path, files: list[Path]) -> FileIndex:
    rels: set[str] = set()
    md_by_stem: dict[str, list[str]] = {}
    non_md_by_name: dict[str, list[str]] = {}
    for path in files:
        rel = relative(root, path)
        rels.add(rel)
        name = path.name
        if name.endswith(".md"):
            md_by_stem.setdefault(name[: -len(".md")], []).append(rel)
        else:
            non_md_by_name.setdefault(name, []).append(rel)
    return FileIndex(rels, md_by_stem, non_md_by_name)


def iter_wikilinks(text: str, ignore: list[bool]):
    for match in WIKILINK_RE.finditer(text):
        if any(ignore[index] for index in range(match.start(), match.end())):
            continue
        yield match.start(), match.group(1)


def parse_wikilink_parts(inner: str) -> tuple[str, str | None]:
    """Split a wikilink interior on ``|`` or an escaped ``\\|``.

    The returned text is ``None`` when neither separator is present. A
    separator with nothing after it yields an empty string.
    """
    index = 0
    limit = len(inner)
    while index < limit:
        if inner.startswith("\\|", index):
            return inner[:index].strip(), inner[index + 2 :].strip()
        if inner[index] == "|":
            return inner[:index].strip(), inner[index + 1 :].strip()
        index += 1
    return inner.strip(), None


def split_heading(target: str) -> tuple[str, str | None]:
    if "#" not in target:
        return target.strip(), None
    path, heading = target.split("#", 1)
    return path.strip(), heading.strip()


def link_has_extension(target: str) -> bool:
    leaf = target.rsplit("/", 1)[-1]
    return leaf.rfind(".") > 0


def normalize_link(directory: str, target: str) -> str | None:
    combined = f"{directory}/{target}" if directory else target
    parts: list[str] = []
    for part in combined.split("/"):
        if part in ("", "."):
            continue
        if part == "..":
            if not parts:
                return None
            parts.pop()
            continue
        parts.append(part)
    if not parts:
        return None
    return "/".join(parts)


def resolve_relative_md(source: str, target: str, index: FileIndex) -> str | None:
    """Resolve ``target`` from the directory of ``source`` and require the file."""
    directory = source.rsplit("/", 1)[0] if "/" in source else ""
    normalized = normalize_link(directory, target)
    if normalized is None:
        return None
    if not link_has_extension(target) and not normalized.endswith(".md"):
        normalized += ".md"
    if normalized in index.files:
        return normalized
    return None


def link_path_part(inner: str) -> tuple[str, str | None]:
    raw_target, display = parse_wikilink_parts(inner)
    path_part, _heading = split_heading(raw_target)
    return path_part, display


def field_list(node: Node, key: str) -> list[tuple[str, int]] | None:
    if node.fields is None or key not in node.fields:
        return None
    item = node.fields[key]
    if item.items is None:
        return None
    return item.items


def field_scalar(node: Node, key: str) -> tuple[str, int] | None:
    if node.fields is None or key not in node.fields:
        return None
    item = node.fields[key]
    if item.items is not None or not isinstance(item.value, str):
        return None
    return item.value, item.line


def is_opening_node(node: Node, spec: dict) -> bool:
    opening = spec["opening"]
    if node.path != opening["path"]:
        return False
    type_field = field_scalar(node, "type")
    return type_field is not None and type_field[0] == opening["type"]


def subject_category(slug: str) -> str:
    """Title form of a subject directory: hyphens become spaces, and each word is capitalized."""
    return " ".join(part[:1].upper() + part[1:] for part in slug.split("-") if part)


def expected_category(path: str, spec: dict) -> str | None:
    """The category a node in a subject directory, or the opening node, must carry.

    A note that is not the opening node and does not stand in one subject directory
    has no category derived from a folder. Placement of that note is check 2.
    """
    if path == spec["opening"]["path"]:
        return "Opening"
    prefix = "wiki-nodes/"
    if not path.startswith(prefix) or not path.endswith(".md"):
        return None
    parts = path[len(prefix) :].split("/")
    if len(parts) != 2:
        return None
    return subject_category(parts[0])


def directly_in_wiki_nodes(path: str) -> bool:
    prefix = "wiki-nodes/"
    if not path.startswith(prefix) or not path.endswith(".md"):
        return False
    return "/" not in path[len(prefix) :]


def check_front_matter(findings: list[dict], node: Node, spec: dict) -> None:
    if node.front_error:
        add(findings, "error", 1, node.path, node.front_line, node.front_error)
        return
    assert node.fields is not None
    expected = list(spec["fields"])
    for key in expected:
        if key not in node.fields:
            add(findings, "error", 1, node.path, None, f"missing field {key}")
    for key, item in node.fields.items():
        if key not in expected:
            add(findings, "error", 1, node.path, item.line, f"unexpected field {key}")
    for key in ("aliases", "lean"):
        if key in node.fields and node.fields[key].items is None:
            add(findings, "error", 1, node.path, node.fields[key].line, f"{key} must be a list")
    for key in ("type", "status", "category", "sub-category", "update"):
        if key in node.fields and node.fields[key].items is not None:
            add(findings, "error", 1, node.path, node.fields[key].line, f"{key} must be a scalar")
    type_field = field_scalar(node, "type")
    if type_field and type_field[0] not in spec["types"]:
        add(findings, "error", 1, node.path, type_field[1], f"type '{type_field[0]}' is not an allowed type")
    status_field = field_scalar(node, "status")
    if status_field and status_field[0] not in spec["statuses"]:
        allowed = ", ".join(spec["statuses"])
        add(
            findings,
            "error",
            1,
            node.path,
            status_field[1],
            f"status '{status_field[0]}' is not one of {allowed}",
        )
    subject = field_scalar(node, "category")
    if subject is not None and subject[0] == "":
        add(findings, "error", 1, node.path, subject[1], "category must be a non-empty string")
    expected = expected_category(node.path, spec)
    if subject is not None and expected is not None and subject[0] != expected:
        if node.path == spec["opening"]["path"]:
            message = f"category is '{subject[0]}' but the opening node requires '{expected}'"
        else:
            directory = node.path.split("/")[1]
            message = f"category is '{subject[0]}' but the directory '{directory}' requires '{expected}'"
        add(findings, "error", 1, node.path, subject[1], message)
    subcategory = field_scalar(node, "sub-category")
    if subcategory is not None and subcategory[0] == "":
        add(findings, "error", 1, node.path, subcategory[1], "sub-category must be a non-empty string")
    update_field = field_scalar(node, "update")
    if update_field and not valid_date(update_field[0]):
        add(
            findings,
            "error",
            1,
            node.path,
            update_field[1],
            f"update '{update_field[0]}' is not a calendar date YYYY-MM-DD",
        )
    opening = spec["opening"]
    if type_field and node.path == opening["path"] and type_field[0] != opening["type"]:
        add(findings, "error", 1, node.path, type_field[1], "opening node must have type opening")
    if type_field and node.path != opening["path"] and type_field[0] == opening["type"]:
        add(
            findings,
            "error",
            1,
            node.path,
            type_field[1],
            f"type opening is allowed only on {opening['path']}",
        )


def valid_date(value: str) -> bool:
    if not DATE_RE.fullmatch(value):
        return False
    try:
        datetime.date.fromisoformat(value)
    except ValueError:
        return False
    return True


def filename_slug(title: str) -> str:
    """The filename stem of a title: lowercase, spaces become hyphens, apostrophes drop."""
    for mark in ("’", "'", "ʼ"):
        title = title.replace(mark, "")
    slug = title.lower().replace(" ", "-")
    while "--" in slug:
        slug = slug.replace("--", "-")
    return slug


def check_names(findings: list[dict], nodes: list[Node], index: FileIndex) -> None:
    owners: dict[str, list[str]] = {}
    for node in nodes:
        aliases = field_list(node, "aliases")
        if aliases is None:
            continue
        if not aliases:
            line = node.fields["aliases"].line if node.fields and "aliases" in node.fields else None
            add(findings, "error", 2, node.path, line, "aliases is empty")
            continue
        stem = Path(node.path).name[: -len(".md")]
        first, first_line = aliases[0]
        if filename_slug(first) != stem:
            add(
                findings,
                "error",
                2,
                node.path,
                first_line,
                f"filename '{stem}' is not the slug of the title '{first}'",
            )
        for alias, line in aliases:
            if "-" in alias and alias == stem:
                add(
                    findings,
                    "error",
                    2,
                    node.path,
                    line,
                    f"alias '{alias}' is the filename; the slug is not an alias",
                )
        seen: set[str] = set()
        for alias, line in aliases:
            if alias in seen:
                add(findings, "warning", 2, node.path, line, f"alias '{alias}' is repeated in this node")
                continue
            seen.add(alias)
            owners.setdefault(alias, []).append(node.path)
    for alias, paths in sorted(owners.items()):
        if len(paths) < 2:
            continue
        ordered = sorted(paths)
        for path in ordered:
            others = [other for other in ordered if other != path]
            add(
                findings,
                "error",
                2,
                path,
                None,
                f"alias '{alias}' is also used by {others[0]}",
            )
    for stem, paths in sorted(index.md_by_stem.items()):
        outside_draft = [path for path in paths if not path.startswith("draft/")]
        if len(outside_draft) < 2 or stem == AGENT_FILE_STEM:
            continue
        ordered = sorted(outside_draft)
        for path in ordered[1:]:
            add(
                findings,
                "error",
                2,
                path,
                None,
                f"filename stem '{stem}' is also used by {ordered[0]}",
            )


def collect_sections(
    node: Node, spec: dict
) -> tuple[list[tuple[str, int, list[tuple[int, str, bool, bool]]]], list[dict]]:
    """Return the allowed h2 sections and any heading findings.

    Each section is ``(name, heading line, content lines)``. Content lines are
    ``(file line, text, masked, block)``. ``block`` is a todo block or an
    issue block, and it is not the ``masked`` flag.
    """
    findings_holder: list[dict] = []
    ignore = mask_regions(node.body, inline_code=True, display_math=True, inline_math=False)
    parsed = split_lines(node.body)
    block_at = {
        offset: flagged
        for (offset, _line), flagged in zip(
            parsed, annotation_line_flags([line for _offset, line in parsed]), strict=True
        )
    }
    allowed = {section_heading(name): name for name in spec["sections"]}
    order = {name: index for index, name in enumerate(spec["sections"])}
    sections: list[tuple[str, int, list[tuple[int, str, bool, bool]]]] = []
    seen: list[str] = []
    current_name: str | None = None
    current_line = 0
    current_content: list[tuple[int, str, bool, bool]] = []

    def close() -> None:
        nonlocal current_name, current_content
        if current_name is not None:
            sections.append((current_name, current_line, current_content))
        current_name = None
        current_content = []

    for offset, line in parsed:
        file_line = line_number(node.text, node.body_offset + offset)
        block = block_at[offset]
        if line_ignored(ignore, offset, line):
            if current_name is not None:
                current_content.append((file_line, line, True, block))
            continue
        shown = visible_line(ignore, offset, line).strip()
        match = ATX_RE.match(shown)
        level = len(match.group(1)) if match else 0
        if level == 1 or level == 2:
            close()
            if shown in allowed:
                name = allowed[shown]
                if name in seen:
                    add(findings_holder, "error", 4, node.path, file_line, f"duplicate section {name}")
                elif seen and order[name] < order[seen[-1]]:
                    add(findings_holder, "error", 4, node.path, file_line, f"section {name} is out of order")
                seen.append(name)
                current_name = name
                current_line = file_line
                current_content = []
            else:
                add(findings_holder, "error", 4, node.path, file_line, f"disallowed heading '{shown}'")
            continue
        if current_name is not None:
            current_content.append((file_line, line, False, block))
    close()
    return sections, findings_holder


def check_declaration_section(
    findings: list[dict],
    node: Node,
    heading_line: int,
    content: list[tuple[int, str, bool, bool]],
    labels: list[dict],
) -> None:
    """Check one declaration section. Check 4.

    ``content`` is the line list from ``collect_sections``. A masked line,
    and an unmasked line that starts with a space or a tab, continues the
    current item. A line of a todo block or an issue block is skipped and
    does not continue the item. A blank line is allowed and does not end
    the item.
    """
    order = {item["label"]: index for index, item in enumerate(labels)}
    entry: dict | None = None
    saw = False

    def finish(current: dict | None) -> None:
        if current is None:
            return
        title = current["title"]
        for item in current["items"]:
            if item["known"] and item["text"].strip() == "" and not item["continued"]:
                add(findings, "error", 4, node.path, item["line"], f"empty declaration item '{item['label']}'")
        for spec_item in labels:
            label = spec_item["label"]
            count = current["counts"][label]
            minimum = spec_item["min"]
            maximum = spec_item["max"]
            if count < minimum:
                add(
                    findings,
                    "error",
                    4,
                    node.path,
                    current["line"],
                    f"declaration entry '{title}' needs at least {minimum} '{label}' item(s)",
                )
            if maximum is not None and count > maximum:
                add(
                    findings,
                    "error",
                    4,
                    node.path,
                    current["line"],
                    f"declaration entry '{title}' allows at most {maximum} '{label}' item(s)",
                )

    for content_line, text, masked, block in content:
        if block:
            continue
        if not masked and is_h3(text):
            finish(entry)
            entry = {
                "title": text.strip()[3:].strip(),
                "line": content_line,
                "items": [],
                "counts": {item["label"]: 0 for item in labels},
                "last": -1,
            }
            saw = True
            continue
        if masked:
            if entry is not None and entry["items"]:
                entry["items"][-1]["continued"] = True
            continue
        if entry is None:
            if text.strip():
                add(findings, "error", 4, node.path, content_line, "content before the first declaration entry")
            continue
        if not text.strip():
            continue
        if atx_level(text) >= 4:
            add(findings, "error", 4, node.path, content_line, "heading inside a declaration entry")
            continue
        if text[0] in " \t":
            if entry["items"]:
                entry["items"][-1]["continued"] = True
            continue
        parsed = declaration_item(text)
        if parsed is None:
            add(
                findings,
                "error",
                4,
                node.path,
                content_line,
                f"line outside a labeled item in declaration entry '{entry['title']}'",
            )
            continue
        label, body = parsed
        known = label in order
        if not known:
            add(findings, "error", 4, node.path, content_line, f"unknown declaration label '{label}'")
        else:
            index = order[label]
            if index < entry["last"]:
                add(
                    findings,
                    "error",
                    4,
                    node.path,
                    content_line,
                    f"declaration label '{label}' is out of order in '{entry['title']}'",
                )
            else:
                entry["last"] = index
            entry["counts"][label] += 1
        entry["items"].append(
            {"label": label, "line": content_line, "text": body, "continued": False, "known": known}
        )
    finish(entry)
    if not saw:
        add(findings, "error", 4, node.path, heading_line, "declaration section has no entry")


def check_sections(findings: list[dict], node: Node, spec: dict) -> set[str]:
    labels = declaration_spec(spec)
    sections, heading_findings = collect_sections(node, spec)
    findings.extend(heading_findings)
    names = [name for name, _line, _content in sections]
    present = set(names)
    for name in spec["requiredSections"]:
        if name not in present:
            add(findings, "error", 4, node.path, None, f"missing section {name}")
    node_type = field_scalar(node, "type")
    forbidden = spec["forbiddenSections"]
    if node_type and node_type[0] in forbidden:
        for name in forbidden[node_type[0]]:
            if name in present:
                add(
                    findings,
                    "error",
                    4,
                    node.path,
                    None,
                    f"section {name} is not allowed on {node_type[0]}",
                )
    for name, line, content in sections:
        if name == "Remark":
            found_h3 = False
            for content_line, text, masked, block in content:
                if masked or block:
                    continue
                if is_h3(text):
                    found_h3 = True
                    break
                if text.strip():
                    add(findings, "error", 4, node.path, content_line, "content before the first remark heading")
            if not found_h3:
                add(findings, "error", 4, node.path, line, "remark section has no remark heading")
        elif name == "Declaration":
            check_declaration_section(findings, node, line, content, labels)
    return present


def check_definition_license(findings: list[dict], node: Node, spec: dict, index: FileIndex) -> None:
    """A definition whose statement uses the class-builder links the node that licenses it."""
    license_spec = spec.get("definitionLicense")
    if not isinstance(license_spec, dict):
        return
    macro = license_spec.get("macro")
    license_node = license_spec.get("node")
    if not isinstance(macro, str) or not isinstance(license_node, str):
        raise SetupError("spec.json definitionLicense needs a macro and a node")
    node_type = field_scalar(node, "type")
    if not node_type or node_type[0] != "definition" or is_opening_node(node, spec):
        return
    sections, _heading_findings = collect_sections(node, spec)
    for name, line, content in sections:
        if name != "Statement":
            continue
        text = "\n".join(item for _file_line, item, _masked, block in content if not block)
        if macro not in text:
            return
        for match in WIKILINK_RE.finditer(text):
            path_part, _display = link_path_part(match.group(1))
            if resolve_relative_md(node.path, path_part, index) == license_node:
                return
        add(
            findings,
            "error",
            11,
            node.path,
            line,
            f"the statement uses {macro}...}} and does not link {license_node}",
        )
        return


def node_status(node: Node) -> str | None:
    """The status string when it is drafted, ready, or reviewed."""
    field = field_scalar(node, "status")
    if field is None or field[0] not in STATUS_VALUES:
        return None
    return field[0]


def check_status(findings: list[dict], node: Node, spec: dict, sections: set[str]) -> None:
    status = node_status(node)
    if status is None:
        return
    lean = field_list(node, "lean")
    opening = is_opening_node(node, spec)
    past_draft = status != "drafted"
    if lean is not None:
        if not past_draft and lean and not opening:
            add(findings, "error", 3, node.path, lean[0][1], "status drafted requires an empty lean list")
        if past_draft and not lean:
            line = node.fields["lean"].line if node.fields and "lean" in node.fields else None
            add(findings, "error", 3, node.path, line, "status ready or reviewed requires a non-empty lean list")
    node_type = field_scalar(node, "type")
    if (
        node_type
        and node_type[0] in spec["proofRequiredFor"]
        and past_draft
        and "Proof" not in sections
    ):
        add(findings, "error", 3, node.path, None, f"{node_type[0]} with status {status} requires a Proof section")


def check_formula_delimiters(findings: list[dict], path: str, text: str, first_line: int) -> None:
    """Reject `\\(` `\\[` and a `$$` that shares its line with the formula. Check 8.

    ``text`` is the region under inspection, and ``first_line`` is the file line of its first character.
    """
    ignore = mask_regions(text, inline_code=True, display_math=False, inline_math=False, blocks=True)
    for offset, line in split_lines(text):
        visible = []
        for index, char in enumerate(line):
            if offset + index < len(ignore) and not ignore[offset + index]:
                visible.append(char)
        shown = "".join(visible)
        if not shown.strip():
            continue
        file_line = first_line + line_number(text, offset) - 1
        if "\\(" in shown or "\\)" in shown:
            add(findings, "error", 8, path, file_line, "formula delimiter \\( is not used; write $")
        if "\\[" in shown or "\\]" in shown:
            add(findings, "error", 8, path, file_line, "formula delimiter \\[ is not used; write $$")
        if "$$" in shown and shown.strip() != "$$":
            add(
                findings,
                "error",
                8,
                path,
                file_line,
                "a displayed formula has $$ on its own line, the TeX, and $$ on its own line",
            )
    check_display_attachment(findings, path, text, first_line)


def check_display_attachment(findings: list[dict], path: str, text: str, first_line: int) -> None:
    """A display that continues a sentence is not set off by a blank line. Check 8."""
    ignore = mask_regions(text, inline_code=True, display_math=False, inline_math=False, blocks=True)
    parsed = split_lines(text)
    lines = [line for _offset, line in parsed]
    skipped = []
    for offset, line in parsed:
        hidden = True
        for index in range(len(line)):
            if offset + index < len(ignore) and not ignore[offset + index]:
                hidden = False
                break
        skipped.append(hidden or not line.strip())
    index = 0
    total = len(lines)
    while index < total:
        if lines[index].strip() != "$$" or skipped[index]:
            index += 1
            continue
        close = index + 1
        while close < total and not (lines[close].strip() == "$$" and not skipped[close]):
            close += 1
        if close >= total:
            return
        if index >= 2 and not lines[index - 1].strip() and not skipped[index - 2]:
            previous = lines[index - 2]
            if (
                "$$" not in previous
                and not previous.lstrip().startswith("#")
                and previous.rstrip()[-1:] not in ".?!"
            ):
                offset = parsed[index][0]
                add(
                    findings,
                    "warning",
                    8,
                    path,
                    first_line + line_number(text, offset) - 1,
                    "a displayed formula that continues the preceding sentence has no blank line before $$",
                )
        if close + 2 < total and not lines[close + 1].strip() and not skipped[close + 2]:
            following = lines[close + 2].lstrip()
            if following[:1].islower():
                offset = parsed[close][0]
                add(
                    findings,
                    "warning",
                    8,
                    path,
                    first_line + line_number(text, offset) - 1,
                    "a displayed formula that the sentence continues after has no blank line after $$",
                )
        index = close + 1


CLAIM_OPEN = "**Claim: "


def proof_span(text: str) -> tuple[int, int]:
    match = re.search(r"^## _Proof_[ \t]*$", text, flags=re.M)
    if match is None:
        return (-1, -1)
    following = re.search(r"^#{1,2} ", text[match.end():], flags=re.M)
    end = match.end() + following.start() if following else len(text)
    return (match.end(), end)


def claim_end(text: str, ignore: list[bool], index: int) -> int:
    line_end = text.find("\n", index)
    if line_end < 0:
        line_end = len(text)
    cursor = index + len(CLAIM_OPEN)
    while cursor < line_end - 1:
        if not ignore[cursor] and text.startswith("**", cursor):
            return cursor + 2 if text[cursor - 1] == "." else -1
        cursor += 1
    return -1


def comment_prose_start(text: str, open_at: int, close_at: int) -> int:
    """The offset of the prose after the marker, or after the opening ``%%`` when the marker is absent."""
    line_end = text.find("\n", open_at)
    if line_end < 0 or line_end >= close_at:
        return close_at
    next_end = text.find("\n", line_end + 1)
    if next_end < 0 or next_end > close_at:
        next_end = close_at
    if text[line_end + 1 : next_end].strip() == CORRESPONDENCE_MARKER:
        return next_end + 1 if next_end < close_at else close_at
    return line_end + 1


def check_comment_punctuation(findings: list[dict], node: Node) -> None:
    """The prose of a correspondence comment follows the punctuation of the note. Check 8."""
    body = node.body
    if "%%" not in body:
        return
    ignore = mask_regions(body, inline_code=True, display_math=True, inline_math=True, comments=False, blocks=True)
    for open_at, close_at in iter_comments(body, ignore):
        if close_at is None:
            continue
        index = comment_prose_start(body, open_at, close_at)
        while index < close_at:
            if ignore[index]:
                index += 1
                continue
            if starts(body, ignore, index, "''"):
                report_type(findings, node, index, "TeX closing quote", severity="warning")
                index += 2
                continue
            if starts(body, ignore, index, "``"):
                report_type(findings, node, index, "TeX opening quote", severity="warning")
                index += 2
                continue
            if body[index] == "-":
                end = index
                while end < close_at and body[end] == "-" and not ignore[end]:
                    end += 1
                if end - index >= 2:
                    report_type(findings, node, index, "TeX dash", severity="warning")
                    index = end
                    continue
            char = body[index]
            if char == '"':
                report_type(findings, node, index, "straight double quote", severity="warning")
            elif char == "~":
                report_type(findings, node, index, "tilde", severity="warning")
            elif char == "'":
                report_type(findings, node, index, "ASCII apostrophe", severity="warning")
            index += 1


def check_typography(findings: list[dict], node: Node) -> None:
    check_formula_delimiters(findings, node.path, node.body, line_number(node.text, node.body_offset))
    check_comment_punctuation(findings, node)
    ignore = mask_regions(node.body, inline_code=True, display_math=True, inline_math=True, blocks=True)
    text = node.body
    proof_start, proof_end = proof_span(text)
    index = 0
    limit = len(text)
    while index < limit:
        if ignore[index]:
            index += 1
            continue
        if starts(text, ignore, index, "**"):
            at_line_start = index == 0 or text[index - 1] == "\n"
            in_proof = proof_start <= index < proof_end
            end = claim_end(text, ignore, index) if at_line_start and in_proof and text.startswith(CLAIM_OPEN, index) else -1
            if end > 0:
                index = end
            else:
                report_type(findings, node, index, "bold other than a claim sentence **Claim: ….** opening a paragraph of a proof", severity="warning")
                index += 2
            continue
        if starts(text, ignore, index, "''"):
            report_type(findings, node, index, "TeX closing quote", severity="warning")
            index += 2
            continue
        if starts(text, ignore, index, "``"):
            report_type(findings, node, index, "TeX opening quote", severity="warning")
            index += 2
            continue
        if text[index] == "-" and not ignore[index]:
            end = index
            while end < limit and text[end] == "-" and not ignore[end]:
                end += 1
            if end - index >= 2:
                report_type(findings, node, index, "TeX dash", severity="warning")
                index = end
                continue
        command = matching_command(text, ignore, index)
        if command:
            report_type(findings, node, index, f"TeX command {command}", severity="warning")
            index += len(command)
            continue
        char = text[index]
        if char == '"':
            report_type(findings, node, index, "straight double quote", severity="warning")
        elif char == "~":
            report_type(findings, node, index, "tilde", severity="warning")
        elif char == "'":
            report_type(findings, node, index, "ASCII apostrophe", severity="warning")
        index += 1


def starts(text: str, ignore: list[bool], index: int, needle: str) -> bool:
    end = index + len(needle)
    if end > len(text) or not text.startswith(needle, index):
        return False
    return not any(ignore[cursor] for cursor in range(index, end))


def matching_command(text: str, ignore: list[bool], index: int) -> str | None:
    for command in TEX_COMMANDS:
        if starts(text, ignore, index, command):
            return command
    return None


def report_type(findings: list[dict], node: Node, offset: int, label: str, severity: str = "error") -> None:
    add(
        findings,
        severity,
        8,
        node.path,
        line_number(node.text, node.body_offset + offset),
        label,
    )


def shortest_relative_target(source: str, resolved: str) -> str:
    """Return the shortest vault path from the directory of ``source`` to ``resolved``."""
    directory = source.rsplit("/", 1)[0] if "/" in source else "."
    relative = os.path.relpath(resolved, directory).replace("\\", "/")
    if resolved.endswith(".md") and relative.endswith(".md"):
        relative = relative[: -len(".md")]
    return relative


def display_matches_alias(display: str, alias: str) -> bool:
    """Match an alias exactly. An article stands outside the link."""
    return display == alias


def check_wikilinks(
    findings: list[dict],
    path: str,
    text: str,
    index: FileIndex,
    nodes: dict[str, Node],
    kind: str,
    opening_path: str,
    body_only_offset: int | None = None,
) -> None:
    scan = text if body_only_offset is None else text[body_only_offset:]
    base = 0 if body_only_offset is None else body_only_offset
    ignore = mask_regions(scan, inline_code=True, display_math=False, inline_math=False, comments=False)
    for offset, inner in iter_wikilinks(scan, ignore):
        embed = offset > 0 and scan[offset - 1] == "!"
        line = line_number(text, base + offset)
        path_part, display = link_path_part(inner)
        if not embed and not display:
            add(findings, "error", 6, path, line, f"wikilink [[{inner}]] has no display text")
        malformed = False
        if path_part.startswith("/"):
            add(findings, "error", 6, path, line, "wikilink target starts with /")
            malformed = True
        if path_part.startswith("./"):
            add(findings, "error", 6, path, line, "wikilink target starts with ./")
            malformed = True
        if path_part.endswith(".md"):
            add(findings, "error", 6, path, line, "wikilink target ends with .md")
            malformed = True
        if malformed or path_part == "":
            if path_part == "" and not malformed:
                add(findings, "error", 6, path, line, f"unresolved wikilink [[{inner}]]")
            continue
        resolved = resolve_relative_md(path, path_part, index)
        if resolved is None:
            add(findings, "error", 6, path, line, f"unresolved wikilink [[{inner}]]")
            continue
        expected = shortest_relative_target(path, resolved)
        if path_part != expected:
            add(
                findings,
                "error",
                6,
                path,
                line,
                f"wikilink path is not the shortest relative path; write [[{expected}|...]]",
            )
        if resolved == opening_path and kind != "review":
            add(findings, "error", 6, path, line, "no wiki-node links to the opening node; its words are not linked")
            continue
        if embed or not display or resolved not in nodes:
            continue
        aliases = field_list(nodes[resolved], "aliases")
        if not aliases:
            continue
        if kind == "review":
            if not display_matches_alias(display, aliases[0][0]):
                add(
                    findings,
                    "error",
                    6,
                    path,
                    line,
                    f"wikilink text '{display}' is not the first alias of {resolved}",
                )
        elif not any(display_matches_alias(display, alias) for alias, _line in aliases):
            add(findings, "error", 6, path, line, f"wikilink text '{display}' is not an alias of {resolved}")


def parse_module(path: str, text: str, barrel: str) -> ModuleInfo:
    kind, target, marker_line, marker_text = parse_header(text)
    return ModuleInfo(path, kind, target, marker_line, marker_text, module_imports(text, barrel))


def module_lists(node: Node, rel: str) -> bool:
    listed = field_list(node, "lean")
    if listed is None:
        return False
    return any(item == rel for item, _line in listed)


HUMAN_NOTE = re.compile(r"^\s*-- mklib:note human \d{4}-\d{2}-\d{2}: \S.*$")


CORRESPONDENCE_MARKER = "This comment belongs to the nearest paragraph above, and what follows states that paragraph in full."
HTML_COMMENT_MESSAGE = "a correspondence comment is delimited by %%, not by an HTML comment"


def comment_follows_paragraph(lines: list[str], index: int) -> bool:
    """The comment at ``index`` follows a paragraph or a display, with at most one blank line."""
    blanks = 0
    cursor = index - 1
    while cursor >= 0 and lines[cursor].strip() == "":
        blanks += 1
        if blanks > 1:
            return False
        cursor -= 1
    if cursor < 0:
        return False
    nearest = lines[cursor].strip()
    return not nearest.startswith("#") and nearest != "%%"


def check_correspondence(findings: list[dict], node: Node, spec: dict) -> None:
    """An Obsidian comment in a wiki-node is a correspondence comment. Check 13."""
    body = node.body
    if "%%" not in body and "<!--" not in body:
        return
    ignore = mask_regions(body, inline_code=True, display_math=False, inline_math=False, comments=False, blocks=True)
    if "%%" in body:
        parsed = split_lines(body)
        line_of = [offset for offset, _line in parsed]
        sections, _heading_findings = collect_sections(node, spec)
        section_of: dict[int, str] = {}
        for name, _heading_line, content in sections:
            for file_line, _text, _masked, _block in content:
                section_of[file_line] = name
        lines = [line for _offset, line in parsed]

        def at(offset: int) -> int:
            chosen = 0
            for index, start in enumerate(line_of):
                if start <= offset:
                    chosen = index
                else:
                    break
            return chosen

        for open_at, close_at in iter_comments(body, ignore):
            open_i = at(open_at)
            file_line = line_number(node.text, node.body_offset + open_at)
            close_i = at(close_at) if close_at is not None else None
            own_open = lines[open_i].strip() == "%%"
            own_close = close_i is not None and close_i != open_i and lines[close_i].strip() == "%%"
            if not own_open or not own_close:
                add(
                    findings,
                    "error",
                    13,
                    node.path,
                    file_line,
                    "a correspondence comment has %% on a line of its own, opening and closing",
                )
            if own_open and close_i is not None and close_i > open_i:
                marker_i = open_i + 1
                if marker_i >= close_i or lines[marker_i].strip() != CORRESPONDENCE_MARKER:
                    add(
                        findings,
                        "error",
                        13,
                        node.path,
                        file_line,
                        "an Obsidian comment in a wiki-node opens with the sentence “This comment belongs to the nearest paragraph above, and what follows states that paragraph in full.”",
                    )
                elif marker_i + 1 >= close_i or lines[marker_i + 1].strip() != "":
                    add(
                        findings,
                        "error",
                        13,
                        node.path,
                        file_line,
                        "a blank line follows the opening sentence of a correspondence comment",
                    )
                elif not any(lines[index].strip() for index in range(marker_i + 2, close_i)):
                    add(
                        findings,
                        "error",
                        13,
                        node.path,
                        file_line,
                        "a correspondence comment states the paragraph above in full",
                    )
            if section_of.get(file_line) not in ("Statement", "Proof"):
                add(
                    findings,
                    "error",
                    13,
                    node.path,
                    file_line,
                    "a correspondence comment stands in ## _Statement_ or ## _Proof_",
                )
            if not comment_follows_paragraph(lines, open_i):
                add(
                    findings,
                    "error",
                    13,
                    node.path,
                    file_line,
                    "a correspondence comment follows its paragraph, on the next line or after one blank line",
                )
    if "<!--" not in body:
        return
    index = 0
    limit = len(body)
    while index < limit:
        open_at = find_token(body, ignore, index, "<!--")
        if open_at is None:
            return
        add(
            findings,
            "error",
            13,
            node.path,
            line_number(node.text, node.body_offset + open_at),
            HTML_COMMENT_MESSAGE,
        )
        close_at = find_token(body, ignore, open_at + 4, "-->")
        if close_at is None:
            return
        index = close_at + 3


def check_human_notes(findings: list[dict], path: str, text: str, info: ModuleInfo) -> None:
    for number, line in enumerate(text.splitlines(), start=1):
        if "mklib:note" not in line:
            continue
        if not HUMAN_NOTE.match(line):
            add(findings, "error", 12, path, number, "a note comment has the form -- mklib:note human YYYY-MM-DD: <reason>")
        elif info.kind != "node":
            add(findings, "error", 12, path, number, "a note comment stands only in a module paired with a wiki-node")


def check_linked_module(findings: list[dict], path: str, info: ModuleInfo, nodes: dict[str, Node]) -> None:
    target = info.target or ""
    if target not in nodes:
        add(findings, "error", 5, path, info.marker_line, f"names a missing wiki-node '{target}'")
        return
    if not module_lists(nodes[target], path):
        add(findings, "error", 5, path, info.marker_line, "wiki-node does not list this module")


def check_modules(
    findings: list[dict],
    root: Path,
    modules: dict[str, ModuleInfo],
    nodes: dict[str, Node],
    spec: dict,
    barrel_info: ModuleInfo | None,
) -> None:
    vault = set(spec["vaultModules"])
    barrel = spec["barrel"]
    opening_path = spec["opening"]["path"]
    obsolete = "obsolete marker; vault modules name the opening node"
    if barrel_info is not None and barrel_info.kind not in (None,):
        if barrel_info.kind == "unclosed":
            add(findings, "error", 5, barrel, barrel_info.marker_line, "unclosed header comment")
        else:
            add(findings, "error", 5, barrel, barrel_info.marker_line, "barrel has a marker")
    for path, info in sorted(modules.items()):
        if info.kind == "unclosed":
            add(findings, "error", 5, path, info.marker_line, "unclosed header comment")
            continue
        if info.kind == "multiple":
            add(findings, "error", 5, path, info.marker_line, "multiple markers")
            continue
        if info.kind == "vault":
            add(findings, "error", 5, path, info.marker_line, obsolete)
            continue
        if path in vault:
            if info.kind == "node" and info.target == opening_path:
                check_linked_module(findings, path, info, nodes)
            elif info.kind == "node":
                shown = info.target or ""
                add(
                    findings,
                    "error",
                    5,
                    path,
                    info.marker_line,
                    f"vault module names '{shown}' instead of the opening node",
                )
            else:
                add(findings, "error", 5, path, info.marker_line, "vault module must name the opening node")
            continue
        if info.kind is None:
            add(findings, "error", 5, path, None, "unmarked module")
        elif info.kind == "unrecognized":
            shown = info.marker_text or ""
            add(findings, "error", 5, path, info.marker_line, f"unrecognized marker '{shown}'")
        elif info.kind == "node":
            check_linked_module(findings, path, info, nodes)
        elif info.kind in ("companion", "example"):
            pass
    opening = nodes.get(opening_path)
    if opening is not None:
        entries = field_list(opening, "lean")
        if entries is not None:
            listed = {rel for rel, _line in entries}
            for rel, line in entries:
                if rel not in vault and rel != barrel:
                    add(findings, "error", 5, opening.path, line, "opening node lists a module that is not a vault module")
            lean_line = opening.fields["lean"].line if opening.fields and "lean" in opening.fields else None
            for rel in sorted(vault - listed):
                add(findings, "error", 5, opening.path, lean_line, f"opening node does not list vault module {rel}")
    for node in nodes.values():
        entries = field_list(node, "lean")
        if entries is None:
            continue
        for rel, line in entries:
            if rel == barrel:
                add(findings, "error", 5, node.path, line, "barrel is listed in lean")
                continue
            full = under_root(root, rel)
            if full is None:
                add(findings, "error", 5, node.path, line, f"invalid module path '{rel}'")
                continue
            if not full.is_file():
                add(findings, "error", 5, node.path, line, "listed module does not exist")
                continue
            info = modules.get(rel)
            if info is None:
                add(findings, "error", 5, node.path, line, "listed module does not exist")
                continue
            if node.path != opening_path and rel in vault:
                add(findings, "error", 5, node.path, line, "only the opening node may list a vault module")
                continue
            if info.kind != "node" or info.target != node.path:
                add(findings, "error", 5, node.path, line, "module header does not link this node")


def check_lean_order(findings: list[dict], nodes: list[Node], reach: dict[str, set[str]]) -> None:
    for node in nodes:
        entries = field_list(node, "lean")
        if not entries:
            continue
        for index, (src, line) in enumerate(entries):
            deps = reach.get(src, set())
            if src in deps:
                add(findings, "error", 7, node.path, line, f"{src} imports itself")
            for other, (dst, _dst_line) in enumerate(entries):
                if other == index or dst not in deps or other < index:
                    continue
                add(
                    findings,
                    "error",
                    7,
                    node.path,
                    line,
                    f"{src} imports {dst}, so {dst} must be listed earlier",
                )


def type_label(type_name: str) -> str:
    return type_name[:1].upper() + type_name[1:]


def listed_modules(node: Node) -> set[str]:
    entries = field_list(node, "lean")
    if not entries:
        return set()
    return {path for path, _line in entries}


def direct_import_user(
    node_path: str,
    nodes: dict[str, Node],
    modules: dict[str, ModuleInfo],
    barrel: str,
) -> tuple[str, str] | None:
    """The first module of another wiki-node that imports one of this node's modules."""
    node = nodes.get(node_path)
    if node is None:
        return None
    own = listed_modules(node)
    if not own:
        return None
    for mod_path in sorted(modules):
        if mod_path == barrel:
            continue
        info = modules[mod_path]
        if info.kind != "node" or not info.target or info.target == node_path or info.target not in nodes:
            continue
        if info.imports & own:
            return mod_path, info.target
    return None


def body_links_to(node: Node, target: str, index: FileIndex) -> bool:
    """Whether the node's body contains a wikilink that resolves to ``target``."""
    scan = node.text[node.body_offset :]
    ignore = mask_regions(scan, inline_code=True, display_math=False, inline_math=False, comments=False)
    for _offset, inner in iter_wikilinks(scan, ignore):
        path_part, _display = link_path_part(inner)
        if path_part == "" or path_part.startswith("/") or path_part.startswith("./") or path_part.endswith(".md"):
            continue
        if resolve_relative_md(node.path, path_part, index) == target:
            return True
    return False


def wikilink_user(node_path: str, nodes: dict[str, Node], index: FileIndex) -> str | None:
    """The first other wiki-node whose body links to ``node_path``."""
    for path in sorted(nodes):
        if path == node_path:
            continue
        if body_links_to(nodes[path], node_path, index):
            return path
    return None


def unused_use_message(
    node_path: str,
    nodes: dict[str, Node],
    index: FileIndex,
    modules: dict[str, ModuleInfo],
    barrel: str,
) -> str | None:
    imported = direct_import_user(node_path, nodes, modules, barrel)
    if imported is not None:
        module, owner = imported
        return f"marked Unused but imported by {module} of {owner}"
    linker = wikilink_user(node_path, nodes, index)
    if linker is not None:
        return f"marked Unused but linked from {linker}"
    return None


def record_review_item(
    findings: list[dict],
    rel: str,
    file_line: int,
    label: str,
    link: str,
    status_line: tuple[int, str] | None,
    nodes: dict[str, Node],
    index: FileIndex,
    spec: dict,
    counts: dict[str, int],
    sequence: list[tuple[int, str]],
    unused_line: int | None,
    modules: dict[str, ModuleInfo],
    section: str | None,
) -> str | None:
    def report_unused(node: Node | None) -> None:
        if unused_line is None:
            return
        if label != "Theorem":
            add(
                findings,
                "error",
                9,
                rel,
                unused_line,
                "marked Unused but the type label is not Theorem",
            )
            return
        if node is None:
            return
        message = unused_use_message(node.path, nodes, index, modules, spec["barrel"])
        if message is not None:
            add(findings, "error", 9, rel, unused_line, message)

    if not WIKILINK_ONLY_RE.fullmatch(link):
        add(findings, "error", 9, rel, file_line, "a review item contains exactly one wikilink")
        report_unused(None)
        return None
    inner = link[2:-2]
    path_part, _display = link_path_part(inner)
    resolved = None
    if path_part and not path_part.startswith(("/", "./")) and not path_part.endswith(".md"):
        resolved = resolve_relative_md(rel, path_part, index)
    if resolved is None or resolved not in nodes:
        add(findings, "error", 9, rel, file_line, "wikilink does not resolve to a wiki-node")
        report_unused(None)
        return None
    node = nodes[resolved]
    type_field = field_scalar(node, "type")
    if type_field is None or label != type_label(type_field[0]):
        shown = type_field[0] if type_field else "absent"
        add(findings, "error", 9, rel, file_line, f"type label is '{label}' but the node has type {shown}")
    if status_line is None:
        add(
            findings,
            "error",
            9,
            rel,
            file_line,
            "a review item is followed by one line, Drafted, Ready, or Reviewed",
        )
    else:
        status_at, word = status_line
        actual = node_status(node)
        if actual is None or STATUS_LABEL[actual] != word:
            shown = actual if actual is not None else "absent"
            add(
                findings,
                "error",
                9,
                rel,
                status_at,
                f"status line is {word} but status is {shown} on the node",
            )
    if section is not None:
        category = field_scalar(node, "sub-category")
        shown = category[0] if category is not None else "absent"
        if category is None or category[0] != section:
            add(
                findings,
                "error",
                9,
                rel,
                file_line,
                f"sub-category is '{shown}' but the item stands under '{section}'",
            )
    report_unused(node)
    counts[resolved] = counts.get(resolved, 0) + 1
    sequence.append((file_line, resolved))
    return resolved


def check_review(
    findings: list[dict],
    root: Path,
    review_paths: list[str],
    nodes: dict[str, Node],
    index: FileIndex,
    reach: dict[str, set[str]],
    spec: dict,
    modules: dict[str, ModuleInfo],
) -> None:
    counts: dict[str, int] = {path: 0 for path in nodes}
    head: tuple[int, str | None] | None = None
    for rel in review_paths:
        full = root / rel
        try:
            text = read_text(full)
        except (OSError, UnicodeDecodeError) as exc:
            add(findings, "error", 9, rel, None, f"could not be read ({exc})")
            continue
        ignore = mask_regions(text, inline_code=True, display_math=True, inline_math=False)
        sequence: list[tuple[int, str]] = []
        rows = [
            (offset, line)
            for offset, line in split_lines(text)
            if not line_ignored(ignore, offset, line)
        ]
        index_row = 0
        expect_number = 1
        saw_item = False
        current_h3: str | None = None
        while index_row < len(rows):
            offset, line = rows[index_row]
            file_line = line_number(text, offset)
            heading = ATX_RE.match(line)
            if heading is not None or line.strip() == "":
                if heading is not None:
                    level = len(heading.group(1))
                    if level == 3:
                        current_h3 = (heading.group(3) or "").strip()
                    elif level < 3:
                        current_h3 = None
                expect_number = 1
                index_row += 1
                continue
            item = REVIEW_ITEM_RE.fullmatch(line)
            if item is not None:
                number = int(item.group(1))
                if number != expect_number:
                    add(
                        findings,
                        "error",
                        9,
                        rel,
                        file_line,
                        f"a review list numbers this item {number}, where {expect_number} is next",
                    )
                cursor = index_row + 1
                status_line = None
                if cursor < len(rows):
                    status_offset, status_text = rows[cursor]
                    status_match = REVIEW_STATUS_RE.fullmatch(status_text)
                    if status_match is not None:
                        status_line = (line_number(text, status_offset), status_match.group(1))
                        cursor += 1
                unused_line = None
                if status_line is not None and cursor < len(rows):
                    unused_offset, unused_text = rows[cursor]
                    if REVIEW_UNUSED_RE.fullmatch(unused_text):
                        unused_line = line_number(text, unused_offset)
                        cursor += 1
                resolved_item = record_review_item(
                    findings,
                    rel,
                    file_line,
                    item.group(2),
                    item.group(3),
                    status_line,
                    nodes,
                    index,
                    spec,
                    counts,
                    sequence,
                    unused_line,
                    modules,
                    current_h3,
                )
                if rel == "review/set-theory.md" and not saw_item:
                    head = (file_line, resolved_item)
                saw_item = True
                expect_number = number + 1
                index_row = cursor
                continue
            if REVIEW_STATUS_RE.fullmatch(line):
                add(findings, "error", 9, rel, file_line, "a status line stands under a numbered review item")
                index_row += 1
                continue
            if line.lstrip().startswith("|"):
                add(findings, "error", 9, rel, file_line, "a review entry is a numbered item, not a table row")
                index_row += 1
                continue
            if REVIEW_UNUSED_RE.fullmatch(line):
                add(
                    findings,
                    "error",
                    9,
                    rel,
                    file_line,
                    "a line - Unused stands directly under the status line of a theorem",
                )
                index_row += 1
                continue
            if LIST_ITEM_RE.match(line):
                add(findings, "error", 9, rel, file_line, "a review item has the form N. Type: [[path|text]]")
                index_row += 1
                continue
            index_row += 1
        for earlier, (line, left) in enumerate(sequence):
            for _later, right in sequence[earlier + 1 :]:
                if left == right:
                    continue
                if node_imports(left, right, nodes, reach):
                    add(
                        findings,
                        "error",
                        9,
                        rel,
                        line,
                        f"{left} appears before {right}, but a module of {left} imports a module of {right}",
                    )
    opening_path = spec["opening"]["path"]
    for path, node in sorted(nodes.items()):
        status = node_status(node)
        if status is None:
            continue
        count = counts.get(path, 0)
        if status == "drafted":
            if count:
                add(findings, "error", 9, path, None, "wiki-node with status drafted appears in a review file")
        elif count == 0:
            add(findings, "error", 9, path, None, "wiki-node does not appear in any review file")
        elif count != 1:
            add(findings, "error", 9, path, None, f"wiki-node appears {count} times in review files")
    opening = nodes.get(opening_path)
    if (
        opening is not None
        and node_status(opening) in ("ready", "reviewed")
        and counts.get(opening_path, 0) >= 1
        and (head is None or head[1] != opening_path)
    ):
        add(
            findings,
            "error",
            9,
            "review/set-theory.md",
            head[0] if head is not None else None,
            "the opening node is not the first item of review/set-theory.md",
        )


def node_imports(left: str, right: str, nodes: dict[str, Node], reach: dict[str, set[str]]) -> bool:
    left_entries = field_list(nodes[left], "lean") if left in nodes else None
    right_entries = field_list(nodes[right], "lean") if right in nodes else None
    if not left_entries or not right_entries:
        return False
    right_mods = {path for path, _line in right_entries}
    for path, _line in left_entries:
        if reach.get(path, set()) & right_mods:
            return True
    return False


def inventory_of(nodes: list[Node], spec: dict) -> list[dict]:
    rows = []
    for node in nodes:
        type_field = field_scalar(node, "type")
        lean = field_list(node, "lean")
        row = {
            "path": node.path,
            "type": type_field[0] if type_field else None,
            "lean": [path for path, _line in lean] if lean is not None else [],
        }
        status_field = field_scalar(node, "status")
        row["status"] = status_field[0] if status_field is not None else None
        rows.append(row)
    rows.sort(key=lambda item: item["path"])
    return rows


def load_node(path: str, text: str) -> Node:
    fields, body, body_offset, error, error_line = split_front_matter(text)
    return Node(path, text, body, body_offset, fields, error, error_line)


def notation_spec(spec: dict) -> dict:
    notation = spec.get("notation")
    if not isinstance(notation, dict):
        raise SetupError("spec.json notation must be an object")
    macros_file = notation.get("macrosFile")
    environments = notation.get("environments")
    commands = notation.get("standardCommands")
    if not isinstance(macros_file, str) or macros_file == "":
        raise SetupError("spec.json notation.macrosFile must be a path")
    if not isinstance(environments, list) or any(not isinstance(item, str) for item in environments):
        raise SetupError("spec.json notation.environments must be a list of strings")
    if not isinstance(commands, list) or any(not isinstance(item, str) for item in commands):
        raise SetupError("spec.json notation.standardCommands must be a list of strings")
    return notation


def spell(token: str) -> str:
    return "`\\" + token + "`"


def format_macro_names(names: list[str]) -> str:
    rendered = [spell(name) for name in names]
    if len(rendered) == 1:
        return "the macro " + rendered[0]
    if len(rendered) == 2:
        return "the macro " + rendered[0] + " or " + rendered[1]
    return "the macro " + ", ".join(rendered[:-1]) + ", or " + rendered[-1]


def forbidden_message(token: str, defined_in: dict[str, list[str]]) -> str:
    spelled = spell(token)
    names = defined_in.get(token)
    if names:
        return spelled + " is not allowed in a formula; write " + format_macro_names(names) + " (data.json)"
    return (
        spelled
        + " is neither a macro of data.json nor a standard command of the check; only the human adds notation"
    )


def arity_of(definition: str) -> int:
    numbers = [int(item) for item in HASH_ARG_RE.findall(definition)]
    if not numbers:
        return 0
    return max(numbers)


def iter_controls(text: str, start: int, end: int):
    """Yield ``(offset, kind, token)`` for each TeX control in ``text[start:end]``.

    ``kind`` is ``word``, ``symbol``, or ``trailing``. A word token is the
    letters after the backslash; a symbol token is the single non-letter.
    """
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
    """Return the index after a balanced ``{...}`` that starts at ``open_index``."""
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


def skip_spaces(text: str, index: int, limit: int) -> int:
    while index < limit and text[index] in " \t\r\n":
        index += 1
    return index


def followed_by_groups(text: str, index: int, limit: int, count: int) -> bool:
    cursor = index
    for _ in range(count):
        cursor = skip_spaces(text, cursor, limit)
        if cursor >= limit or text[cursor] != "{":
            return False
        closing = match_group(text, cursor, limit)
        if closing is None:
            return False
        cursor = closing
    return True


def read_environment(text: str, index: int, limit: int) -> tuple[bool, str]:
    cursor = skip_spaces(text, index, limit)
    if cursor >= limit or text[cursor] != "{":
        return False, ""
    closing = match_group(text, cursor, limit)
    if closing is None:
        return False, ""
    return True, text[cursor + 1 : closing - 1].strip()


def formula_spans(text: str) -> list[tuple[int, int]]:
    """Return half-open spans of ``$...$`` and ``$$...$$`` that check 8 masks.

    The spans include the dollar delimiters. Code fences and inline code are
    excluded, because ``mask_regions`` marks those before it marks formulas.
    A todo block or an issue block is marked on both masks, so a formula
    inside one is not a span.
    """
    coded = mask_regions(text, inline_code=True, display_math=False, inline_math=False, comments=False, blocks=True)
    masked = mask_regions(text, inline_code=True, display_math=True, inline_math=True, comments=False, blocks=True)
    spans: list[tuple[int, int]] = []
    index = 0
    limit = len(text)
    while index < limit:
        if masked[index] and not coded[index]:
            start = index
            index += 1
            while index < limit and masked[index] and not coded[index]:
                index += 1
            spans.append((start, index))
        else:
            index += 1
    return spans


def braced_key(text: str, token: str, index: int, limit: int) -> str | None:
    """Return ``token{arg}`` for the brace group after ``index``, ignoring whitespace."""
    cursor = skip_spaces(text, index, limit)
    closing = match_group(text, cursor, limit)
    if closing is None:
        return None
    return token + "{" + re.sub(r"\s+", "", text[cursor + 1 : closing - 1]) + "}"


def index_definition(defined_in: dict[str, list[str]], definition: str, macro: str) -> None:
    """Index each command of ``definition``, and each ``command{arg}`` form, by macro."""
    limit = len(definition)
    for offset, kind, token in iter_controls(definition, 0, limit):
        if kind == "trailing":
            continue
        keys = [token]
        if kind == "word":
            key = braced_key(definition, token, offset + 1 + len(token), limit)
            if key is not None:
                keys.append(key)
        for key in keys:
            names = defined_in.setdefault(key, [])
            if macro not in names:
                names.append(macro)


def name_line(text: str, name: str, cursor: int) -> tuple[int, int]:
    token = json.dumps(name, ensure_ascii=False)
    match = re.compile(r'"name"\s*:\s*' + re.escape(token)).search(text, cursor)
    if match is None:
        return text.count("\n", 0, cursor) + 1, len(text)
    return text.count("\n", 0, match.start()) + 1, match.end()


def macros_from_data(
    findings: list[dict], rel: str, text: str, data: object
) -> tuple[dict[str, int], dict[str, list[str]]]:
    if not isinstance(data, dict):
        add(findings, "error", 10, rel, 1, "data.json must be a JSON object")
        return {}, {}
    entries = data.get("macros")
    if not isinstance(entries, list):
        add(findings, "error", 10, rel, 1, "data.json has no macros list")
        return {}, {}
    arity: dict[str, int] = {}
    defined_in: dict[str, list[str]] = {}
    seen: set[str] = set()
    cursor = 0
    for entry in entries:
        if not isinstance(entry, dict):
            add(findings, "error", 10, rel, text.count("\n", 0, cursor) + 1, "a macro entry is not an object")
            continue
        raw_name = entry.get("name")
        if isinstance(raw_name, str) and raw_name != "":
            line, cursor = name_line(text, raw_name, cursor)
        else:
            line = text.count("\n", 0, cursor) + 1
            raw_name = None
        definition = entry.get("definition")
        usage = entry.get("usage")
        if not isinstance(raw_name, str) or raw_name == "":
            add(findings, "error", 10, rel, line, "a macro entry lacks a non-empty name")
            if not isinstance(definition, str) or definition == "":
                add(findings, "error", 10, rel, line, "a macro entry lacks a non-empty definition")
            if not isinstance(usage, str) or usage == "":
                add(findings, "error", 10, rel, line, "a macro entry lacks a non-empty usage")
            continue
        quoted = "`" + raw_name + "`"
        if raw_name in seen:
            add(findings, "error", 10, rel, line, "macro name " + quoted + " is duplicated")
        else:
            seen.add(raw_name)
        name_ok = MACRO_NAME_RE.fullmatch(raw_name) is not None
        if not name_ok:
            add(findings, "error", 10, rel, line, "macro name " + quoted + " does not match ^[A-Za-z]+$")
        if not isinstance(definition, str) or definition == "":
            add(findings, "error", 10, rel, line, "macro " + quoted + " lacks a non-empty definition")
            definition = None
        if not isinstance(usage, str) or usage == "":
            add(findings, "error", 10, rel, line, "macro " + quoted + " lacks a non-empty usage")
        if not name_ok or definition is None or raw_name in arity:
            continue
        arity[raw_name] = arity_of(definition)
        index_definition(defined_in, definition, raw_name)
    return arity, defined_in


def load_macros(
    findings: list[dict], root: Path, notation: dict
) -> tuple[dict[str, int], dict[str, list[str]]]:
    rel = notation["macrosFile"]
    path = under_root(root, rel)
    if path is None:
        raise SetupError(f"notation macros path is invalid: {rel}")
    if not path.is_file():
        raise SetupError(f"notation file is missing: {rel}")
    try:
        text = read_text(path)
    except (OSError, UnicodeDecodeError) as exc:
        add(findings, "error", 10, rel, None, f"could not be read ({exc})")
        return {}, {}
    try:
        data = json.loads(text)
    except json.JSONDecodeError as exc:
        add(findings, "error", 10, rel, exc.lineno, f"data.json is not valid JSON ({exc.msg})")
        return {}, {}
    return macros_from_data(findings, rel, text, data)


def check_environment(
    findings: list[dict],
    path: str,
    text: str,
    line: int,
    command: str,
    index: int,
    limit: int,
    environments: set[str],
) -> None:
    found, env = read_environment(text, index, limit)
    if found and env in environments:
        return
    if not found:
        message = spell(command) + " is not followed by a brace group naming an environment"
    else:
        message = "`\\" + command + "{" + env + "}` is not an allowed environment"
    add(findings, "error", 10, path, line, message)


def check_control(
    findings: list[dict],
    path: str,
    text: str,
    offset: int,
    kind: str,
    token: str,
    limit: int,
    arity: dict[str, int],
    standard: set[str],
    environments: set[str],
    defined_in: dict[str, list[str]],
) -> None:
    line = line_number(text, offset)
    if kind == "trailing":
        add(findings, "error", 10, path, line, "a trailing backslash is not a command")
        return
    if kind == "symbol":
        if token in ALLOWED_CONTROL_SYMBOLS:
            return
        if token in "{}":
            message = spell(token) + " is not allowed in a formula; write `\\Class{...}`"
        else:
            message = forbidden_message(token, defined_in)
        add(findings, "error", 10, path, line, message)
        return
    if token in LOCAL_DEFINITIONS:
        add(
            findings,
            "error",
            10,
            path,
            line,
            spell(token) + " is not allowed in a formula; notation is defined only in data.json",
        )
        return
    after = offset + 1 + len(token)
    if token in arity and arity[token] >= 1 and not followed_by_groups(text, after, limit, arity[token]):
        add(findings, "error", 10, path, line, arity_message(token, arity[token]))
    if token in ENV_COMMANDS:
        check_environment(findings, path, text, line, token, after, limit, environments)
    if token not in arity and token not in standard:
        add(findings, "error", 10, path, line, forbidden_message(token, defined_in))
        return
    if token in standard and token not in ENV_COMMANDS:
        key = braced_key(text, token, after, limit)
        if key is not None and key in defined_in:
            add(findings, "error", 10, path, line, forbidden_message(key, defined_in))
        elif key is not None and token in ALPHABET_COMMANDS and len(key) - len(token) - 2 > 1:
            message = spell(key) + " sets a name, not a letter; a name is a macro, and only the human adds notation"
            add(findings, "error", 10, path, line, message)


def arity_message(name: str, count: int) -> str:
    noun = "brace group" if count == 1 else "brace groups"
    return spell(name) + f" requires {count} {noun}"


def check_notation_text(
    findings: list[dict],
    path: str,
    text: str,
    origin: int,
    arity: dict[str, int],
    standard: set[str],
    environments: set[str],
    defined_in: dict[str, list[str]],
) -> None:
    segment = text[origin:]
    for start, end in formula_spans(segment):
        abs_start = origin + start
        abs_end = origin + end
        for offset, kind, token in iter_controls(text, abs_start, abs_end):
            check_control(
                findings,
                path,
                text,
                offset,
                kind,
                token,
                abs_end,
                arity,
                standard,
                environments,
                defined_in,
            )


def git_env() -> dict[str, str]:
    env = dict(os.environ)
    env["GIT_OPTIONAL_LOCKS"] = "0"
    env["GIT_TERMINAL_PROMPT"] = "0"
    return env


def inside_work_tree(root: Path) -> bool:
    try:
        result = subprocess.run(
            ["git", "-C", str(root), "rev-parse", "--is-inside-work-tree"],
            capture_output=True,
            text=True,
            timeout=15,
            stdin=subprocess.DEVNULL,
            check=False,
            env=git_env(),
        )
    except (OSError, subprocess.TimeoutExpired):
        return False
    return result.returncode == 0 and result.stdout.strip() == "true"


def porcelain_dirty(root: Path, rel: str) -> bool | None:
    try:
        result = subprocess.run(
            ["git", "-C", str(root), "status", "--porcelain", "--", rel],
            capture_output=True,
            text=True,
            timeout=15,
            stdin=subprocess.DEVNULL,
            check=False,
            env=git_env(),
        )
    except (OSError, subprocess.TimeoutExpired):
        return None
    if result.returncode != 0:
        return None
    return bool(result.stdout.strip())


def path_inside(root: Path, path: Path) -> str | None:
    try:
        return path.resolve().relative_to(root.resolve()).as_posix()
    except ValueError:
        return None


def warn_notation_drift(findings: list[dict], root: Path, notation: dict) -> None:
    if not inside_work_tree(root):
        return
    rels = [notation["macrosFile"]]
    spec_rel = path_inside(root, spec_path())
    if spec_rel is not None:
        rels.append(spec_rel)
    for rel in rels:
        dirty = porcelain_dirty(root, rel)
        if dirty:
            add(findings, "warning", 10, rel, 1, NOTATION_DRIFT)


def check_vault(root: Path, spec: dict | None = None) -> tuple[list[dict], list[dict]]:
    if spec is None:
        spec = load_spec()
    root = root.resolve()
    notation = notation_spec(spec)
    opening = opening_spec(spec)
    declaration_spec(spec)
    opening_path = opening["path"]
    if under_root(root, opening_path) is None:
        raise SetupError(f"opening path is invalid: {opening_path}")
    findings: list[dict] = []
    arity, defined_in = load_macros(findings, root, notation)
    standard = set(notation["standardCommands"])
    environments = set(notation["environments"])
    files = walk_files(root)
    index = build_index(root, files)
    wiki_paths = sorted(path for path in index.files if path.startswith("wiki-nodes/") and path.endswith(".md"))
    for rel in wiki_paths:
        if directly_in_wiki_nodes(rel) and rel != opening_path:
            add(findings, "error", 2, rel, None, "wiki-node must stand in a subject directory")
    if not directly_in_wiki_nodes(opening_path):
        add(findings, "error", 2, opening_path, None, "opening node must stand at the root of wiki-nodes")
    if opening_path not in index.files:
        add(findings, "error", 1, opening_path, None, "opening node is missing")
    elif opening_path not in wiki_paths:
        wiki_paths.append(opening_path)
        wiki_paths.sort()
    review_paths = sorted(
        path for path in index.files if path.startswith("review/") and "/" not in path[len("review/") :] and path.endswith(".md")
    )
    nodes: list[Node] = []
    for rel in wiki_paths:
        full = root / rel
        try:
            text = read_text(full)
        except (OSError, UnicodeDecodeError) as exc:
            add(findings, "error", 1, rel, None, f"could not be read ({exc})")
            continue
        nodes.append(load_node(rel, text))
    nodes_by_path = {node.path: node for node in nodes}

    link_files: list[tuple[str, str, int | None]] = []
    for node in nodes:
        link_files.append((node.path, node.text, node.body_offset))
    for rel in review_paths:
        full = root / rel
        try:
            text = read_text(full)
        except (OSError, UnicodeDecodeError) as exc:
            add(findings, "error", 9, rel, None, f"could not be read ({exc})")
            continue
        link_files.append((rel, text, None))

    barrel = spec["barrel"]
    module_root = barrel[: -len(".lean")] if barrel.endswith(".lean") else barrel
    prefix = module_root + "/"
    modules: dict[str, ModuleInfo] = {}
    direct: dict[str, set[str]] = {}
    barrel_info: ModuleInfo | None = None
    for rel in sorted(index.files):
        if not rel.endswith(".lean"):
            continue
        if rel != barrel and not rel.startswith(prefix):
            continue
        full = root / rel
        try:
            text = read_text(full)
        except (OSError, UnicodeDecodeError) as exc:
            add(findings, "error", 5, rel, None, f"could not be read ({exc})")
            continue
        info = parse_module(rel, text, barrel)
        direct[rel] = set(info.imports)
        if rel == barrel:
            barrel_info = info
        else:
            modules[rel] = info
            check_human_notes(findings, rel, text, info)

    for node in nodes:
        check_front_matter(findings, node, spec)
    check_names(findings, nodes, index)
    sections_by_node: dict[str, set[str]] = {}
    for node in nodes:
        sections_by_node[node.path] = check_sections(findings, node, spec)
        check_definition_license(findings, node, spec, index)
        check_status(findings, node, spec, sections_by_node[node.path])
        check_typography(findings, node)
        check_correspondence(findings, node, spec)
    for path, text, body_offset in link_files:
        if path in nodes_by_path:
            kind = "node"
        else:
            kind = "review"
        check_wikilinks(findings, path, text, index, nodes_by_path, kind, opening_path, body_offset)
    check_modules(findings, root, modules, nodes_by_path, spec, barrel_info)
    reach = transitive(direct)
    check_lean_order(findings, nodes, reach)
    check_review(findings, root, review_paths, nodes_by_path, index, reach, spec, modules)
    for path, text, body_offset in link_files:
        origin = 0 if body_offset is None else body_offset
        check_notation_text(findings, path, text, origin, arity, standard, environments, defined_in)
    warn_notation_drift(findings, root, notation)

    findings.sort(key=lambda item: (item["check"], item["path"], item["line"] or 0, item["severity"], item["message"]))
    return findings, inventory_of(nodes, spec)


def format_finding(item: dict) -> str:
    if item["line"] is None:
        location = item["path"]
    else:
        location = f"{item['path']}:{item['line']}"
    return f"{item['severity']} {item['check']} {location}: {item['message']}"


def format_inventory(rows: list[dict]) -> list[str]:
    lines = []
    for row in rows:
        modules = ", ".join(row["lean"]) if row["lean"] else "-"
        type_name = row["type"] or "-"
        stage = row.get("status") or "-"
        lines.append(f"{row['path']}  {type_name}  {stage}  {modules}")
    return lines


def render_text(findings: list[dict], inventory: list[dict], show_inventory: bool) -> str:
    lines = [format_finding(item) for item in findings]
    if show_inventory and inventory:
        if lines:
            lines.append("")
        lines.extend(format_inventory(inventory))
    errors = sum(1 for item in findings if item["severity"] == "error")
    warnings = sum(1 for item in findings if item["severity"] == "warning")
    if lines:
        lines.append("")
    lines.append(f"{errors} errors, {warnings} warnings")
    return "\n".join(lines) + "\n"


def run(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Check wiki-nodes, review files, and Lean links. Read-only.")
    parser.add_argument("--root", help="Vault root. Defaults to the vault that contains this skill.")
    parser.add_argument("--inventory", action="store_true", help="List every wiki-node with its type, status, and modules.")
    parser.add_argument("--json", action="store_true", help="Print findings and inventory as JSON.")
    args = parser.parse_args(argv)
    root = Path(args.root).expanduser().resolve() if args.root else default_root()
    if not root.is_dir():
        raise SetupError(f"vault root does not exist: {root}")
    spec = load_spec()
    findings, inventory = check_vault(root, spec)
    if args.json:
        json.dump({"findings": findings, "inventory": inventory}, sys.stdout, ensure_ascii=False, indent=2)
        sys.stdout.write("\n")
    else:
        sys.stdout.write(render_text(findings, inventory, args.inventory))
    if any(item["severity"] == "error" for item in findings):
        return 1
    return 0


def main(argv: list[str] | None = None) -> int:
    try:
        return run(argv)
    except SetupError as exc:
        print(f"setup error: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
