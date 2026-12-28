#!/usr/bin/env python3
"""Fixture tests for the vault library check.

Run from the vault root:

    python3 -m unittest discover -s .agents/skills/library-check/scripts -p 'test_*.py'
"""

from __future__ import annotations

import io
import json
import sys
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))

import check

APOS = "\u2019"
PARADOX = f"Russell{APOS}s Paradox"
PARADOX_PATH = "wiki-nodes/set-theory/russells-paradox.md"
EXT_PATH = "wiki-nodes/set-theory/extensionality.md"
EXT_MOD = "lean/MkLib/SetTheory/Axioms/Extensionality.lean"
HELP_MOD = "lean/MkLib/SetTheory/Theorems/RussellHelper.lean"
MAIN_MOD = "lean/MkLib/SetTheory/Theorems/RussellClassNotElement.lean"

RUSSELL_BODY = r"""## _Statement_

Every class $x$ satisfies $x = x$, and $a -- b$ is inert.

$$
a -- b
$$

The token `don't "no" ~` stays in code, and $\emph{x}$ stays in math.

```
## _Bogus_
"straight" -- '' `` \emph{x} ~
```

## _Proof_

The argument cites [[extensionality#Statement|Extensionality]].

## _Remark_

### On the guard

The guard is what blocks the paradox.
"""


def write(root: Path, rel: str, text: str) -> None:
    path = root / rel
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")


def macros_rel() -> str:
    return check.load_spec()["notation"]["macrosFile"]


def macros_json(entries: list[dict]) -> str:
    return json.dumps({"macros": entries}, indent=2) + "\n"


def write_minimal_macros(root: Path) -> None:
    write(
        root,
        macros_rel(),
        macros_json([{"name": "emph", "definition": r"\textit{#1}", "usage": r"\emph{x}"}]),
    )


OPENING = "wiki-nodes/opening.md"


def quote_yaml(value: str) -> str:
    if value and all(ch.isalnum() or ch in "._/-" for ch in value):
        return value
    escaped = value.replace("\\", "\\\\").replace('"', '\\"')
    return '"' + escaped + '"'


def write_base(
    root: Path,
    overview_groups: list[str],
    overview_manual: list[str],
    subjects: list[tuple[str, list[str], list[str]]],
    unread: list[tuple[str, list[str]]] | None = None,
) -> None:
    """Write a review base. ``subjects`` items are ``(name, group_order, manual_order)``."""
    spec = check.load_spec()
    layout = spec["review"]["layout"]
    chunks = ["views:"]

    def add_view(name: str, prop: str, groups: list[str], manual: list[str]) -> None:
        chunks.append(f"  - type: {layout}")
        chunks.append(f"    name: {quote_yaml(name)}")
        chunks.append("    groupBy:")
        chunks.append(f"      property: {quote_yaml(prop)}")
        if groups:
            chunks.append("    groupOrder:")
            for item in groups:
                chunks.append(f"      - {quote_yaml(item)}")
        else:
            chunks.append("    groupOrder: []")
        if manual:
            chunks.append("    manualOrder:")
            for item in manual:
                chunks.append(f"      - {quote_yaml(item)}")
        else:
            chunks.append("    manualOrder: []")

    add_view(spec["review"]["overview"], "category", overview_groups, overview_manual)
    for name, groups, manual in subjects:
        add_view(name, "sub-category", groups, manual)
    for name, manual in unread or []:
        add_view(name, "category", [], manual)
    write(root, spec["review"]["path"], "\n".join(chunks) + "\n")


def _topo(items: list[str], before) -> list[str]:
    """Order ``items`` so that ``before(earlier, later)`` holds. Stable on the input order."""
    rank = {item: index for index, item in enumerate(items)}
    incoming = {item: 0 for item in items}
    followers: dict[str, list[str]] = {item: [] for item in items}
    for earlier in items:
        for later in items:
            if earlier != later and before(earlier, later):
                followers[earlier].append(later)
                incoming[later] += 1
    ready = sorted((item for item in items if incoming[item] == 0), key=lambda item: rank[item])
    ordered: list[str] = []
    placed: set[str] = set()
    while ready:
        item = ready.pop(0)
        ordered.append(item)
        placed.add(item)
        for nxt in followers[item]:
            incoming[nxt] -= 1
            if incoming[nxt] == 0:
                ready.append(nxt)
        ready.sort(key=lambda item: rank[item])
    for item in items:
        if item not in placed:
            ordered.append(item)
    return ordered


def _fixture_nodes(root: Path) -> list[check.Node]:
    wiki = root / "wiki-nodes"
    found: list[check.Node] = []
    if not wiki.is_dir():
        return found
    for path in sorted(wiki.rglob("*.md")):
        rel = path.relative_to(root)
        if any(part.startswith(".") for part in rel.parts):
            continue
        found.append(check.load_node(rel.as_posix(), path.read_text(encoding="utf-8")))
    return found


def _module_reach(root: Path) -> dict[str, set[str]]:
    spec = check.load_spec()
    barrel = spec["barrel"]
    module_root = barrel[: -len(".lean")] if barrel.endswith(".lean") else barrel
    prefix = module_root + "/"
    direct: dict[str, set[str]] = {}
    lean = root / "lean"
    if not lean.is_dir():
        return check.transitive(direct)
    for path in lean.rglob("*.lean"):
        rel = path.relative_to(root)
        if any(part.startswith(".") for part in rel.parts):
            continue
        name = rel.as_posix()
        if name != barrel and not name.startswith(prefix):
            continue
        direct[name] = check.module_imports(path.read_text(encoding="utf-8"), barrel)
    return check.transitive(direct)


def _scalar(node: check.Node, key: str) -> str:
    field = check.field_scalar(node, key)
    if field is None or not isinstance(field[0], str):
        return ""
    return field[0]


def write_consistent_base(root: Path) -> None:
    """Write a review base that lists the wiki-nodes and respects their imports."""
    spec = check.load_spec()
    opening = spec["opening"]["path"]
    loaded = _fixture_nodes(root)
    nodes = {node.path: node for node in loaded}
    reach = _module_reach(root)

    def imports(later: str, earlier: str) -> bool:
        return check.node_imports(later, earlier, nodes, reach)

    members: dict[str, list[check.Node]] = {}
    for node in loaded:
        if node.path == opening or _scalar(node, "category") == "":
            continue
        members.setdefault(_scalar(node, "category"), []).append(node)

    def before_subject(earlier: str, later: str) -> bool:
        for left in members[later]:
            for right in members[earlier]:
                if imports(left.path, right.path):
                    return True
        return False

    subject_order = _topo(sorted(members), before_subject)
    subjects: list[tuple[str, list[str], list[str]]] = []
    overview_manual = [opening]
    for subject in subject_order:
        grouped: dict[str, list[str]] = {}
        unlabeled: list[str] = []
        for node in sorted(members[subject], key=lambda item: item.path):
            label = _scalar(node, "sub-category")
            if label == "":
                unlabeled.append(node.path)
            else:
                grouped.setdefault(label, []).append(node.path)
        opening_extra = grouped.pop("Opening", [])

        def before_group(earlier: str, later: str, groups: dict[str, list[str]] = grouped) -> bool:
            for left in groups[later]:
                for right in groups[earlier]:
                    if imports(left, right):
                        return True
            return False

        def before_path(earlier: str, later: str) -> bool:
            return imports(later, earlier)

        group_names = _topo(sorted(grouped), before_group)
        manual = [opening]
        manual.extend(_topo(sorted(opening_extra), before_path))
        for name in group_names:
            manual.extend(_topo(sorted(grouped[name]), before_path))
        manual.extend(_topo(sorted(unlabeled), before_path))
        subjects.append((subject, ["Opening", *group_names], manual))
        overview_manual.extend(path for path in manual if path != opening)
    write_base(root, ["Opening", *subject_order], overview_manual, subjects)


def write_opening(
    root: Path,
    status: str = "drafted",
    lean: list[str] | None = None,
    type_: str | None = None,
    body: str | None = None,
    alias: str = "Opening",
) -> None:
    spec = check.load_spec()
    path = spec["opening"]["path"]
    if type_ is None:
        type_ = spec["opening"]["type"]
    if lean is None:
        lean = list(spec["vaultModules"])
    if body is None:
        body = "## _Statement_\n\nThe opening states the logic.\n"
    write(root, path, node_text(alias, type_, status, lean, body=body, category="Opening", sub_category="Opening"))
    module_imports = {
        "lean/MkLib/IsElement.lean": ["MkLib.Primitives"],
        "lean/MkLib/MemImpliesIsElement.lean": ["MkLib.IsElement"],
    }
    for rel in spec["vaultModules"]:
        write(root, rel, lean_module(f"mklib:link node={path}", module_imports.get(rel, ())))


def node_text(alias: str, type_: str, status: str, lean: list[str], update: str = "2026-12-07", extra_aliases=(), body: str | None = None, category: str = "Set Theory", sub_category: str = "Section") -> str:
    lines = ["---", "aliases:", f"  - {alias}"]
    for extra in extra_aliases:
        lines.append(f"  - {extra}")
    lines.append(f"type: {type_}")
    if lean:
        lines.append("lean:")
        for item in lean:
            lines.append(f"  - {item}")
    else:
        lines.append("lean: []")
    lines.append(f"status: {status}")
    lines.append(f"category: {category}")
    lines.append(f"sub-category: {sub_category}")
    lines.append(f"update: {update}")
    lines.append("---")
    lines.append("")
    if body is None:
        body = "## _Statement_\n\nA statement.\n"
    lines.append(body.rstrip("\n"))
    lines.append("")
    return "\n".join(lines)


def declaration_entry(title: str, items: list[str]) -> str:
    return "\n".join((f"### {title}", "", *items))


def declaration_body(
    *entries: str,
    lead: str = "",
    prelude: tuple[str, ...] = (),
    tail: tuple[str, ...] = (),
) -> str:
    parts = ["## _Statement_", "", "A statement.", ""]
    parts.extend(prelude)
    if prelude:
        parts.append("")
    parts.append("## _Declaration_")
    blocks = [block.rstrip("\n") for block in ((lead,) if lead else ()) + entries]
    if blocks:
        parts.extend(("", "\n\n".join(blocks)))
    if tail:
        parts.extend(("", *tail))
    return "\n".join(parts).rstrip("\n") + "\n"


DECLARATION_PAIR = [
    "- Form: a class of sets",
    "- Expansion: the class equals the union of its elements",
]


CHOOSING_DEF = """
namespace MkLib

noncomputable def witness : Class :=
  Classical.choose h

theorem law : True :=
  Classical.choose_spec h

end MkLib
""".strip("\n")


CHOOSING_ABBREV = """
namespace MkLib

abbrev witness : Class :=
  Classical.choose h

end MkLib
""".strip("\n")


NO_CHOOSE = """
namespace MkLib

def named : Class :=
  -- Classical.choose
  let shown := "Classical.choose"
  Classical.choose_spec h

/-
def commented : Class :=
  Classical.choose h
-/

/-- Classical.choose -/
theorem picked : True :=
  Classical.choose h

noncomputable instance : Inhabited Class where
  default := Classical.choose h

end MkLib
""".strip("\n")


PLAIN_DEF = """
namespace MkLib

def named : Class :=
  witness

end MkLib
""".strip("\n")


def lean_module(marker: str, imports=()) -> str:
    lines = ["/-", f"  {marker}", "-/", ""]
    for name in imports:
        lines.append(f"import {name}")
    if imports:
        lines.append("")
    return "\n".join(lines)


def write_definition(root: Path, rel: str, alias: str, status: str, module: str, body: str, lean_body: str) -> None:
    write(root, rel, node_text(alias, "definition", status, [module], body=body))
    write(root, module, lean_module(f"mklib:link node={rel}") + "\n" + lean_body.strip("\n") + "\n")


def paired(root: Path, rel: str, alias: str, type_: str, status: str, module: str, imports=(), body: str | None = None, extra_aliases=(), update: str = "2026-12-07", sub_category: str = "Section") -> None:
    lean = [module] if module else []
    write(root, rel, node_text(alias, type_, status, lean, update=update, extra_aliases=extra_aliases, body=body, sub_category=sub_category))
    if module:
        write(root, module, lean_module(f"mklib:link node={rel}", imports))


def run_main(root: Path, *args: str) -> tuple[int, str, str]:
    out = io.StringIO()
    err = io.StringIO()
    with redirect_stdout(out), redirect_stderr(err):
        code = check.main(["--root", str(root), *args])
    return code, out.getvalue(), err.getvalue()


class LibraryCheckTests(unittest.TestCase):
    def assert_only(self, findings: list[dict], number: int) -> None:
        others = [item for item in findings if item["check"] != number]
        self.assertEqual(others, [], msg=json.dumps(findings, ensure_ascii=False, indent=2))
        self.assertTrue(any(item["severity"] == "error" and item["check"] == number for item in findings))

    def vault(self, build, *, base: bool = True) -> tuple[list[dict], list[dict], Path]:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        write_minimal_macros(root)
        write_opening(root)
        build(root)
        if base:
            rel = check.load_spec()["review"]["path"]
            if not (root / rel).is_file():
                write_consistent_base(root)
        findings, inventory = check.check_vault(root)
        return findings, inventory, root

    def node_findings(self, body: str) -> tuple[list[dict], Path]:
        def build(root: Path) -> None:
            write(root, "wiki-nodes/set-theory/noted.md", node_text("Noted", "theorem", "drafted", [], body=body))

        findings, _inventory, root = self.vault(build)
        return findings, root

    def declaration_findings(self, body: str, type_: str = "axiom") -> tuple[list[dict], Path]:
        def build(root: Path) -> None:
            write(root, "wiki-nodes/set-theory/ax.md", node_text("Ax", type_, "drafted", [], body=body))

        findings, _inventory, root = self.vault(build)
        return findings, root

    def assert_declaration(self, findings: list[dict], root: Path, message: str, line: str) -> None:
        self.assertEqual(len(findings), 1, msg=json.dumps(findings, ensure_ascii=False, indent=2))
        item = findings[0]
        self.assertEqual(item["severity"], "error")
        self.assertEqual(item["check"], 4)
        self.assertEqual(item["message"], message)
        lines = (root / item["path"]).read_text(encoding="utf-8").splitlines()
        self.assertEqual(lines[item["line"] - 1], line)

    def assert_correspondence(self, body: str, message: str, comment: str = "%%") -> None:
        findings, root = self.node_findings(body)
        self.assertEqual(
            [item["check"] for item in findings],
            [13],
            msg=json.dumps(findings, ensure_ascii=False, indent=2),
        )
        item = findings[0]
        self.assertEqual(item["severity"], "error")
        self.assertEqual(item["message"], message)
        self.assertEqual(item["path"], "wiki-nodes/set-theory/noted.md")
        lines = (root / item["path"]).read_text(encoding="utf-8").splitlines()
        self.assertEqual(lines[item["line"] - 1].strip(), comment)

    def test_default_root_is_the_vault(self) -> None:
        root = check.default_root()
        script = root / ".agents" / "skills" / "library-check" / "scripts" / "check.py"
        self.assertTrue(script.is_file(), msg=str(script))

    def test_passing_fixture(self) -> None:
        def build(root: Path) -> None:
            spec = check.load_spec()
            write(root, "lean/MkLib/Primitives.lean", lean_module(f"mklib:link node={OPENING}"))
            write(root, "lean/MkLib/IsElement.lean", lean_module(f"mklib:link node={OPENING}", ["MkLib.Primitives"]))
            write(
                root,
                "lean/MkLib/MemImpliesIsElement.lean",
                lean_module(f"mklib:link node={OPENING}", ["MkLib.IsElement"]),
            )
            write(root, EXT_MOD, lean_module(f"mklib:link node={EXT_PATH}", ["MkLib.Primitives"]))
            write(root, HELP_MOD, lean_module(f"mklib:link node={PARADOX_PATH}", ["MkLib.SetTheory.Axioms.Extensionality"]))
            write(
                root,
                MAIN_MOD,
                lean_module(
                    f"mklib:link node={PARADOX_PATH}",
                    ["MkLib.SetTheory.Theorems.RussellHelper", "MkLib.SetTheory.Axioms.Extensionality"],
                ),
            )
            write(
                root,
                "lean/MkLib/SetTheory/Axioms/ExtensionalityApi.lean",
                lean_module(f"mklib:companion of={EXT_MOD}", ["MkLib.SetTheory.Axioms.Extensionality"]),
            )
            write(
                root,
                "lean/MkLib/SetTheory/Verifications/Sample.lean",
                lean_module(
                    f"mklib:example-verification status=verified node={PARADOX_PATH}",
                    ["MkLib.SetTheory.Theorems.RussellClassNotElement"],
                ),
            )
            barrel = [
                "/-",
                "  Barrel.",
                "-/",
                "",
                "import MkLib.Primitives",
                "import MkLib.IsElement",
                "import MkLib.MemImpliesIsElement",
                "import MkLib.SetTheory.Axioms.Extensionality",
                "import MkLib.SetTheory.Theorems.RussellHelper",
                "import MkLib.SetTheory.Theorems.RussellClassNotElement",
                "",
            ]
            write(root, spec["barrel"], "\n".join(barrel))
            ext_body = f"""## _Statement_

Two classes are equal when they have the same members.

## _Remark_

### Reading

See [[russells-paradox|{PARADOX}]].

A skipped `[[Not A Note]]` reference.

```
[[Not A Note]]
```

1. not a review item
"""
            write(
                root,
                EXT_PATH,
                node_text("Extensionality", "axiom", "ready", [EXT_MOD], body=ext_body, sub_category="Paradoxes"),
            )
            write(
                root,
                PARADOX_PATH,
                node_text(
                    PARADOX,
                "theorem",
                    "ready",
                    [HELP_MOD, MAIN_MOD],
                    extra_aliases=(f"Russell{APOS}s paradox",),
                    body=RUSSELL_BODY,
                    sub_category="Paradoxes",
                ),
            )
            write(root, "drafts/skip.md", "[[Not A Note]]\n")
            write(root, ".hidden/Extensionality.md", "ignored\n")
            write(root, "lean/MkLib/.lake/Evil.lean", "namespace Evil\n")
            write(root, "lean/.lake/build/Evil.lean", "namespace Evil\n")

        findings, inventory, root = self.vault(build)
        self.assertEqual(findings, [], msg=json.dumps(findings, ensure_ascii=False, indent=2))
        self.assertEqual([item["path"] for item in inventory], [OPENING, EXT_PATH, PARADOX_PATH])
        by_path = {item["path"]: item for item in inventory}
        self.assertEqual(by_path[EXT_PATH]["type"], "axiom")
        self.assertEqual(by_path[PARADOX_PATH]["type"], "theorem")
        self.assertEqual(by_path[PARADOX_PATH]["lean"], [HELP_MOD, MAIN_MOD])
        self.assertEqual(by_path[OPENING]["type"], "opening")
        code, out, _err = run_main(root)
        self.assertEqual(code, 0)
        self.assertEqual(out, "0 errors, 0 warnings\n")
        code, out, _err = run_main(root, "--inventory")
        self.assertEqual(code, 0)
        self.assertIn(PARADOX_PATH, out)
        self.assertIn("theorem", out)
        self.assertIn(MAIN_MOD, out)
        self.assertEqual(out.strip().splitlines()[-1], "0 errors, 0 warnings")
        code, out, _err = run_main(root, "--json")
        self.assertEqual(code, 0)
        payload = json.loads(out)
        self.assertEqual(payload["findings"], [])
        self.assertEqual(len(payload["inventory"]), 3)

    def test_empty_vault(self) -> None:
        findings, _inventory, root = self.vault(lambda root: None)
        self.assertEqual(findings, [])
        code, out, _err = run_main(root)
        self.assertEqual(code, 0)
        self.assertEqual(out, "0 errors, 0 warnings\n")

    def test_empty_vault_with_only_vault_modules(self) -> None:
        def build(root: Path) -> None:
            spec = check.load_spec()
            write(root, spec["barrel"], "/-\n  Barrel.\n-/\n")

        findings, inventory, _root = self.vault(build)
        self.assertEqual(findings, [], msg=json.dumps(findings, ensure_ascii=False, indent=2))
        self.assertEqual([item["path"] for item in inventory], [OPENING])

    def test_check_1_unsupported_yaml(self) -> None:
        def build(root: Path) -> None:
            write(
                root,
                "wiki-nodes/set-theory/alpha.md",
                "\n".join(
                    [
                        "---",
                        "aliases:",
                        "  sub: no",
                        "type: axiom",
                        "lean: []",
                        "status: drafted",
                        "update: 2026-12-07",
                        "---",
                        "",
                        "## _Statement_",
                        "",
                        "A statement.",
                        "",
                    ]
                ),
            )

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 1)
        self.assertTrue(any("unsupported YAML" in item["message"] for item in findings))

    def test_check_1_bad_date(self) -> None:
        def build(root: Path) -> None:
            write(root, "wiki-nodes/set-theory/date.md", node_text("Date", "axiom", "drafted", [], update="2026-02-31"))

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 1)
        self.assertEqual(findings[0]["line"], 9)

    def test_check_2_shared_alias(self) -> None:
        def build(root: Path) -> None:
            write(root, "wiki-nodes/a/alpha.md", node_text("Alpha", "axiom", "drafted", [], category="A"))
            write(root, "wiki-nodes/b/beta.md", node_text("Beta", "axiom", "drafted", [], extra_aliases=("Alpha",), category="B"))

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 2)
        self.assertTrue(any("also used by" in item["message"] for item in findings))

    def test_check_2_filename_stem(self) -> None:
        def build(root: Path) -> None:
            write(root, "wiki-nodes/a/alpha.md", node_text("Alpha", "axiom", "drafted", [], category="A"))
            write(root, "notes/alpha.md", "A note.\n")

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 2)
        self.assertTrue(any("filename stem" in item["message"] for item in findings))

    def test_check_2_draft_directory_exempt(self) -> None:
        def build(root: Path) -> None:
            write(root, "README.md", "The vault.\n")
            write(root, "draft/README.md", "This directory is for personal use only.\n")
            write(root, "draft/notes/README.md", "Another personal note.\n")

        findings, _inventory, _root = self.vault(build)
        self.assertEqual(findings, [])

    def test_check_2_agents_file_exempt(self) -> None:
        def build(root: Path) -> None:
            write(root, "AGENTS.md", "Vault instructions.\n")
            write(root, "notes/AGENTS.md", "See `[[missing|text]]`, and [[missing|text]].\n")

        findings, _inventory, _root = self.vault(build)
        self.assertEqual(findings, [])

    def test_check_2_repeated_alias_warning(self) -> None:
        def build(root: Path) -> None:
            write(root, "wiki-nodes/a/alpha.md", node_text("Alpha", "axiom", "drafted", [], extra_aliases=("Alpha",), category="A"))

        findings, _inventory, root = self.vault(build)
        self.assertTrue(findings)
        self.assertTrue(all(item["check"] == 2 and item["severity"] == "warning" for item in findings))
        code, _out, _err = run_main(root)
        self.assertEqual(code, 0)

    def test_check_3_theorem_needs_proof(self) -> None:
        def build(root: Path) -> None:
            rel = "wiki-nodes/set-theory/claim.md"
            module = "lean/MkLib/SetTheory/Claim.lean"
            paired(root, rel, "Claim", "theorem", "ready", module, body="## _Statement_\n\nA claim.\n")

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 3)
        self.assertIn("Proof", findings[0]["message"])

    def test_check_3_verification_required(self) -> None:
        def build(root: Path) -> None:
            statement = "## _Statement_\n\nA statement.\n"
            write_definition(
                root,
                "wiki-nodes/set-theory/chosen.md",
                "Chosen",
                "ready",
                "lean/MkLib/SetTheory/Definitions/Chosen.lean",
                statement,
                CHOOSING_DEF,
            )
            write_definition(
                root,
                "wiki-nodes/set-theory/abbreviated.md",
                "Abbreviated",
                "ready",
                "lean/MkLib/SetTheory/Definitions/Abbreviated.lean",
                statement,
                CHOOSING_ABBREV,
            )

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 3)
        self.assertEqual(
            [item["message"] for item in findings],
            [
                "definition with status ready requires a Verification section",
                "definition with status ready requires a Verification section",
            ],
        )

    def test_check_3_drafted_definition_skips_verification(self) -> None:
        def build(root: Path) -> None:
            write_definition(
                root,
                "wiki-nodes/set-theory/chosen.md",
                "Chosen",
                "drafted",
                "lean/MkLib/SetTheory/Definitions/Chosen.lean",
                "## _Statement_\n\nA statement.\n",
                CHOOSING_DEF,
            )

        findings, _inventory, _root = self.vault(build)
        self.assertTrue(any("empty lean" in item["message"] for item in findings))
        self.assertFalse(any("Verification" in item["message"] for item in findings))

    def test_check_4_drafted_definition_without_modules_may_hold_verification(self) -> None:
        def build(root: Path) -> None:
            body = "## _Statement_\n\nA statement.\n\n## _Verification_\n\nA draft verification.\n"
            write(root, "wiki-nodes/set-theory/draft.md", node_text("Draft", "definition", "drafted", [], body=body))

        findings, _inventory, _root = self.vault(build)
        self.assertFalse(any("Verification" in item["message"] for item in findings))

    def test_check_4_forbidden_proof(self) -> None:
        def build(root: Path) -> None:
            body = "## _Statement_\n\nA statement.\n\n## _Proof_\n\nA proof.\n"
            write(root, "wiki-nodes/set-theory/ax.md", node_text("Ax", "axiom", "drafted", [], body=body))

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 4)
        self.assertIn("not allowed", findings[0]["message"])

    def test_check_4_remark(self) -> None:
        def build(root: Path) -> None:
            body = "## _Statement_\n\nA statement.\n\n## _Remark_\n\nSome prose without a heading.\n"
            write(root, "wiki-nodes/set-theory/ax.md", node_text("Ax", "axiom", "drafted", [], body=body))

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 4)
        self.assertTrue(any("remark" in item["message"] for item in findings))

    def test_check_4_disallowed_heading(self) -> None:
        def build(root: Path) -> None:
            body = "# Title\n\n## _Statement_\n\nA statement.\n"
            write(root, "wiki-nodes/set-theory/ax.md", node_text("Ax", "axiom", "drafted", [], body=body))

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 4)
        self.assertIn("disallowed heading", findings[0]["message"])

    def license_vault(self, statement: str):
        def build(root: Path) -> None:
            write(
                root,
                macros_rel(),
                macros_json([{"name": "Class", "definition": r"\{#1\}", "usage": r"\Class{x : x \ne x}"}]),
            )
            write(
                root,
                "wiki-nodes/set-theory/axiom-schema-of-class-comprehension.md",
                node_text("Axiom Schema of Class-Comprehension", "axiom", "drafted", [], extra_aliases=("defined",)),
            )
            body = f"## _Statement_\n\n{statement}\n"
            write(root, "wiki-nodes/set-theory/empty-class.md", node_text("Empty Class", "definition", "drafted", [], body=body))

        return self.vault(build)

    def test_check_11_class_builder_without_license_link(self) -> None:
        findings, _inventory, _root = self.license_vault("The empty class is defined by\n$$\nE := \\Class{x : x \\ne x}.\n$$")
        self.assert_only(findings, 11)

    def test_check_11_class_builder_with_license_link(self) -> None:
        statement = "The empty class is [[axiom-schema-of-class-comprehension|defined]] by\n$$\nE := \\Class{x : x \\ne x}.\n$$"
        findings, _inventory, _root = self.license_vault(statement)
        self.assertEqual(findings, [], msg=json.dumps(findings, ensure_ascii=False, indent=2))

    def test_check_11_definition_without_class_builder(self) -> None:
        findings, _inventory, _root = self.license_vault("A class $X$ is empty if and only if $\\forall x\\, (x \\notin X)$.")
        self.assertEqual(findings, [], msg=json.dumps(findings, ensure_ascii=False, indent=2))

    def test_check_11_class_builder_only_in_annotation_block(self) -> None:
        statement = "\n".join(
            [
                "The empty class is named in a note.",
                "",
                "> [!todo] Title",
                "> $$",
                "> E := \\Class{x : x \\ne x}.",
                "> $$",
            ]
        )
        findings, _inventory, _root = self.license_vault(statement)
        self.assertEqual(findings, [], msg=json.dumps(findings, ensure_ascii=False, indent=2))

    def test_check_11_license_link_only_in_annotation_block(self) -> None:
        statement = "\n".join(
            [
                "The empty class is defined by",
                "$$",
                "E := \\Class{x : x \\ne x}.",
                "$$",
                "",
                "> [!todo] Title",
                "> See [[axiom-schema-of-class-comprehension|defined]].",
            ]
        )
        findings, _inventory, _root = self.license_vault(statement)
        self.assertEqual(len(findings), 1, msg=json.dumps(findings, ensure_ascii=False, indent=2))
        self.assertEqual(findings[0]["severity"], "error")
        self.assertEqual(findings[0]["check"], 11)
        self.assertEqual(
            findings[0]["message"],
            "the statement uses \\Class{...} and does not link wiki-nodes/set-theory/axiom-schema-of-class-comprehension.md",
        )

    def test_check_4_order(self) -> None:
        def build(root: Path) -> None:
            body = "## _Convention_\n\nSome convention.\n\n## _Statement_\n\nA statement.\n"
            write(root, "wiki-nodes/set-theory/ax.md", node_text("Ax", "axiom", "drafted", [], body=body))

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 4)
        self.assertIn("out of order", findings[0]["message"])

    def test_check_4_verification_order(self) -> None:
        ordered = "\n".join(
            [
                "## _Statement_",
                "",
                "A statement.",
                "",
                "## _Convention_",
                "",
                "A convention.",
                "",
                "## _Declaration_",
                "",
                "### The union",
                "",
                "- Form: a class of sets",
                "- Expansion: the class equals the union of its elements",
                "",
                "## _Verification_",
                "",
                "The class is chosen.",
                "",
                "## _Proof_",
                "",
                "A proof.",
                "",
                "## _Remark_",
                "",
                "### On the name",
                "",
                "A remark.",
            ]
        )
        reversed_body = "\n".join(
            [
                "## _Statement_",
                "",
                "A statement.",
                "",
                "## _Proof_",
                "",
                "A proof.",
                "",
                "## _Verification_",
                "",
                "The class is chosen.",
            ]
        )

        def build(root: Path) -> None:
            write_definition(
                root,
                "wiki-nodes/set-theory/ordered.md",
                "Ordered",
                "ready",
                "lean/MkLib/SetTheory/Definitions/Ordered.lean",
                ordered,
                CHOOSING_DEF,
            )
            write_definition(
                root,
                "wiki-nodes/set-theory/reversed.md",
                "Reversed",
                "ready",
                "lean/MkLib/SetTheory/Definitions/Reversed.lean",
                reversed_body,
                CHOOSING_DEF,
            )

        findings, _inventory, _root = self.vault(build)
        self.assertEqual(
            [(item["path"], item["message"]) for item in findings],
            [("wiki-nodes/set-theory/reversed.md", "section Verification is out of order")],
        )

    def test_check_4_verification_forbidden(self) -> None:
        def build(root: Path) -> None:
            body = "## _Statement_\n\nA statement.\n\n## _Verification_\n\nA verification.\n"
            write(root, "wiki-nodes/set-theory/claim.md", node_text("Claim", "theorem", "drafted", [], body=body))
            write(root, "wiki-nodes/set-theory/ax.md", node_text("Ax", "axiom", "drafted", [], body=body))
            write_opening(
                root,
                body="## _Statement_\n\nThe opening states the logic.\n\n## _Verification_\n\nA verification.\n",
            )

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 4)
        self.assertEqual(
            sorted(item["message"] for item in findings),
            [
                "section Verification is not allowed on axiom",
                "section Verification is not allowed on opening",
                "section Verification is not allowed on theorem",
            ],
        )

    def test_check_4_verification_without_choose(self) -> None:
        def build(root: Path) -> None:
            present = "## _Statement_\n\nA statement.\n\n## _Verification_\n\nThe class is chosen.\n"
            write_definition(
                root,
                "wiki-nodes/set-theory/present.md",
                "Present",
                "ready",
                "lean/MkLib/SetTheory/Definitions/Present.lean",
                present,
                NO_CHOOSE,
            )
            write_definition(
                root,
                "wiki-nodes/set-theory/plain.md",
                "Plain",
                "ready",
                "lean/MkLib/SetTheory/Definitions/Plain.lean",
                "## _Statement_\n\nA statement.\n",
                PLAIN_DEF,
            )

        findings, _inventory, _root = self.vault(build)
        self.assertEqual(len(findings), 1, msg=json.dumps(findings, ensure_ascii=False, indent=2))
        self.assertEqual(findings[0]["severity"], "error")
        self.assertEqual(findings[0]["check"], 4)
        self.assertEqual(findings[0]["path"], "wiki-nodes/set-theory/present.md")
        self.assertEqual(findings[0]["message"], "section Verification is not allowed: no module chooses a class")

    def test_check_4_declaration_two_entries(self) -> None:
        body = declaration_body(
            declaration_entry(
                "The union",
                [
                    "- Form: a class of sets",
                    "",
                    "- Form: a class of classes",
                    "- Expansion: the class equals the union of its elements",
                ],
            ),
            declaration_entry(
                "The empty class",
                [
                    "- Form: a class with no element",
                    "- Expansion: the class has no element",
                    "- Applies when: the class is named",
                    "- Does not include: a set that is empty",
                    "- Not used: a phrase for the null class",
                    "- Not used: a second unused phrase",
                ],
            ),
        )
        findings, _root = self.declaration_findings(body)
        self.assertEqual(findings, [], msg=json.dumps(findings, ensure_ascii=False, indent=2))

    def test_check_4_declaration_before_convention(self) -> None:
        body = declaration_body(
            declaration_entry("The union", DECLARATION_PAIR),
            tail=("## _Convention_", "", "A name for the class."),
        )
        findings, root = self.declaration_findings(body)
        self.assert_declaration(findings, root, "section Convention is out of order", "## _Convention_")

    def test_check_4_declaration_after_proof(self) -> None:
        body = declaration_body(
            declaration_entry("The union", DECLARATION_PAIR),
            prelude=("## _Proof_", "", "A proof."),
        )
        findings, root = self.declaration_findings(body, type_="definition")
        self.assert_declaration(findings, root, "section Declaration is out of order", "## _Declaration_")

    def test_check_4_declaration_on_theorem(self) -> None:
        findings, _root = self.declaration_findings(
            declaration_body(declaration_entry("The union", DECLARATION_PAIR)),
            type_="theorem",
        )
        self.assertEqual(len(findings), 1, msg=json.dumps(findings, ensure_ascii=False, indent=2))
        self.assertEqual(findings[0]["severity"], "error")
        self.assertEqual(findings[0]["check"], 4)
        self.assertEqual(findings[0]["message"], "section Declaration is not allowed on theorem")

    def test_check_4_declaration_content_before_entry(self) -> None:
        body = declaration_body(declaration_entry("The union", DECLARATION_PAIR), lead="Some prose.")
        findings, root = self.declaration_findings(body)
        self.assert_declaration(findings, root, "content before the first declaration entry", "Some prose.")

    def test_check_4_declaration_no_entry(self) -> None:
        findings, root = self.declaration_findings(declaration_body())
        self.assert_declaration(findings, root, "declaration section has no entry", "## _Declaration_")

    def test_check_4_declaration_heading_inside_entry(self) -> None:
        items = [
            "- Form: a class of sets",
            "#### Nested",
            "- Expansion: the class equals the union of its elements",
        ]
        findings, root = self.declaration_findings(declaration_body(declaration_entry("The union", items)))
        self.assert_declaration(findings, root, "heading inside a declaration entry", "#### Nested")

    def test_check_4_declaration_line_outside_item(self) -> None:
        items = [
            "- Form: a class of sets",
            "A loose line.",
            "- Expansion: the class equals the union of its elements",
        ]
        findings, root = self.declaration_findings(declaration_body(declaration_entry("The union", items)))
        self.assert_declaration(
            findings,
            root,
            "line outside a labeled item in declaration entry 'The union'",
            "A loose line.",
        )

    def test_check_4_declaration_annotation_blocks(self) -> None:
        items = [
            "- Form: a class of sets",
            "> [!todo] Title",
            "> The task, in the words the human leaves.",
            "> [!issue] Title",
            "> The matter, in the words the human leaves.",
            "- Expansion: the class equals the union of its elements",
        ]
        findings, _root = self.declaration_findings(declaration_body(declaration_entry("The union", items)))
        self.assertEqual(findings, [], msg=json.dumps(findings, ensure_ascii=False, indent=2))

    def test_check_4_declaration_annotation_lead(self) -> None:
        lead = "> [!todo] Title\n> The task, in the words the human leaves."
        findings, _root = self.declaration_findings(
            declaration_body(declaration_entry("The union", DECLARATION_PAIR), lead=lead)
        )
        self.assertEqual(findings, [], msg=json.dumps(findings, ensure_ascii=False, indent=2))

    def test_check_4_remark_annotation_before_heading(self) -> None:
        body = "\n".join(
            [
                "## _Statement_",
                "",
                "A statement.",
                "",
                "## _Remark_",
                "",
                "> [!issue] Title",
                "> The matter, in the words the human leaves.",
                "",
                "### On the guard",
                "",
                "The guard is what blocks the paradox.",
            ]
        )
        findings, _root = self.node_findings(body)
        self.assertEqual(findings, [], msg=json.dumps(findings, ensure_ascii=False, indent=2))

    def test_check_4_remark_only_annotation_block(self) -> None:
        body = "\n".join(
            [
                "## _Statement_",
                "",
                "A statement.",
                "",
                "## _Remark_",
                "",
                "> [!todo] Title",
                "> The task, in the words the human leaves.",
            ]
        )
        findings, root = self.node_findings(body)
        self.assertEqual(len(findings), 1, msg=json.dumps(findings, ensure_ascii=False, indent=2))
        item = findings[0]
        self.assertEqual(item["severity"], "error")
        self.assertEqual(item["check"], 4)
        self.assertEqual(item["message"], "remark section has no remark heading")
        lines = (root / item["path"]).read_text(encoding="utf-8").splitlines()
        self.assertEqual(lines[item["line"] - 1], "## _Remark_")

    def test_check_4_declaration_figure_callout(self) -> None:
        items = [
            "- Form: a class of sets",
            "> [!figure] Caption",
            "- Expansion: the class equals the union of its elements",
        ]
        findings, root = self.declaration_findings(declaration_body(declaration_entry("The union", items)))
        self.assert_declaration(
            findings,
            root,
            "line outside a labeled item in declaration entry 'The union'",
            "> [!figure] Caption",
        )

    def test_check_4_declaration_unknown_label(self) -> None:
        items = [*DECLARATION_PAIR, "- Other: a further claim"]
        findings, root = self.declaration_findings(declaration_body(declaration_entry("The union", items)))
        self.assert_declaration(findings, root, "unknown declaration label 'Other'", "- Other: a further claim")

    def test_check_4_declaration_label_order(self) -> None:
        items = [
            "- Expansion: the class equals the union of its elements",
            "- Form: a class of sets",
        ]
        findings, root = self.declaration_findings(declaration_body(declaration_entry("The union", items)))
        self.assert_declaration(
            findings,
            root,
            "declaration label 'Form' is out of order in 'The union'",
            "- Form: a class of sets",
        )

    def test_check_4_declaration_missing_form(self) -> None:
        items = ["- Expansion: the class equals the union of its elements"]
        findings, root = self.declaration_findings(declaration_body(declaration_entry("The union", items)))
        self.assert_declaration(
            findings,
            root,
            "declaration entry 'The union' needs at least 1 'Form' item(s)",
            "### The union",
        )

    def test_check_4_declaration_two_expansions(self) -> None:
        items = [
            "- Form: a class of sets",
            "- Expansion: the class equals the union of its elements",
            "- Expansion: the class equals the union of its members",
        ]
        findings, root = self.declaration_findings(declaration_body(declaration_entry("The union", items)))
        self.assert_declaration(
            findings,
            root,
            "declaration entry 'The union' allows at most 1 'Expansion' item(s)",
            "### The union",
        )

    def test_check_4_declaration_empty_item(self) -> None:
        items = ["- Form:", "- Expansion: the class equals the union of its elements"]
        findings, root = self.declaration_findings(declaration_body(declaration_entry("The union", items)))
        self.assert_declaration(findings, root, "empty declaration item 'Form'", "- Form:")

    def test_check_4_declaration_display_math_continuation(self) -> None:
        entry = "\n".join(
            [
                "### The union",
                "",
                "- Form: a class of sets",
                "- Expansion:",
                "$$",
                "X = X",
                "$$",
            ]
        )
        findings, _root = self.declaration_findings(declaration_body(entry))
        self.assertEqual(findings, [], msg=json.dumps(findings, ensure_ascii=False, indent=2))

    def test_check_4_declaration_indented_continuation(self) -> None:
        entry = "\n".join(
            [
                "### The union",
                "",
                "- Form:",
                "  a class of sets",
                "- Expansion: the union of those sets",
            ]
        )
        findings, _root = self.declaration_findings(declaration_body(entry))
        self.assertEqual(findings, [], msg=json.dumps(findings, ensure_ascii=False, indent=2))

    def test_declaration_spec_malformed(self) -> None:
        spec = json.loads(json.dumps(check.load_spec()))
        spec["declaration"]["labels"][0]["min"] = -1
        with self.assertRaises(check.SetupError):
            check.declaration_spec(spec)

    def test_check_5_links(self) -> None:
        def build(root: Path) -> None:
            spec = check.load_spec()
            write(root, spec["vaultModules"][0], lean_module("mklib:link vault"))
            write(root, spec["vaultModules"][1], "namespace MkLib\n")
            write(root, "lean/MkLib/Unmarked.lean", "namespace Orphan\n")
            write(root, "lean/MkLib/NotVault.lean", lean_module("mklib:link vault"))
            write(root, "lean/MkLib/Dangling.lean", lean_module("mklib:link node=wiki-nodes/missing/No.md"))
            gap = "wiki-nodes/set-theory/gap.md"
            write(root, gap, node_text("Gap", "axiom", "ready", ["lean/MkLib/Missing.lean"]))
            write(root, "lean/MkLib/Extra.lean", lean_module(f"mklib:link node={gap}"))

        findings, _inventory, root = self.vault(build)
        self.assert_only(findings, 5)
        text = "\n".join(item["message"] for item in findings)
        self.assertIn("unmarked module", text)
        self.assertIn("listed module does not exist", text)
        self.assertIn("names a missing wiki-node", text)
        self.assertIn("does not list this module", text)
        self.assertIn("obsolete marker", text)
        self.assertIn("must name the opening node", text)
        code, out, _err = run_main(root)
        self.assertEqual(code, 1)
        self.assertIn("error 5 ", out)
        self.assertRegex(out.strip().splitlines()[-1], r"^\d+ errors, \d+ warnings$")

    def test_check_6_wikilinks(self) -> None:
        def build(root: Path) -> None:
            body = "## _Statement_\n\nSee [[Missing Note]].\n"
            write(root, "wiki-nodes/set-theory/alpha.md", node_text("Alpha", "axiom", "drafted", [], body=body))

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 6)
        paths = {item["path"] for item in findings}
        self.assertIn("wiki-nodes/set-theory/alpha.md", paths)

    def test_check_7_order(self) -> None:
        def build(root: Path) -> None:
            rel = "wiki-nodes/set-theory/order.md"
            first = "lean/MkLib/Order/First.lean"
            mid = "lean/MkLib/Order/Mid.lean"
            second = "lean/MkLib/Order/Second.lean"
            write(root, rel, node_text("Order", "axiom", "ready", [second, first]))
            write(root, first, lean_module(f"mklib:link node={rel}"))
            write(root, mid, lean_module(f"mklib:companion of={first}", ["MkLib.Order.First"]))
            write(root, second, lean_module(f"mklib:link node={rel}", ["MkLib.Order.Mid"]))

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 7)
        self.assertIn("imports", findings[0]["message"])
        self.assertIn("First.lean", findings[0]["message"])

    def test_check_8_typography(self) -> None:
        def build(root: Path) -> None:
            body = '## _Statement_\n\nA straight "quote", a TeX \'\' quote, a `` quote, an en dash --, a \\emph{word}, and a tilde~.\n'
            write(root, "wiki-nodes/set-theory/ax.md", node_text("Ax", "axiom", "drafted", [], body=body))

        findings, _inventory, _root = self.vault(build)
        self.assertTrue(findings)
        self.assertTrue(all(item["check"] == 8 and item["severity"] == "warning" for item in findings))
        text = "\n".join(item["message"] for item in findings)
        for phrase in ("straight double quote", "TeX closing quote", "TeX opening quote", "TeX dash", "TeX command \\emph{", "tilde"):
            self.assertIn(phrase, text)

    def test_check_8_claim_sentences(self) -> None:
        def build(root: Path) -> None:
            good = (
                "## _Statement_\n\nA statement.\n\n## _Proof_\n\n"
                "**Claim: The union $f \\cup g$ is a function.** Let $x$ be a set.\n\n"
                "**Claim: Its domain is $X$.**\n"
            )
            write(root, "wiki-nodes/set-theory/good.md", node_text("Good", "theorem", "drafted", [], body=good))
            bad = (
                "## _Statement_\n\nA **strong** statement.\n\n## _Proof_\n\n"
                "Then **Claim: inline.** here.\n\n"
                "**Claim:** The label alone.\n\n"
                "**Claim: No closing period**\n"
            )
            write(root, "wiki-nodes/set-theory/bad.md", node_text("Bad", "theorem", "drafted", [], body=bad))

        findings, _inventory, _root = self.vault(build)
        bold = [item for item in findings if "bold" in item["message"]]
        self.assertEqual({item["path"] for item in bold}, {"wiki-nodes/set-theory/bad.md"})
        self.assertEqual({item["check"] for item in bold}, {8})
        self.assertTrue(all(item["severity"] == "warning" for item in bold))
        self.assertGreaterEqual(len(bold), 4)

    def test_check_8_claim_in_verification(self) -> None:
        def build(root: Path) -> None:
            good = (
                "## _Statement_\n\nA statement.\n\n## _Verification_\n\n"
                "**Claim: The union $f \\cup g$ is a function.** Let $x$ be a set.\n\n"
                "**Claim: Its domain is $X$.**\n"
            )
            bad = (
                "## _Statement_\n\nA statement.\n\n## _Verification_\n\n"
                "A **strong** sentence.\n\n"
                "Then **Claim: inline.** here.\n\n"
                "**Claim:** The label alone.\n\n"
                "**Claim: No closing period**\n"
            )
            write_definition(
                root,
                "wiki-nodes/set-theory/good.md",
                "Good",
                "ready",
                "lean/MkLib/SetTheory/Definitions/Good.lean",
                good,
                CHOOSING_DEF,
            )
            write_definition(
                root,
                "wiki-nodes/set-theory/bad.md",
                "Bad",
                "ready",
                "lean/MkLib/SetTheory/Definitions/Bad.lean",
                bad,
                CHOOSING_DEF,
            )

        findings, _inventory, _root = self.vault(build)
        bold = [item for item in findings if "bold" in item["message"]]
        self.assertEqual({item["path"] for item in bold}, {"wiki-nodes/set-theory/bad.md"})
        self.assertEqual({item["check"] for item in bold}, {8})
        self.assertTrue(all(item["severity"] == "warning" for item in bold))
        self.assertGreaterEqual(len(bold), 4)

    def test_check_12_human_notes(self) -> None:
        def build(root: Path) -> None:
            text = lean_module(f"mklib:link node={PARADOX_PATH}")
            text += "\n-- mklib:note human 2026-12-10: the note does not state that the class is a relation\n"
            text += "-- mklib:note unfolds: an agent's own reason\n"
            write(root, "lean/MkLib/SetTheory/Theorems/Noted.lean", text)
            write(root, "lean/MkLib/SetTheory/Theorems/NotedApi.lean", lean_module("mklib:companion of=lean/MkLib/SetTheory/Theorems/Noted.lean") + "\n-- mklib:note human 2026-12-10: misplaced\n")

        findings, _inventory, _root = self.vault(build)
        notes = [item for item in findings if item["check"] == 12]
        self.assertEqual(len(notes), 2)
        self.assertTrue(any("form" in item["message"] for item in notes))
        self.assertTrue(any("paired" in item["message"] for item in notes))

    def test_check_8_formula_delimiters(self) -> None:
        def build(root: Path) -> None:
            body = "\n".join(
                [
                    "## _Statement_",
                    "",
                    "Inline \\(x\\) and display \\[y\\].",
                    "",
                    "$$ x = y $$",
                    "",
                    "$$",
                    "x = y",
                    "$$",
                    "",
                ]
            )
            write(root, "wiki-nodes/set-theory/ax.md", node_text("Ax", "axiom", "drafted", [], body=body))

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 8)
        text = "\n".join(item["message"] for item in findings)
        self.assertIn("delimiter \\(", text)
        self.assertIn("delimiter \\[", text)
        self.assertIn("$$ on its own line", text)
        self.assertEqual(len(findings), 3)

    def test_check_8_formula_delimiter_in_annotation_block(self) -> None:
        def inside(root: Path) -> None:
            body = "\n".join(
                [
                    "## _Statement_",
                    "",
                    "A statement.",
                    "",
                    "> [!issue] Title",
                    "> $$ x $$",
                ]
            )
            write(root, "wiki-nodes/set-theory/ax.md", node_text("Ax", "axiom", "drafted", [], body=body))

        findings, _inventory, _root = self.vault(inside)
        self.assertEqual(findings, [], msg=json.dumps(findings, ensure_ascii=False, indent=2))

        def outside(root: Path) -> None:
            body = "\n".join(
                [
                    "## _Statement_",
                    "",
                    "$$ x $$",
                    "",
                ]
            )
            write(root, "wiki-nodes/set-theory/ax.md", node_text("Ax", "axiom", "drafted", [], body=body))

        findings, _inventory, _root = self.vault(outside)
        self.assert_only(findings, 8)
        self.assertEqual(len(findings), 1)
        self.assertEqual(findings[0]["severity"], "error")
        self.assertEqual(
            findings[0]["message"],
            "a displayed formula has $$ on its own line, the TeX, and $$ on its own line",
        )

    def test_check_8_display_attachment(self) -> None:
        def build(root: Path) -> None:
            body = "\n".join(
                [
                    "## _Statement_",
                    "",
                    "For every class $x$,",
                    "$$",
                    "x \\in Y.",
                    "$$",
                    "",
                    "In symbols,",
                    "",
                    "$$",
                    "x = y,",
                    "$$",
                    "",
                    "where $x$ is a class.",
                    "",
                    "A sentence ends.",
                    "",
                    "$$",
                    "x = y.",
                    "$$",
                    "",
                    "Next.",
                ]
            )
            write(root, "wiki-nodes/set-theory/ax.md", node_text("Ax", "axiom", "drafted", [], body=body))

        findings, _inventory, _root = self.vault(build)
        self.assertEqual(len(findings), 2)
        self.assertTrue(all(item["check"] == 8 and item["severity"] == "warning" for item in findings))
        text = "\n".join(item["message"] for item in findings)
        self.assertIn("no blank line before $$", text)
        self.assertIn("no blank line after $$", text)

    def test_check_8_comment_punctuation(self) -> None:
        clean = "\n".join(
            [
                "## _Statement_",
                "",
                "A statement.",
                "%%",
                "This comment belongs to the nearest paragraph above, and what follows states that paragraph in full.",
                "",
                "“The law” is `mem_sdiff_iff'`, and $x'$ is a formula.",
                "%%",
            ]
        )
        findings, _root = self.node_findings(clean)
        self.assertEqual(findings, [], msg=json.dumps(findings, ensure_ascii=False, indent=2))
        bad = "\n".join(
            [
                "## _Statement_",
                "",
                "A statement.",
                "%%",
                "This comment belongs to the nearest paragraph above, and what follows states that paragraph in full.",
                "",
                "A \"quote\", TeX '' and `` quotes, a dash --, a tilde~, and Kelley’s form.",
                "%%",
            ]
        )
        findings, _root = self.node_findings(bad)
        self.assertTrue(findings)
        self.assertTrue(all(item["check"] == 8 and item["severity"] == "warning" for item in findings))
        text = "\n".join(item["message"] for item in findings)
        for phrase in ("straight double quote", "TeX closing quote", "TeX opening quote", "TeX dash", "tilde"):
            self.assertIn(phrase, text)
        self.assertNotIn("ASCII apostrophe", text)

    def test_check_8_apostrophe_warning(self) -> None:
        def build(root: Path) -> None:
            body = "## _Statement_\n\nKelley's form is older.\n"
            write(root, "wiki-nodes/set-theory/ax.md", node_text("Ax", "axiom", "drafted", [], body=body))

        findings, _inventory, root = self.vault(build)
        self.assertTrue(all(item["severity"] == "warning" and item["check"] == 8 for item in findings))
        self.assertTrue(any("ASCII apostrophe" in item["message"] for item in findings))
        code, out, _err = run_main(root)
        self.assertEqual(code, 0)
        self.assertEqual(out.strip().splitlines()[-1], "0 errors, 1 warnings")

    def test_check_8_straight_double_quote_warning(self) -> None:
        def build(root: Path) -> None:
            body = '## _Statement_\n\nA straight "quote in the node.\n'
            write(root, "wiki-nodes/set-theory/ax.md", node_text("Ax", "axiom", "drafted", [], body=body))

        findings, _inventory, root = self.vault(build)
        quotes = [item for item in findings if item["message"] == "straight double quote"]
        self.assertEqual(len(quotes), 1)
        self.assertEqual(quotes[0]["severity"], "warning")
        self.assertEqual(quotes[0]["check"], 8)
        self.assertTrue(all(item["severity"] == "warning" for item in findings))
        code, out, _err = run_main(root)
        self.assertEqual(code, 0)
        self.assertEqual(out.strip().splitlines()[-1], "0 errors, 1 warnings")

    def test_check_8_straight_double_quote_in_annotation_block(self) -> None:
        def inside(root: Path) -> None:
            body = "\n".join(
                [
                    "## _Statement_",
                    "",
                    "A statement.",
                    "",
                    "> [!todo] Title",
                    '> A straight "quote" stays in the block.',
                ]
            )
            write(root, "wiki-nodes/set-theory/ax.md", node_text("Ax", "axiom", "drafted", [], body=body))

        findings, _inventory, root = self.vault(inside)
        self.assertEqual(findings, [], msg=json.dumps(findings, ensure_ascii=False, indent=2))
        code, out, _err = run_main(root)
        self.assertEqual(code, 0)
        self.assertEqual(out.strip().splitlines()[-1], "0 errors, 0 warnings")

        def outside(root: Path) -> None:
            body = '## _Statement_\n\nA straight "quote in the node.\n'
            write(root, "wiki-nodes/set-theory/ax.md", node_text("Ax", "axiom", "drafted", [], body=body))

        findings, _inventory, root = self.vault(outside)
        quotes = [item for item in findings if item["message"] == "straight double quote"]
        self.assertEqual(len(quotes), 1)
        self.assertEqual(quotes[0]["severity"], "warning")
        self.assertEqual(quotes[0]["check"], 8)
        self.assertTrue(all(item["severity"] == "warning" for item in findings))
        code, out, _err = run_main(root)
        self.assertEqual(code, 0)
        self.assertEqual(out.strip().splitlines()[-1], "0 errors, 1 warnings")

    def test_check_9_happy(self) -> None:
        def build(root: Path) -> None:
            early = "wiki-nodes/set-theory/early.md"
            late = "wiki-nodes/set-theory/late.md"
            paired(root, early, "Early", "axiom", "ready", "lean/MkLib/SetTheory/Early.lean", sub_category="Classes")
            paired(
                root,
                late,
                "Late",
                "axiom",
                "ready",
                "lean/MkLib/SetTheory/Late.lean",
                imports=["MkLib.SetTheory.Early"],
                sub_category="Classes",
            )
            write_base(
                root,
                ["Opening", "Set Theory"],
                [OPENING, early, late],
                [("Set Theory", ["Opening", "Classes"], [OPENING, early, late])],
                unread=[("Notes", ["not-a-node"])],
            )

        findings, _inventory, _root = self.vault(build)
        self.assertEqual(findings, [], msg=json.dumps(findings, ensure_ascii=False, indent=2))

    def test_check_9_missing_node(self) -> None:
        rel = "wiki-nodes/set-theory/lone.md"

        def build(root: Path) -> None:
            paired(root, rel, "Lone", "axiom", "ready", "lean/MkLib/Lone.lean", sub_category="Classes")
            write_base(
                root,
                ["Opening", "Set Theory"],
                [OPENING],
                [("Set Theory", ["Opening", "Classes"], [OPENING])],
            )

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 9)
        self.assertEqual(
            [(item["path"], item["line"], item["message"]) for item in findings],
            [(rel, None, f"{rel} is missing from the view 'Set Theory'")],
        )

    def test_check_9_non_node(self) -> None:
        def build(root: Path) -> None:
            rel = "wiki-nodes/set-theory/lone.md"
            write(root, rel, node_text("Lone", "axiom", "drafted", [], sub_category="Classes"))
            write_base(
                root,
                ["Opening", "Set Theory"],
                [OPENING, rel],
                [("Set Theory", ["Opening", "Classes"], [OPENING, rel, "notes/Essay.md"])],
            )

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 9)
        self.assertEqual(
            findings[0]["message"],
            "view 'Set Theory' manualOrder entry 'notes/Essay.md' is not a wiki-node",
        )

    def test_check_9_duplicate(self) -> None:
        rel = "wiki-nodes/set-theory/lone.md"

        def build(root: Path) -> None:
            write(root, rel, node_text("Lone", "axiom", "drafted", [], sub_category="Classes"))
            write_base(
                root,
                ["Opening", "Set Theory"],
                [OPENING, rel],
                [("Set Theory", ["Opening", "Classes"], [OPENING, rel, rel])],
            )

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 9)
        self.assertEqual(findings[0]["message"], f"view 'Set Theory' manualOrder repeats '{rel}'")

    def test_check_9_stale_group(self) -> None:
        def build(root: Path) -> None:
            rel = "wiki-nodes/set-theory/lone.md"
            write(root, rel, node_text("Lone", "axiom", "drafted", [], sub_category="Classes"))
            write_base(
                root,
                ["Opening", "Set Theory"],
                [OPENING, rel],
                [("Set Theory", ["Opening", "Classes", "Obsolete"], [OPENING, rel])],
            )

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 9)
        self.assertEqual(
            findings[0]["message"],
            "view 'Set Theory' groupOrder lists 'Obsolete', which no listed node has",
        )

    def test_check_9_opening_not_first(self) -> None:
        def build(root: Path) -> None:
            rel = "wiki-nodes/set-theory/lone.md"
            write(root, rel, node_text("Lone", "axiom", "drafted", [], sub_category="Classes"))
            write_base(
                root,
                ["Opening", "Set Theory"],
                [OPENING, rel],
                [("Set Theory", ["Classes", "Opening"], [OPENING, rel])],
            )

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 9)
        self.assertEqual(findings[0]["message"], "view 'Set Theory' groupOrder must list Opening first")

    def test_check_9_overview(self) -> None:
        early = "wiki-nodes/set-theory/early.md"
        late = "wiki-nodes/set-theory/late.md"

        def build(root: Path) -> None:
            write(root, early, node_text("Early", "axiom", "drafted", [], sub_category="Classes"))
            write(root, late, node_text("Late", "axiom", "drafted", [], sub_category="Classes"))
            write_base(
                root,
                ["Opening", "Set Theory"],
                [OPENING, late, early],
                [("Set Theory", ["Opening", "Classes"], [OPENING, early, late])],
            )

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 9)
        self.assertEqual(len(findings), 1)
        self.assertIn(early, findings[0]["message"])
        self.assertIn(late, findings[0]["message"])
        self.assertIn("position 2", findings[0]["message"])

    def test_check_9_import_order(self) -> None:
        def build(root: Path) -> None:
            early = "wiki-nodes/set-theory/early.md"
            late = "wiki-nodes/set-theory/late.md"
            paired(root, early, "Early", "axiom", "ready", "lean/MkLib/SetTheory/Early.lean", sub_category="Classes")
            paired(
                root,
                late,
                "Late",
                "axiom",
                "ready",
                "lean/MkLib/SetTheory/Late.lean",
                imports=["MkLib.SetTheory.Early"],
                sub_category="Classes",
            )
            order = [OPENING, late, early]
            write_base(
                root,
                ["Opening", "Set Theory"],
                order,
                [("Set Theory", ["Opening", "Classes"], order)],
            )

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 9)
        self.assertEqual(len(findings), 2)
        self.assertTrue(all("stands before" in item["message"] for item in findings))
        self.assertTrue(all("early.md" in item["message"] and "late.md" in item["message"] for item in findings))

    def test_check_9_missing_base(self) -> None:
        findings, _inventory, _root = self.vault(lambda root: None, base=False)
        self.assert_only(findings, 9)
        self.assertEqual(len(findings), 1)
        self.assertEqual(findings[0]["path"], check.load_spec()["review"]["path"])
        self.assertIsNone(findings[0]["line"])
        self.assertEqual(findings[0]["message"], "the review base is missing")

    def test_check_9_malformed(self) -> None:
        def build(root: Path) -> None:
            write(root, check.load_spec()["review"]["path"], "views: [\n")

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 9)
        self.assertEqual(len(findings), 1)
        self.assertIn("malformed", findings[0]["message"])
        self.assertEqual(findings[0]["line"], 1)

    def test_parse_review_base(self) -> None:
        text = "\n".join(
            [
                "filters:",
                "  and:",
                "    - kept.aside",
                "views:",
                "  - type: \"bases-manual-order\"",
                "    name: 'It''s fine'",
                "    groupBy:",
                "      property: \"sub-category\"",
                "      direction: ASC",
                "    groupOrder:",
                "      - Opening",
                '      - "A \\"quoted\\" group"',
                "    order:",
                "      - file.name",
                "    columnSize:",
                "      file.name: 217",
                "    manualOrder: []",
            ]
        )
        views = check.parse_review_base(text)
        self.assertEqual(views[0].name, "It's fine")
        self.assertEqual(views[0].type_name, "bases-manual-order")
        self.assertEqual(views[0].group_by, "sub-category")
        self.assertEqual(views[0].group_order[0].value, "Opening")
        self.assertEqual(views[0].group_order[0].line, 11)
        self.assertEqual(views[0].group_order[1].value, 'A "quoted" group')
        self.assertEqual(views[0].manual_order, [])
        with self.assertRaises(check.ReviewBaseError) as caught:
            check.parse_review_base("\tviews:\n")
        self.assertEqual(caught.exception.line, 1)

    def test_check_10_clean(self) -> None:
        def build(root: Path) -> None:
            write(
                root,
                macros_rel(),
                macros_json(
                    [
                        {"name": "Tuple", "definition": r"\left\langle #1 \right\rangle", "usage": r"\Tuple{x}"},
                        {"name": "emptyset", "definition": r"\varnothing", "usage": r"\emptyset"},
                    ]
                ),
            )
            body = r"""## _Statement_

The empty class $\emptyset$ has no member, and $\Tuple{x}$ is a tuple.

$$
\begin{aligned}
\forall x\,(x \in \emptyset)
\end{aligned}
$$

Spaced arguments still parse:
$$
\Tuple
{y}
$$

Symbols $\#\%\_\&\:\;\!\ \\q$ stay allowed.
"""
            write(root, "wiki-nodes/set-theory/empty.md", node_text("Empty", "axiom", "drafted", [], body=body))

        findings, _inventory, _root = self.vault(build)
        self.assertEqual(findings, [], msg=json.dumps(findings, ensure_ascii=False, indent=2))
        commands = check.load_spec()["notation"]["standardCommands"]
        self.assertNotIn("emptyset", commands)
        self.assertIn("forall", commands)
        self.assertIn("begin", commands)

    def test_check_10_unknown_command(self) -> None:
        def build(root: Path) -> None:
            body = "## _Statement_\n\nSee $\\foo$.\n"
            write(root, "wiki-nodes/set-theory/foo.md", node_text("Foo", "axiom", "drafted", [], body=body))

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 10)
        message = (
            "`\\foo` is neither a macro of data.json nor a standard command of the check; "
            "only the human adds notation"
        )
        self.assertEqual([item["message"] for item in findings], [message])
        self.assertEqual(
            [(item["path"], item["line"]) for item in findings],
            [("wiki-nodes/set-theory/foo.md", 14)],
        )

    def test_check_10_command_from_definition(self) -> None:
        def build(root: Path) -> None:
            write(
                root,
                macros_rel(),
                macros_json(
                    [
                        {"name": "Tuple", "definition": r"\left\langle #1 \right\rangle", "usage": r"\Tuple{x}"},
                        {"name": "IsElement", "definition": r"\mathfrak{M}", "usage": r"\IsElement"},
                        {"name": "Successor", "definition": r"\mathfrak{s}", "usage": r"\Successor"},
                    ]
                ),
            )
            body = (
                "## _Statement_\n\nAngle $\\langle$, fraktur $\\mathfrak{M}$ and $\\mathfrak { s }$, "
                "the letter $\\mathfrak{A}$, and the name $\\mathrm{Min}$.\n"
            )
            write(root, "wiki-nodes/set-theory/angle.md", node_text("Angle", "axiom", "drafted", [], body=body))

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 10)
        self.assertEqual(
            [item["message"] for item in findings],
            [
                "`\\langle` is not allowed in a formula; write the macro `\\Tuple` (data.json)",
                "`\\mathfrak{M}` is not allowed in a formula; write the macro `\\IsElement` (data.json)",
                "`\\mathfrak{s}` is not allowed in a formula; write the macro `\\Successor` (data.json)",
                "`\\mathrm{Min}` sets a name, not a letter; a name is a macro, and only the human adds notation",
            ],
        )

    def test_check_10_formula_in_annotation_block(self) -> None:
        def build(root: Path) -> None:
            write(
                root,
                macros_rel(),
                macros_json(
                    [
                        {"name": "Tuple", "definition": r"\left\langle #1 \right\rangle", "usage": r"\Tuple{x}"},
                        {"name": "IsElement", "definition": r"\mathfrak{M}", "usage": r"\IsElement"},
                        {"name": "Successor", "definition": r"\mathfrak{s}", "usage": r"\Successor"},
                    ]
                ),
            )
            body = "\n".join(
                [
                    "## _Statement_",
                    "",
                    r"The name $\mathrm{Min}$ is outside.",
                    "",
                    "> [!todo] Title",
                    r"> The name $\mathrm{Min}$ is inside.",
                    "",
                ]
            )
            write(root, "wiki-nodes/set-theory/angle.md", node_text("Angle", "axiom", "drafted", [], body=body))

        findings, _inventory, root = self.vault(build)
        self.assert_only(findings, 10)
        self.assertEqual(len(findings), 1)
        self.assertEqual(
            findings[0]["message"],
            "`\\mathrm{Min}` sets a name, not a letter; a name is a macro, and only the human adds notation",
        )
        lines = (root / findings[0]["path"]).read_text(encoding="utf-8").splitlines()
        self.assertEqual(lines[findings[0]["line"] - 1], r"The name $\mathrm{Min}$ is outside.")

    def test_check_10_escaped_braces(self) -> None:
        def build(root: Path) -> None:
            body = "## _Statement_\n\nThe class $\\{x\\}$ is the wrong command, and so is $\\|$.\n"
            write(root, "wiki-nodes/set-theory/brace.md", node_text("Brace", "axiom", "drafted", [], body=body))

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 10)
        self.assertEqual(
            [item["message"] for item in findings],
            [
                "`\\{` is not allowed in a formula; write `\\Class{...}`",
                "`\\|` is neither a macro of data.json nor a standard command of the check; only the human adds notation",
                "`\\}` is not allowed in a formula; write `\\Class{...}`",
            ],
        )

    def test_check_10_local_definition(self) -> None:
        def build(root: Path) -> None:
            body = (
                "## _Statement_\n\n"
                "$\\newcommand$ $\\renewcommand$ $\\providecommand$ $\\def$ "
                "$\\gdef$ $\\edef$ $\\let$ $\\DeclareMathOperator$.\n"
            )
            write(root, "wiki-nodes/set-theory/local.md", node_text("Local", "axiom", "drafted", [], body=body))

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 10)
        self.assertEqual(len(findings), 8)
        for item in findings:
            self.assertIn("notation is defined only in data.json", item["message"])
            self.assertNotIn("neither a macro", item["message"])

    def test_check_10_environment(self) -> None:
        def build(root: Path) -> None:
            body = "## _Statement_\n\n$$\n\\begin{equation}\nx\n\\end{equation}\n$$\n"
            write(root, "wiki-nodes/set-theory/display.md", node_text("Display", "axiom", "drafted", [], body=body))

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 10)
        self.assertEqual(
            [item["message"] for item in findings],
            [
                "`\\begin{equation}` is not an allowed environment",
                "`\\end{equation}` is not an allowed environment",
            ],
        )

    def test_check_10_arity(self) -> None:
        def build(root: Path) -> None:
            write(
                root,
                macros_rel(),
                macros_json([{"name": "Tuple", "definition": r"\left\langle #1 \right\rangle", "usage": r"\Tuple{x}"}]),
            )
            body = "## _Statement_\n\nA tuple $\\Tuple{x}$ is written with braces, and $\\Tuple$ is not.\n"
            write(root, "wiki-nodes/set-theory/pair.md", node_text("Pair", "axiom", "drafted", [], body=body))

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 10)
        self.assertEqual(len(findings), 1)
        self.assertEqual(findings[0]["message"], "`\\Tuple` requires 1 brace group")

    def test_check_10_outside_formula(self) -> None:
        def build(root: Path) -> None:
            body = r"""## _Statement_

Prose may name \foo, \langle, \newcommand, and \{ without a formula.

The formula $\forall x$ is allowed.

A skipped `$\foo$` token.

```
$\foo$
```
"""
            write(root, "wiki-nodes/set-theory/prose.md", node_text("Prose", "axiom", "drafted", [], body=body))

        findings, _inventory, _root = self.vault(build)
        self.assertEqual(findings, [], msg=json.dumps(findings, ensure_ascii=False, indent=2))

    def test_check_10_malformed_entry(self) -> None:
        def build(root: Path) -> None:
            write(
                root,
                macros_rel(),
                macros_json(
                    [
                        {"name": "1bad", "definition": "x", "usage": "y"},
                        {"name": "Tuple", "definition": "", "usage": "z"},
                    ]
                ),
            )
            write(root, "wiki-nodes/set-theory/ax.md", node_text("Ax", "axiom", "drafted", []))

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 10)
        self.assertEqual(len(findings), 2)
        self.assertEqual(findings[0]["line"], 4)
        self.assertEqual(findings[0]["message"], "macro name `1bad` does not match ^[A-Za-z]+$")
        self.assertEqual(findings[1]["line"], 9)
        self.assertEqual(findings[1]["message"], "macro `Tuple` lacks a non-empty definition")
        self.assertTrue(all(item["path"] == macros_rel() for item in findings))

    def test_check_10_missing_macros_file(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        code, _out, err = run_main(Path(tmp.name))
        self.assertEqual(code, 2)
        self.assertIn("setup error", err)
        self.assertIn("missing", err)

    def test_opening_draft_with_modules(self) -> None:
        findings, inventory, _root = self.vault(lambda root: None)
        self.assertEqual(findings, [], msg=json.dumps(findings, ensure_ascii=False, indent=2))
        row = next(item for item in inventory if item["path"] == OPENING)
        self.assertEqual(row["type"], "opening")
        self.assertEqual(row["status"], "drafted")
        self.assertEqual(row["lean"], check.load_spec()["vaultModules"])

    def test_opening_missing(self) -> None:
        def build(root: Path) -> None:
            spec = check.load_spec()
            (root / spec["opening"]["path"]).unlink()
            for rel in spec["vaultModules"]:
                (root / rel).unlink()

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 1)
        self.assertIn("opening node is missing", findings[0]["message"])

    def test_opening_wrong_type(self) -> None:
        def build(root: Path) -> None:
            write_opening(root, status="drafted", lean=[], type_="axiom", body="## _Statement_\n\nA statement.\n")

        findings, _inventory, _root = self.vault(build)
        self.assertTrue(any("must have type opening" in item["message"] for item in findings))

    def test_second_opening(self) -> None:
        def build(root: Path) -> None:
            write(
                root,
                "wiki-nodes/set-theory/other.md",
                node_text("Other", "opening", "drafted", []),
            )

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 1)
        self.assertIn("allowed only on", findings[0]["message"])

    def test_opening_disallowed_heading(self) -> None:
        def build(root: Path) -> None:
            write_opening(root, body="# Title\n\n## _Statement_\n\nA statement.\n")

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 4)
        self.assertEqual(len(findings), 1)
        self.assertIn("disallowed heading", findings[0]["message"])

    def test_opening_missing_statement(self) -> None:
        def build(root: Path) -> None:
            write_opening(root, body="The opening states the logic.\n")

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 4)
        self.assertIn("missing section Statement", findings[0]["message"])

    def test_opening_forbidden_proof(self) -> None:
        def build(root: Path) -> None:
            write_opening(root, body="## _Statement_\n\nA statement.\n\n## _Proof_\n\nA proof.\n")

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 4)
        self.assertIn("section Proof is not allowed on opening", findings[0]["message"])

    def test_opening_statement_convention_remark(self) -> None:
        def build(root: Path) -> None:
            body = "\n".join(
                [
                    "## _Statement_",
                    "",
                    "The opening states the logic.",
                    "",
                    "## _Convention_",
                    "",
                    "A convention.",
                    "",
                    "## _Remark_",
                    "",
                    "### On the opening",
                    "",
                    "A remark.",
                    "",
                ]
            )
            write_opening(root, body=body)

        findings, _inventory, _root = self.vault(build)
        self.assertEqual(findings, [], msg=json.dumps(findings, ensure_ascii=False, indent=2))

    def test_wiki_node_directly_in_wiki_nodes(self) -> None:
        def build(root: Path) -> None:
            write(root, "wiki-nodes/loose.md", node_text("Loose", "axiom", "drafted", []))

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 2)
        self.assertIn("subject directory", findings[0]["message"])

    def test_vault_module_names_another_node(self) -> None:
        def build(root: Path) -> None:
            rel = "wiki-nodes/set-theory/other.md"
            module = check.load_spec()["vaultModules"][0]
            write(root, rel, node_text("Other", "axiom", "ready", [module]))
            write(root, module, lean_module(f"mklib:link node={rel}"))

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 5)
        text = "\n".join(item["message"] for item in findings)
        self.assertIn("instead of the opening node", text)

    def test_obsolete_vault_marker(self) -> None:
        def build(root: Path) -> None:
            write(root, "lean/MkLib/NotVault.lean", lean_module("mklib:link vault"))

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 5)
        self.assertIn("obsolete marker; vault modules name the opening node", findings[0]["message"])

    def test_other_node_lists_vault_module(self) -> None:
        def build(root: Path) -> None:
            rel = "wiki-nodes/set-theory/borrow.md"
            module = check.load_spec()["vaultModules"][0]
            write(root, rel, node_text("Borrow", "axiom", "ready", [module]))

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 5)
        self.assertTrue(any("only the opening node" in item["message"] for item in findings))

    def test_check_6_link_form(self) -> None:
        def build(root: Path) -> None:
            body = "\n".join(
                [
                    "## _Statement_",
                    "",
                    "No text [[Beta]].",
                    "",
                    "Dot [[./Alpha|Alpha]].",
                    "",
                    "Suffix [[Alpha.md|Alpha]].",
                    "",
                    "Root [[/opening|Opening]].",
                    "",
                    "Bare [[Alpha|Alpha]] and vault-root [[wiki-nodes/set-theory/Alpha|Alpha]].",
                    "",
                ]
            )
            write(root, "wiki-nodes/set-theory/alpha.md", node_text("Alpha", "axiom", "drafted", [], body=body))

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 6)
        text = "\n".join(item["message"] for item in findings)
        self.assertIn("no display text", text)
        self.assertIn("starts with ./", text)
        self.assertIn("ends with .md", text)
        self.assertIn("starts with /", text)
        self.assertIn("unresolved wikilink [[Alpha|Alpha]]", text)
        self.assertIn("unresolved wikilink [[wiki-nodes/set-theory/Alpha|Alpha]]", text)

    def test_check_6_wikilink_in_annotation_block(self) -> None:
        def build(root: Path) -> None:
            body = "\n".join(
                [
                    "## _Statement_",
                    "",
                    "> [!todo] Title",
                    "> No text [[beta]].",
                    "",
                ]
            )
            write(root, "wiki-nodes/set-theory/alpha.md", node_text("Alpha", "axiom", "drafted", [], body=body))
            write(root, "wiki-nodes/set-theory/beta.md", node_text("Beta", "axiom", "drafted", []))

        findings, _inventory, root = self.vault(build)
        self.assertEqual(len(findings), 1, msg=json.dumps(findings, ensure_ascii=False, indent=2))
        item = findings[0]
        self.assertEqual(item["severity"], "error")
        self.assertEqual(item["check"], 6)
        self.assertEqual(item["path"], "wiki-nodes/set-theory/alpha.md")
        self.assertEqual(item["message"], "wikilink [[beta]] has no display text")
        lines = (root / item["path"]).read_text(encoding="utf-8").splitlines()
        self.assertEqual(lines[item["line"] - 1], "> No text [[beta]].")

    def test_check_6_relative_alias_and_bar(self) -> None:
        def build(root: Path) -> None:
            body = "\n".join(
                [
                    "## _Statement_",
                    "",
                    "See [[beta|Beta]].",
                    "",
                    "A table cell writes [[beta\\|Beta]] beside other words.",
                    "",
                ]
            )
            write(root, "wiki-nodes/set-theory/alpha.md", node_text("Alpha", "axiom", "drafted", [], body=body))
            write(root, "wiki-nodes/set-theory/beta.md", node_text("Beta", "axiom", "drafted", []))

        findings, _inventory, _root = self.vault(build)
        self.assertEqual(findings, [], msg=json.dumps(findings, ensure_ascii=False, indent=2))

    def test_check_6_alias_mismatch(self) -> None:
        def build(root: Path) -> None:
            body = "## _Statement_\n\nSee [[beta|not an alias]].\n"
            write(root, "wiki-nodes/set-theory/alpha.md", node_text("Alpha", "axiom", "drafted", [], body=body))
            write(root, "wiki-nodes/set-theory/beta.md", node_text("Beta", "axiom", "drafted", []))

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 6)
        self.assertIn("not an alias", findings[0]["message"])

    def test_check_6_article_rejected_in_node(self) -> None:
        def build(root: Path) -> None:
            body = "## _Statement_\n\nSee [[extensionality|the Extensionality]] and [[extensionality|An Extensionality]].\n"
            write(root, "wiki-nodes/set-theory/alpha.md", node_text("Alpha", "axiom", "drafted", [], body=body))
            write(root, "wiki-nodes/set-theory/extensionality.md", node_text("Extensionality", "axiom", "drafted", []))

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 6)
        self.assertEqual(len(findings), 2)
        self.assertTrue(all("not an alias" in item["message"] for item in findings))

    def test_check_6_other_prefix_rejected(self) -> None:
        def build(root: Path) -> None:
            body = "\n".join(
                [
                    "## _Statement_",
                    "",
                    "See [[extensionality|some Extensionality]].",
                    "",
                    "See [[extensionality|the  Extensionality]].",
                    "",
                    "See [[extensionality|the the Extensionality]].",
                    "",
                ]
            )
            write(root, "wiki-nodes/set-theory/alpha.md", node_text("Alpha", "axiom", "drafted", [], body=body))
            write(root, "wiki-nodes/set-theory/extensionality.md", node_text("Extensionality", "axiom", "drafted", []))

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 6)
        self.assertEqual(len(findings), 3)
        self.assertTrue(all("not an alias" in item["message"] for item in findings))

    def test_check_6_shortest_relative_path(self) -> None:
        def build(root: Path) -> None:
            write(root, PARADOX_PATH, node_text(PARADOX, "axiom", "drafted", []))
            body = "\n".join(
                [
                    "## _Statement_",
                    "",
                    f"Long [[../set-theory/russells-paradox|{PARADOX}]].",
                    "",
                    f"A cell writes [[../set-theory/russells-paradox\\|{PARADOX}]] too.",
                    "",
                    f"Short [[russells-paradox|{PARADOX}]].",
                    "",
                ]
            )
            write(root, "wiki-nodes/set-theory/alpha.md", node_text("Alpha", "axiom", "drafted", [], body=body))

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 6)
        message = "wikilink path is not the shortest relative path; write [[russells-paradox|...]]"
        self.assertEqual([item["message"] for item in findings], [message, message])

    def test_no_link_to_opening_node(self) -> None:
        def build(root: Path) -> None:
            body = "## _Statement_\n\nSee [[../opening|Opening]] and ![[../opening]].\n"
            write(root, "wiki-nodes/set-theory/alpha.md", node_text("Alpha", "axiom", "drafted", [], body=body))

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 6)
        self.assertEqual(len(findings), 2)
        self.assertTrue(all(item["message"] == "no wiki-node links to the opening node; its words are not linked" for item in findings))

    def test_check_1_opening_subcategory(self) -> None:
        def build(root: Path) -> None:
            path = check.load_spec()["opening"]["path"]
            text = (root / path).read_text(encoding="utf-8")
            write(root, path, text.replace("sub-category: Opening", "sub-category: Logic", 1))

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 1)
        self.assertEqual(
            findings[0]["message"],
            "sub-category is 'Logic' but the opening node requires 'Opening'",
        )

    def test_check_1_subcategory_opening_is_reserved(self) -> None:
        def build(root: Path) -> None:
            write(
                root,
                "wiki-nodes/set-theory/alpha.md",
                node_text("Alpha", "axiom", "drafted", [], sub_category="Opening"),
            )

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 1)
        self.assertEqual(
            findings[0]["message"],
            f"sub-category Opening is allowed only on {OPENING}",
        )

    def test_check_13_valid_correspondence(self) -> None:
        body = "\n".join(
            [
                "## _Statement_",
                "",
                "Every class equals itself.",
                "%%",
                "This comment belongs to the nearest paragraph above, and what follows states that paragraph in full.",
                "",
                "The sentence states the claim the module calls “rfl”.",
                "%%",
                "",
                "## _Proof_",
                "",
                "Let $x$ be a class.",
                "",
                "%%",
                "This comment belongs to the nearest paragraph above, and what follows states that paragraph in full.",
                "",
                "The sentence names the variable.",
                "%%",
                "",
                "In symbols,",
                "$$",
                "x = x.",
                "$$",
                "  %%",
                "  This comment belongs to the nearest paragraph above, and what follows states that paragraph in full.",
                "",
                "The display is that equation.",
                "  %%",
            ]
        )
        findings, _root = self.node_findings(body)
        self.assertEqual(findings, [], msg=json.dumps(findings, ensure_ascii=False, indent=2))

    def test_check_13_comment_in_verification(self) -> None:
        body = "\n".join(
            [
                "## _Statement_",
                "",
                "A statement.",
                "",
                "## _Verification_",
                "",
                "The class is chosen.",
                "%%",
                "This comment belongs to the nearest paragraph above, and what follows states that paragraph in full.",
                "",
                "The sentence states the existence.",
                "%%",
            ]
        )

        def build(root: Path) -> None:
            write_definition(
                root,
                "wiki-nodes/set-theory/verified.md",
                "Verified",
                "ready",
                "lean/MkLib/SetTheory/Definitions/Verified.lean",
                body,
                CHOOSING_DEF,
            )

        findings, _inventory, _root = self.vault(build)
        self.assertEqual(findings, [], msg=json.dumps(findings, ensure_ascii=False, indent=2))

    def test_check_13_ignored_in_code(self) -> None:
        body = "\n".join(
            [
                "## _Statement_",
                "",
                "A statement keeps `%% text %%` in inline code.",
                "A formula keeps $%%$ in math.",
                "",
                "```",
                "%% text %%",
                "```",
                "",
                "```markdown",
                "%%",
                "mklib:correspondence of=below",
                "%%",
                "```",
            ]
        )
        findings, _root = self.node_findings(body)
        self.assertEqual(findings, [], msg=json.dumps(findings, ensure_ascii=False, indent=2))

    def test_check_13_comment_in_annotation_block(self) -> None:
        body = "\n".join(
            [
                "## _Statement_",
                "",
                "Every class equals itself.",
                "",
                "> [!todo] Title",
                "> %%",
                "> This comment belongs to the nearest paragraph above, and what follows states that paragraph in full.",
                ">",
                "> The sentence states a task, not the paragraph.",
                "> %%",
                "",
                "## _Proof_",
                "",
                "Let $x$ be a class.",
            ]
        )
        findings, _root = self.node_findings(body)
        self.assertEqual(findings, [], msg=json.dumps(findings, ensure_ascii=False, indent=2))

    def test_check_13_delimiters_share_a_line(self) -> None:
        body = "\n".join(
            [
                "## _Statement_",
                "",
                "A statement.",
                "%% text %%",
            ]
        )
        self.assert_correspondence(
            body,
            "a correspondence comment has %% on a line of its own, opening and closing",
            "%% text %%",
        )

    def test_check_13_unterminated(self) -> None:
        body = "\n".join(
            [
                "## _Statement_",
                "",
                "A statement.",
                "%%",
                "This comment belongs to the nearest paragraph above, and what follows states that paragraph in full.",
                "",
                "The close is missing.",
            ]
        )
        self.assert_correspondence(body, "a correspondence comment has %% on a line of its own, opening and closing")

    def test_check_13_missing_marker(self) -> None:
        body = "\n".join(
            [
                "## _Statement_",
                "",
                "A statement.",
                "%%",
                "The paragraph joins two steps.",
                "%%",
            ]
        )
        self.assert_correspondence(
            body,
            "an Obsidian comment in a wiki-node opens with the sentence “This comment belongs to the nearest paragraph above, and what follows states that paragraph in full.”",
        )

    def test_check_13_wrong_marker(self) -> None:
        body = "\n".join(
            [
                "## _Statement_",
                "",
                "A statement.",
                "%%",
                "mklib:correspondence of=below",
                "The paragraph joins two steps.",
                "%%",
            ]
        )
        self.assert_correspondence(
            body,
            "an Obsidian comment in a wiki-node opens with the sentence “This comment belongs to the nearest paragraph above, and what follows states that paragraph in full.”",
        )

    def test_check_13_marker_without_text(self) -> None:
        body = "\n".join(
            [
                "## _Statement_",
                "",
                "A statement.",
                "%%",
                "This comment belongs to the nearest paragraph above, and what follows states that paragraph in full.",
                "",
                "%%",
            ]
        )
        self.assert_correspondence(body, "a correspondence comment states the paragraph above in full")

    def test_check_13_no_blank_line(self) -> None:
        body = "\n".join(
            [
                "## _Statement_",
                "",
                "A statement.",
                "%%",
                "This comment belongs to the nearest paragraph above, and what follows states that paragraph in full.",
                "The prose starts on the next line.",
                "%%",
            ]
        )
        self.assert_correspondence(body, "a blank line follows the opening sentence of a correspondence comment")

    def test_check_13_remark_section(self) -> None:
        body = "\n".join(
            [
                "## _Statement_",
                "",
                "A statement.",
                "",
                "## _Remark_",
                "",
                "### On the wording",
                "",
                "The remark explains a choice.",
                "%%",
                "This comment belongs to the nearest paragraph above, and what follows states that paragraph in full.",
                "",
                "This comment is in the remark.",
                "%%",
            ]
        )
        self.assert_correspondence(
            body,
            "a correspondence comment stands in ## _Statement_, ## _Verification_, or ## _Proof_",
        )

    def test_check_13_two_blank_lines(self) -> None:
        body = "\n".join(
            [
                "## _Statement_",
                "",
                "A statement.",
                "",
                "## _Proof_",
                "",
                "A paragraph stands here.",
                "",
                "",
                "%%",
                "This comment belongs to the nearest paragraph above, and what follows states that paragraph in full.",
                "",
                "The gap is two blank lines.",
                "%%",
            ]
        )
        self.assert_correspondence(
            body,
            "a correspondence comment follows its paragraph, on the next line or after one blank line",
        )

    def test_check_13_follows_heading(self) -> None:
        body = "\n".join(
            [
                "## _Statement_",
                "",
                "A statement.",
                "",
                "## _Proof_",
                "%%",
                "This comment belongs to the nearest paragraph above, and what follows states that paragraph in full.",
                "",
                "Nothing stands above this comment.",
                "%%",
            ]
        )
        self.assert_correspondence(
            body,
            "a correspondence comment follows its paragraph, on the next line or after one blank line",
        )

    def test_check_13_after_another_comment(self) -> None:
        body = "\n".join(
            [
                "## _Statement_",
                "",
                "A statement.",
                "",
                "## _Proof_",
                "",
                "A paragraph stands here.",
                "%%",
                "This comment belongs to the nearest paragraph above, and what follows states that paragraph in full.",
                "",
                "The first comment belongs to the paragraph.",
                "%%",
                "%%",
                "This comment belongs to the nearest paragraph above, and what follows states that paragraph in full.",
                "",
                "The second comment has no paragraph of its own.",
                "%%",
            ]
        )
        findings, root = self.node_findings(body)
        self.assertEqual(
            [item["check"] for item in findings],
            [13],
            msg=json.dumps(findings, ensure_ascii=False, indent=2),
        )
        item = findings[0]
        self.assertEqual(
            item["message"],
            "a correspondence comment follows its paragraph, on the next line or after one blank line",
        )
        lines = (root / item["path"]).read_text(encoding="utf-8").splitlines()
        self.assertEqual(lines[item["line"] - 1].strip(), "%%")
        self.assertEqual(lines[item["line"] - 2].strip(), "%%")

    def test_check_13_html_comment(self) -> None:
        body = "\n".join(
            [
                "## _Statement_",
                "",
                "A statement keeps `<!-- -->` in inline code and $<!-- -->$ in a formula.",
                "<!-- -->",
                "",
                "```",
                "<!-- -->",
                "```",
            ]
        )
        findings, root = self.node_findings(body)
        correspondence = [item for item in findings if item["check"] == 13]
        self.assertEqual(len(correspondence), 1, msg=json.dumps(findings, ensure_ascii=False, indent=2))
        item = correspondence[0]
        self.assertEqual(item["severity"], "error")
        self.assertEqual(
            item["message"],
            "a correspondence comment is delimited by %%, not by an HTML comment",
        )
        self.assertEqual(item["path"], "wiki-nodes/set-theory/noted.md")
        lines = (root / item["path"]).read_text(encoding="utf-8").splitlines()
        self.assertEqual(lines[item["line"] - 1].strip(), "<!-- -->")
        self.assertEqual(
            lines[item["line"] - 2].strip(),
            "A statement keeps `<!-- -->` in inline code and $<!-- -->$ in a formula.",
        )
        others = {number for number, line in enumerate(lines, start=1) if line.strip() == "<!-- -->" and number != item["line"]}
        reported = {found["line"] for found in findings}
        self.assertTrue(others.isdisjoint(reported), msg=json.dumps(findings, ensure_ascii=False, indent=2))

    def width_findings(self, body: str, widths, kept: list[dict] | None = None) -> tuple[list[dict], list[dict]]:
        """Run check 14 on one note with ``measure_widths`` replaced. Return the findings and the formulas measured."""
        spec = json.loads(json.dumps(check.load_spec()))
        spec["formulaWidth"] = {"display": 30, "inline": 12, "kept": kept or []}
        measured: list[dict] = []

        def fake(_root, _macros, formulas):
            measured.extend(formulas)
            if isinstance(widths, Exception):
                raise widths
            return [widths.get(item["tex"], 1.0) for item in formulas]

        findings: list[dict] = []
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            write(root, "wiki-nodes/set-theory/wide.md", body)
            with mock.patch.object(check, "measure_widths", fake):
                check.check_formula_width(findings, root, spec)
        return findings, measured

    def test_check_14_limits(self) -> None:
        body = "## _Statement_\n\nAn inline $a$ and $b$, and\n$$\nc\n$$\nand\n$$\nd\n$$\n"
        findings, _ = self.width_findings(body, {"a": 12.0, "b": 12.1, "c": 30.0, "d": None})
        self.assertEqual([(item["severity"], item["check"], item["line"]) for item in findings], [("warning", 14, 3)])
        self.assertIn("inline formula is 12.1 em wide, over 12 em", findings[0]["message"])
        findings, _ = self.width_findings(body, {"c": 30.1})
        self.assertEqual([item["line"] for item in findings], [4])
        self.assertIn("displayed formula", findings[0]["message"])

    def test_check_14_formulas_not_measured(self) -> None:
        body = (
            "## _Proof_\n\nRead $a$ and `$b$`.\n\n%%\nThe comment says $c$.\n%%\n\n"
            "> [!todo] Task\n> Write $d$.\n\nThen $e$.\n"
        )
        _, measured = self.width_findings(body, {})
        self.assertEqual([item["tex"] for item in measured], ["a", "e"])

    def test_check_14_kept(self) -> None:
        body = "## _Statement_\n\nThus\n$$\nx   =\ny\n$$\n"
        entry = {"node": "wiki-nodes/set-theory/wide.md", "formula": "x = y", "reason": "seen whole"}
        self.assertEqual(self.width_findings(body, {"x = y": 40.0}, [entry])[0], [])
        lapsed = dict(entry, formula="x = z")
        self.assertEqual(len(self.width_findings(body, {"x = y": 40.0}, [lapsed])[0]), 1)

    def test_check_14_unavailable(self) -> None:
        findings, _ = self.width_findings("## _Statement_\n\nRead $a$.\n", FileNotFoundError("node"))
        self.assertEqual([(item["severity"], item["check"]) for item in findings], [("warning", 14)])
        self.assertIn("was not measured", findings[0]["message"])

    def test_check_14_spec(self) -> None:
        for bad in (None, {"display": 0, "inline": 12, "kept": []}, {"display": 30, "inline": 12, "kept": [{"node": "a"}]}):
            with self.assertRaises(check.SetupError):
                check.width_spec({"formulaWidth": bad})

    def test_setup_error(self) -> None:
        missing = Path(tempfile.gettempdir()) / "library-check-missing-root"
        code, _out, err = run_main(missing)
        self.assertEqual(code, 2)
        self.assertIn("setup error", err)


if __name__ == "__main__":
    unittest.main()
