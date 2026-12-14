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


OPENING = "classes-and-sets.md"


def review_link(node_path: str, text: str) -> str:
    stem = node_path[:-3] if node_path.endswith(".md") else node_path
    return f"[[../{stem}|{text}]]"


def review_entry(node_path: str, text: str, type_: str, status: str) -> str:
    link = review_link(node_path, text)
    label = type_[:1].upper() + type_[1:]
    chain = ("drafted", "ready", "reviewed")
    lit = set(chain[: chain.index(status) + 1]) if status in chain else set()
    lines = [f"{label}: {link}"]
    for flag, name in zip((*chain, "published"), ("Drafted", "Ready", "Reviewed", "Published"), strict=True):
        on = flag in lit or (flag == "published" and status == "published")
        mark = "x" if on else " "
        lines.append(f"\t- [{mark}] {name}")
    return "\n".join(lines)


def review_list(entries: list[str]) -> str:
    blocks = [f"{number}. {entry}" for number, entry in enumerate(entries, 1)]
    return "\n".join(blocks) + "\n"


def write_opening(
    root: Path,
    status: str = "drafted",
    lean: list[str] | None = None,
    type_: str | None = None,
    body: str | None = None,
    alias: str = "Classes and Sets",
) -> None:
    spec = check.load_spec()
    path = spec["opening"]["path"]
    if type_ is None:
        type_ = spec["opening"]["type"]
    if lean is None:
        lean = list(spec["vaultModules"])
    if body is None:
        body = "## _Statement_\n\nThe opening states the logic.\n"
    write(root, path, node_text(alias, type_, status, lean, body=body))
    module_imports = {
        "lean/MkLib/IsElement.lean": ["MkLib.Primitives"],
        "lean/MkLib/MemImpliesIsElement.lean": ["MkLib.IsElement"],
    }
    for rel in spec["vaultModules"]:
        write(root, rel, lean_module(f"mklib:link node={path}", module_imports.get(rel, ())))


def node_text(alias: str, type_: str, status: str, lean: list[str], update: str = "2026-12-07", extra_aliases=(), body: str | None = None) -> str:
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
    chain = ("drafted", "ready", "reviewed")
    lit = set(chain[: chain.index(status) + 1]) if status in chain else set()
    for flag in (*chain, "published"):
        on = flag in lit or (flag == "published" and status == "published")
        lines.append(f"{flag}: {'true' if on else 'false'}")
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


def lean_module(marker: str, imports=()) -> str:
    lines = ["/-", f"  {marker}", "-/", ""]
    for name in imports:
        lines.append(f"import {name}")
    if imports:
        lines.append("")
    return "\n".join(lines)


def paired(root: Path, rel: str, alias: str, type_: str, status: str, module: str, imports=(), body: str | None = None, extra_aliases=(), update: str = "2026-12-07") -> None:
    lean = [module] if module else []
    write(root, rel, node_text(alias, type_, status, lean, update=update, extra_aliases=extra_aliases, body=body))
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

    def vault(self, build) -> tuple[list[dict], list[dict], Path]:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        write_minimal_macros(root)
        write_opening(root)
        build(root)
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
                node_text("Extensionality", "axiom", "ready", [EXT_MOD], body=ext_body),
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
                ),
            )
            write(
                root,
                "review/set-theory.md",
                "\n".join(
                    [
                        "## Classes",
                        "",
                        "### Paradoxes",
                        "",
                        review_list(
                            [
                                review_entry(EXT_PATH, "Extensionality", "axiom", "ready"),
                                review_entry(PARADOX_PATH, PARADOX, "theorem", "ready"),
                            ]
                        ).rstrip("\n"),
                        "",
                    ]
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
                        "drafted: true",
                        "ready: false",
                        "reviewed: false",
                        "published: false",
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
        self.assertEqual(findings[0]["line"], 10)

    def test_check_2_shared_alias(self) -> None:
        def build(root: Path) -> None:
            write(root, "wiki-nodes/a/alpha.md", node_text("Alpha", "axiom", "drafted", []))
            write(root, "wiki-nodes/b/beta.md", node_text("Beta", "axiom", "drafted", [], extra_aliases=("Alpha",)))

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 2)
        self.assertTrue(any("also used by" in item["message"] for item in findings))

    def test_check_2_filename_stem(self) -> None:
        def build(root: Path) -> None:
            write(root, "wiki-nodes/a/alpha.md", node_text("Alpha", "axiom", "drafted", []))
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
            write(root, "wiki-nodes/a/alpha.md", node_text("Alpha", "axiom", "drafted", [], extra_aliases=("Alpha",)))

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
            write(root, "review/Topics.md", review_list([review_entry(rel, "Claim", "theorem", "ready")]))

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 3)
        self.assertIn("Proof", findings[0]["message"])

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
            write(root, "review/Topics.md", review_list([review_entry(gap, "Gap", "axiom", "ready")]))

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
            write(root, "review/Topics.md", "## Part\n\nSee [[Missing Note]].\n")

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 6)
        paths = {item["path"] for item in findings}
        self.assertIn("wiki-nodes/set-theory/alpha.md", paths)
        self.assertIn("review/Topics.md", paths)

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
            write(root, "review/Topics.md", review_list([review_entry(rel, "Order", "axiom", "ready")]))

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

    def test_check_9_order(self) -> None:
        def build(root: Path) -> None:
            early = "wiki-nodes/set-theory/early.md"
            late = "wiki-nodes/set-theory/late.md"
            early_mod = "lean/MkLib/Order/Early.lean"
            mid = "lean/MkLib/Order/Mid.lean"
            late_mod = "lean/MkLib/Order/Late.lean"
            paired(root, early, "Early", "axiom", "ready", early_mod)
            paired(root, late, "Late", "axiom", "ready", late_mod, imports=["MkLib.Order.Mid"])
            write(root, mid, lean_module(f"mklib:companion of={early_mod}", ["MkLib.Order.Early"]))
            write(
                root,
                "review/Topics.md",
                review_list(
                    [
                        review_entry(late, "Late", "axiom", "ready"),
                        review_entry(early, "Early", "axiom", "ready"),
                    ]
                ),
            )

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 9)
        self.assertIn("appears before", findings[0]["message"])

    def test_check_9_missing(self) -> None:
        def build(root: Path) -> None:
            paired(root, "wiki-nodes/set-theory/lone.md", "Lone", "axiom", "ready", "lean/MkLib/Lone.lean")

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 9)
        self.assertIn("does not appear", findings[0]["message"])

    def test_check_9_draft(self) -> None:
        def build(root: Path) -> None:
            write(root, "wiki-nodes/set-theory/alpha.md", node_text("Alpha", "axiom", "drafted", []))
            write(
                root,
                "review/Topics.md",
                review_list([review_entry("wiki-nodes/set-theory/alpha.md", "Alpha", "axiom", "drafted")]),
            )

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 9)
        self.assertIn("ready false", findings[0]["message"])

    def test_check_9_bad_item(self) -> None:
        def build(root: Path) -> None:
            write(root, "review/Topics.md", "1. Hello\n")

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 9)
        self.assertIn("has the form", findings[0]["message"])

    def test_check_9_type_and_status(self) -> None:
        def build(root: Path) -> None:
            rel = "wiki-nodes/set-theory/named.md"
            paired(root, rel, "Named", "axiom", "ready", "lean/MkLib/Named.lean")
            write(root, "review/Topics.md", review_list([review_entry(rel, "Named", "definition", "drafted")]))

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 9)
        text = "\n".join(item["message"] for item in findings)
        self.assertIn("type label is 'Definition' but the node has type axiom", text)
        self.assertIn("ready is unchecked but ready is true on the node", text)

    def test_check_9_not_a_node(self) -> None:
        def build(root: Path) -> None:
            write(root, "notes/Essay.md", "Hello.\n")
            write(
                root,
                "review/Topics.md",
                "1. Axiom: [[../notes/Essay|Essay]]\n\t- [x] Drafted\n\t- [x] Ready\n\t- [ ] Reviewed\n\t- [ ] Published\n",
            )

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 9)
        self.assertIn("does not resolve to a wiki-node", findings[0]["message"])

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
            write(root, "review/Topics.md", "See $\\foo$.\n")

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 10)
        message = (
            "`\\foo` is neither a macro of data.json nor a standard command of the check; "
            "only the human adds notation"
        )
        self.assertEqual([item["message"] for item in findings], [message, message])
        self.assertEqual(
            [(item["path"], item["line"]) for item in findings],
            [
                ("review/Topics.md", 1),
                ("wiki-nodes/set-theory/foo.md", 15),
            ],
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
        self.assertEqual(row["drafted"], True)
        self.assertEqual(row["ready"], False)
        self.assertEqual(row["reviewed"], False)
        self.assertEqual(row["published"], False)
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
            write(root, "review/Topics.md", review_list([review_entry(rel, "Other", "axiom", "ready")]))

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
            write(root, "review/Topics.md", review_list([review_entry(rel, "Borrow", "axiom", "ready")]))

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
                    "Root [[/classes-and-sets|Classes and Sets]].",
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

    def test_review_text_not_first_alias(self) -> None:
        def build(root: Path) -> None:
            rel = "wiki-nodes/set-theory/named.md"
            paired(root, rel, "Named", "axiom", "ready", "lean/MkLib/Named.lean", extra_aliases=("other name",))
            write(root, "review/Topics.md", review_list([review_entry(rel, "other name", "axiom", "ready")]))

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 6)
        self.assertIn("not the first alias", findings[0]["message"])

    def test_check_6_article_rejected_in_node(self) -> None:
        def build(root: Path) -> None:
            body = "## _Statement_\n\nSee [[extensionality|the Extensionality]] and [[extensionality|An Extensionality]].\n"
            write(root, "wiki-nodes/set-theory/alpha.md", node_text("Alpha", "axiom", "drafted", [], body=body))
            write(root, "wiki-nodes/set-theory/extensionality.md", node_text("Extensionality", "axiom", "drafted", []))

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 6)
        self.assertEqual(len(findings), 2)
        self.assertTrue(all("not an alias" in item["message"] for item in findings))

    def test_check_6_article_rejected_in_review(self) -> None:
        def build(root: Path) -> None:
            rel = "wiki-nodes/set-theory/named.md"
            paired(root, rel, "Named", "axiom", "ready", "lean/MkLib/Named.lean")
            write(root, "review/Topics.md", review_list([review_entry(rel, "the Named", "axiom", "ready")]))

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 6)
        self.assertIn("not the first alias", findings[0]["message"])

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
            write(root, "review/Topics.md", f"See [[../wiki-nodes/set-theory/russells-paradox|{PARADOX}]].\n")

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 6)
        message = "wikilink path is not the shortest relative path; write [[russells-paradox|...]]"
        self.assertEqual([item["message"] for item in findings], [message, message])

    def test_no_link_to_opening_node(self) -> None:
        def build(root: Path) -> None:
            body = "## _Statement_\n\nSee [[../../classes-and-sets|Classes and Sets]] and ![[../../classes-and-sets]].\n"
            write(root, "wiki-nodes/set-theory/alpha.md", node_text("Alpha", "axiom", "drafted", [], body=body))

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 6)
        self.assertEqual(len(findings), 2)
        self.assertTrue(all(item["message"] == "no wiki-node links to the opening node; its words are not linked" for item in findings))

    def test_opening_in_review_when_not_ready(self) -> None:
        def build(root: Path) -> None:
            write(root, "review/Topics.md", review_list([review_entry(OPENING, "Classes and Sets", "opening", "drafted")]))

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 9)
        self.assertEqual(
            [item["message"] for item in findings],
            ["wiki-node with ready false appears in a review file"],
        )

    def test_opening_heads_review(self) -> None:
        def build(root: Path) -> None:
            write_opening(root, status="ready")
            write(
                root,
                "review/set-theory.md",
                review_list([review_entry(OPENING, "Classes and Sets", "opening", "ready")]),
            )

        findings, _inventory, _root = self.vault(build)
        self.assertEqual(findings, [])

    def test_opening_not_first(self) -> None:
        def build(root: Path) -> None:
            write_opening(root, status="ready")
            early = "wiki-nodes/set-theory/early.md"
            paired(root, early, "Early", "axiom", "ready", "lean/MkLib/Early.lean")
            write(
                root,
                "review/set-theory.md",
                review_list(
                    [
                        review_entry(early, "Early", "axiom", "ready"),
                        review_entry(OPENING, "Classes and Sets", "opening", "ready"),
                    ]
                ),
            )

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 9)
        self.assertEqual(
            [item["message"] for item in findings],
            ["the opening node is not the first item of review/set-theory.md"],
        )

    def test_opening_ready_missing_from_review(self) -> None:
        def build(root: Path) -> None:
            write_opening(root, status="ready")

        findings, _inventory, _root = self.vault(build)
        self.assert_only(findings, 9)
        self.assertEqual(
            [item["message"] for item in findings],
            ["wiki-node does not appear in any review file"],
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
        self.assert_correspondence(body, "a correspondence comment stands in ## _Statement_ or ## _Proof_")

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

    def test_setup_error(self) -> None:
        missing = Path(tempfile.gettempdir()) / "library-check-missing-root"
        code, _out, err = run_main(missing)
        self.assertEqual(code, 2)
        self.assertIn("setup error", err)


if __name__ == "__main__":
    unittest.main()
