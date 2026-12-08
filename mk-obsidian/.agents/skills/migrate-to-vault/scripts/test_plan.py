#!/usr/bin/env python3
"""Tests for the read-only migration planner."""

import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path


PLAN = Path(__file__).resolve().parent / "plan.py"
ENV = {**os.environ, "PYTHONDONTWRITEBYTECODE": "1"}
VAULT_ROOT = Path(__file__).resolve().parents[4]

ALL_IDS = [
    "S_ext",
    "S_schema",
    "S_russ",
    "S_late",
    "S_unpaired",
    "S_solo",
    "S_deep",
    "S_mid",
    "S_also",
    "S_dup1",
    "S_dup2",
    "S_foo1",
    "S_foo2",
]


def text(value, marks=None):
    node = {"type": "text", "text": value}
    if marks:
        node["marks"] = [{"type": mark} for mark in marks]
    return node


def paragraph(*nodes):
    return {"type": "paragraph", "content": list(nodes)}


def statement(name, kind, sid, modules, aliases=None, body=None):
    attrs = {"kind": kind, "id": sid}
    if aliases:
        attrs["aliases"] = aliases
    if modules:
        attrs["comments"] = [f"mklib:link lean=assets/lean/{rel}" for rel in modules]
    content = [{"type": "statementName", "content": [text(name)] if name else []}]
    content.extend(body or [paragraph(text(name or kind))])
    return {"type": "statement", "attrs": attrs, "content": content}


def lean_file(directory, rel, marker, imports=()):
    path = directory / "assets" / "lean" / rel
    path.parent.mkdir(parents=True, exist_ok=True)
    lines = ["/-", f"  {marker}", "-/"]
    if imports:
        lines.append("")
        lines.extend(f"import {name}" for name in imports)
    lines.append("")
    path.write_text("\n".join(lines), encoding="utf-8")


def page(directory, notebook, pid, title, blocks):
    folder = directory / notebook / pid
    folder.mkdir(parents=True, exist_ok=True)
    (folder / "meta.json").write_text(json.dumps({"title": title}), encoding="utf-8")
    body = {"version": 1, "doc": {"type": "doc", "content": blocks}}
    (folder / "body.json").write_text(json.dumps(body), encoding="utf-8")


class PlanTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.tmp.cleanup)
        root = Path(cls.tmp.name)
        cls.source = root / "source"
        cls.vault = root / "vault"
        cls.vault.mkdir()
        cls.source.mkdir()
        cls._build_source()
        cls._write_ledger(cls.vault, ["S_schema"])
        cls._write_notation()
        cls.config = root / "config.json"
        cls.config.write_text(
            json.dumps(
                {
                    "sourceWorkspace": str(cls.source),
                    "sourceTex": str(cls.source / "skel.tex"),
                    "labelMap": str(cls.source / "labels.json"),
                    "ledger": "migration-ledger.json",
                    "notebooks": {
                        "NB": {
                            "subject": "set-theory",
                            "review": "review/set-theory.md",
                        }
                    },
                    "theoryKinds": [
                        "axiom",
                        "definition",
                        "theorem",
                        "lemma",
                        "corollary",
                    ],
                    "typeOfKind": {
                        "axiom": "axiom",
                        "definition": "definition",
                        "theorem": "theorem",
                        "lemma": "theorem",
                        "corollary": "theorem",
                    },
                }
            ),
            encoding="utf-8",
        )

    @classmethod
    def _write_ledger(cls, vault, ids):
        units = [
            {
                "node": f"wiki-nodes/set-theory/{sid}.md"
                if sid != "S_schema"
                else "wiki-nodes/set-theory/schema-of-class-comprehension.md",
                "source": {"statement": sid},
                "modules": [],
            }
            for sid in ids
        ]
        (vault / "migration-ledger.json").write_text(
            json.dumps({"units": units}), encoding="utf-8"
        )

    @classmethod
    def _write_notation(cls):
        spec_dir = cls.vault / ".agents" / "skills" / "library-check" / "config"
        spec_dir.mkdir(parents=True)
        spec = {
            "notation": {
                "macrosFile": ".obsidian/plugins/latex-macros-preamble/data.json",
                "environments": ["aligned", "array", "cases"],
                "standardCommands": ["forall", "in", "begin", "end", "left", "right"],
            }
        }
        (spec_dir / "spec.json").write_text(json.dumps(spec), encoding="utf-8")
        data_dir = cls.vault / ".obsidian" / "plugins" / "latex-macros-preamble"
        data_dir.mkdir(parents=True)
        data = {
            "macros": [
                {"name": "Tuple", "definition": "\\left\\langle #1 \\right\\rangle"},
                {"name": "Classpair", "definition": "\\langle\\!\\langle #1 \\rangle\\!\\rangle"},
                {"name": "Power", "definition": "\\mathcal{P}(#1)"},
                {"name": "MK", "definition": "\\mathrm{ MK }"},
            ]
        }
        (data_dir / "data.json").write_text(json.dumps(data), encoding="utf-8")

    @classmethod
    def _build_source(cls):
        src = cls.source
        nb = src / "NB"
        nb.mkdir()
        (nb / "notebook.json").write_text(
            json.dumps({"title": "Test Book"}), encoding="utf-8"
        )
        sidebar = {
            "version": 1,
            "items": [
                {
                    "id": "CH",
                    "children": [
                        {"id": "SA", "children": [{"id": "DEEP", "children": []}]},
                        {"id": "SB", "children": []},
                    ],
                }
            ],
        }
        (nb / "sidebar.json").write_text(json.dumps(sidebar), encoding="utf-8")

        ext_body = [
            paragraph(
                text("Let a "),
                text("class", ["italic"]),
                text(" "),
                text("note", ["bold"]),
                text(" satisfy "),
                {"type": "inlineMath", "attrs": {"latex": "x \\in Y"}},
                text("."),
            ),
            {"type": "blockMath", "attrs": {"latex": "X = Y"}},
            {"type": "blockMath", "attrs": {"latex": "\\forall x \\, \\in X"}},
            {"type": "blockMath", "attrs": {"latex": "\\begin{aligned}a\\end{aligned}"}},
            {"type": "blockMath", "attrs": {"latex": "\\mathbb{N}"}},
            {"type": "blockMath", "attrs": {"latex": "\\mathbb{N}"}},
            {"type": "blockMath", "attrs": {"latex": "\\newcommand{\\Foo}{1}"}},
            {"type": "blockMath", "attrs": {"latex": "\\begin{matrix}"}},
            {
                "type": "bulletList",
                "content": [
                    {"type": "listItem", "content": [paragraph(text("item one"))]},
                    {"type": "listItem", "content": [paragraph(text("item two"))]},
                ],
            },
            {
                "type": "orderedList",
                "attrs": {"start": 1},
                "content": [
                    {"type": "listItem", "content": [paragraph(text("first"))]},
                    {"type": "listItem", "content": [paragraph(text("second"))]},
                ],
            },
        ]
        russ_body = [
            paragraph(
                text("Apply "),
                {"type": "statementRef", "attrs": {"target": "S_schema", "form": "full"}},
                text(" and "),
                {"type": "statementRef", "attrs": {"target": "S_ext", "form": "number"}},
                text("."),
            )
        ]
        sa_blocks = [
            paragraph(
                text("Opening words about classes."),
                {"type": "inlineMath", "attrs": {"latex": "\\badcmd"}},
            ),
            statement(
                "Extensionality",
                "axiom",
                "S_ext",
                ["MkLib/Ext.lean"],
                ["extensionality"],
                ext_body,
            ),
            paragraph(text("Between extensionality and the schema.")),
            statement(
                "Schema of Class-Comprehension",
                "axiom",
                "S_schema",
                ["MkLib/Schema.lean"],
                ["schema of class comprehension"],
                [paragraph(text("schema body"))],
            ),
            paragraph(text("before russ exposition")),
            statement(
                "Russell\u2019s Paradox",
                "lemma",
                "S_russ",
                ["MkLib/Russ.lean"],
                ["Russell class is not a set"],
                russ_body,
            ),
            {
                "type": "environment",
                "attrs": {"kind": "proof"},
                "content": [
                    {"type": "environmentHead", "content": []},
                    paragraph(text("page proof words")),
                    {"type": "blockMath", "attrs": {"latex": "\\mathcal{P}"}},
                    {"type": "blockMath", "attrs": {"latex": "\\mathcal{A}"}},
                    {"type": "blockMath", "attrs": {"latex": "\\mathrm{id}"}},
                    {"type": "blockMath", "attrs": {"latex": "\\mathrm{ MK }"}},
                ],
            },
            statement(
                "A page remark",
                "remark",
                "S_rem",
                [],
                None,
                [
                    paragraph(
                        text("remark body "),
                        {"type": "inlineMath", "attrs": {"latex": "\\mathrm{rank}"}},
                    )
                ],
            ),
            paragraph(
                text("after russ exposition"),
                {"type": "hardBreak"},
                text("line two "),
                {"type": "footnote", "attrs": {"text": "see"}},
                text("."),
            ),
            {"type": "blockMath", "attrs": {"latex": "\\langle"}},
            statement(
                "Late Result",
                "theorem",
                "S_late",
                ["MkLib/Late.lean"],
                ["late alias"],
            ),
            statement("Lonely Theorem", "theorem", "S_unpaired", []),
            statement(
                "Solo",
                "theorem",
                "S_solo",
                ["MkLib/Solo.lean"],
                ["Zorn\u2019s Lemma"],
            ),
        ]
        page(src, "NB", "CH", "Book Chapter", [paragraph(text("chapter opening"))])
        page(src, "NB", "SA", "Classes and Membership", sa_blocks)
        page(
            src,
            "NB",
            "DEEP",
            "Deep Page",
            [statement("Deep Statement", "theorem", "S_deep", ["MkLib/Deep.lean"])],
        )
        page(
            src,
            "NB",
            "SB",
            "Other Section",
            [
                statement("Middle", "lemma", "S_mid", ["MkLib/Mid.lean"]),
                statement("Also", "theorem", "S_also", ["MkLib/Also.lean"]),
                statement("Duplicate", "theorem", "S_dup1", ["MkLib/Dup1.lean"]),
                statement("Duplicate", "theorem", "S_dup2", ["MkLib/Dup2.lean"]),
                statement("Foo One", "theorem", "S_foo1", ["MkLib/A/Foo.lean"]),
                statement("Foo Two", "theorem", "S_foo2", ["MkLib/B/Foo.lean"]),
            ],
        )
        ghost = src / "GHOST" / "P1"
        ghost.mkdir(parents=True)
        (src / "GHOST" / "notebook.json").write_text(
            json.dumps({"title": "Ghost Book"}), encoding="utf-8"
        )
        (src / "GHOST" / "sidebar.json").write_text(
            json.dumps({"version": 1, "items": [{"id": "P1", "children": []}]}),
            encoding="utf-8",
        )
        page(src, "GHOST", "P1", "Ghost Page", [statement("Ghost", "theorem", "S_ghost", [])])

        lean = src / "assets" / "lean"
        lean_file(src, "MkLib/Prim.lean", "mklib:link workspace")
        lean_file(src, "MkLib/Mem.lean", "mklib:link workspace", ["MkLib.Prim"])
        lean_file(src, "MkLib/Ext.lean", "mklib:link node=NB/S_ext", ["MkLib.Mem"])
        lean_file(src, "MkLib/Schema.lean", "mklib:link node=NB/S_schema", ["MkLib.Mem"])
        lean_file(src, "MkLib/Russ.lean", "mklib:link node=NB/S_russ", ["MkLib.Schema"])
        lean_file(
            src,
            "MkLib/Comp.lean",
            "mklib:companion of=assets/lean/MkLib/Mid.lean",
            ["MkLib.Mid"],
        )
        lean_file(src, "MkLib/Mid.lean", "mklib:link node=NB/S_mid")
        lean_file(src, "MkLib/Late.lean", "mklib:link node=NB/S_late", ["MkLib.Comp"])
        lean_file(src, "MkLib/Solo.lean", "mklib:link node=NB/S_solo")
        lean_file(src, "MkLib/Also.lean", "mklib:link node=NB/S_also")
        lean_file(src, "MkLib/Dup1.lean", "mklib:link node=NB/S_dup1")
        lean_file(src, "MkLib/Dup2.lean", "mklib:link node=NB/S_dup2")
        lean_file(src, "MkLib/Deep.lean", "mklib:link node=NB/S_deep")
        lean_file(src, "MkLib/A/Foo.lean", "mklib:link node=NB/S_foo1")
        lean_file(src, "MkLib/B/Foo.lean", "mklib:link node=NB/S_foo2")
        # The barrel sits beside MkLib/ and must not be indexed.
        (lean / "MkLib.lean").write_text("/-\n  barrel\n-/\n\nimport MkLib.Prim\n", encoding="utf-8")

        (src / "skel.tex").write_text(
            r"""
\documentclass{article}
\begin{document}
\begin{axiom}[{Extensionality}]
\label{axiom: extensionality}
If two classes agree, they are equal.
\end{axiom}
\begin{axiom}[{Schema of Class-Comprehension}]
\label{axiom: schema}
Schema body in tex.
\end{axiom}
\begin{lemma}[{Russell's Paradox}]
\label{lemma: russell}
Let R be the class.
\begin{proof}
The proof text.
\end{proof}
\end{lemma}
\begin{remark}
\label{remark: after russell}
A remark in tex.
\end{remark}
\begin{notation}
\label{notation: class builder}
Notation text.
\end{notation}
\begin{theorem}
\label{theorem: late}
Late.
\end{theorem}
\end{document}
""",
            encoding="utf-8",
        )
        labels = {
            "labels": {
                "axiom: extensionality": {
                    "notebook": "NB",
                    "statement": "S_ext",
                    "status": "migrated",
                },
                "axiom: schema": {
                    "notebook": "NB",
                    "statement": "S_schema",
                    "status": "migrated",
                },
                "lemma: russell": {
                    "notebook": "NB",
                    "statement": "S_russ",
                    "status": "source",
                },
                "theorem: late": {
                    "notebook": "NB",
                    "statement": "S_late",
                    "status": "source",
                },
                "lemma: zorn helper": {
                    "notebook": "NB",
                    "statement": "S_deep",
                    "status": "source",
                },
            }
        }
        (src / "labels.json").write_text(json.dumps(labels), encoding="utf-8")

    def run_plan(self, args, vault=None, config=None, json_out=False):
        cmd = [sys.executable, str(PLAN), *args, "--config", str(config or self.config)]
        cmd.extend(["--vault", str(vault or self.vault)])
        if json_out:
            cmd.append("--json")
        return subprocess.run(cmd, capture_output=True, text=True, env=ENV)

    def plan(self, *targets, vault=None):
        proc = self.run_plan(["plan", *targets], vault=vault, json_out=True)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        return json.loads(proc.stdout)

    def ids(self, data):
        return [unit.get("id") for unit in data["units"] if unit["role"] == "statement"]

    def test_default_vault_root(self):
        proc = subprocess.run(
            [sys.executable, "-c", "import plan; print(plan.default_vault())"],
            cwd=PLAN.parent,
            capture_output=True,
            text=True,
            env=ENV,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertEqual(Path(proc.stdout.strip()), VAULT_ROOT)

    def test_outline_counts(self):
        proc = self.run_plan(["--json", "outline"])
        self.assertEqual(proc.returncode, 0, proc.stderr)
        data = json.loads(proc.stdout)
        notebook = data["notebooks"][0]
        self.assertEqual(notebook["id"], "NB")
        self.assertEqual(notebook["title"], "Test Book")
        chapter = notebook["chapters"][0]
        self.assertEqual(chapter["id"], "CH")
        self.assertEqual(chapter["theory"], 0)
        self.assertEqual([section["id"] for section in chapter["sections"]], ["SA", "SB"])
        by_id = {section["id"]: section for section in chapter["sections"]}
        self.assertEqual(by_id["SA"]["theory"], 7)
        self.assertEqual(by_id["SA"]["migrated"], 1)
        self.assertEqual(by_id["SA"]["unpaired"], 1)
        self.assertEqual(by_id["SB"]["theory"], 6)
        self.assertEqual(by_id["SB"]["migrated"], 0)
        self.assertEqual(by_id["SB"]["unpaired"], 0)
        text = self.run_plan(["outline"])
        self.assertIn("title: Classes and Membership", text.stdout)
        self.assertNotIn("GHOST", text.stdout)
        self.assertNotIn("DEEP", text.stdout)

    def test_target_kinds(self):
        by_id = self.plan("S_ext")
        self.assertIn("S_ext", self.ids(by_id))
        by_label = self.plan("LEMMA: RUSSELL")
        self.assertEqual(self.ids(by_label), ["S_russ"])
        for target in (
            "lean/MkLib/Mid.lean",
            "assets/lean/MkLib/Mid.lean",
            "MkLib/Mid.lean",
            "MkLib/Mid",
            "MkLib.Mid",
            "Mid",
            "mid.lean",
        ):
            data = self.plan(target)
            self.assertEqual(self.ids(data), ["S_mid"])
        dotted = self.plan("mklib.a.foo")
        self.assertEqual(self.ids(dotted), ["S_foo1"])
        path = self.plan("lean/MkLib/B/Foo.lean")
        self.assertEqual(self.ids(path), ["S_foo2"])
        by_name = self.plan("  Russell's Paradox  ")
        self.assertEqual(self.ids(by_name), ["S_russ"])
        by_alias = self.plan("RUSSELL CLASS IS NOT A SET")
        self.assertEqual(self.ids(by_alias), ["S_russ"])
        by_alias_late = self.plan("late alias")
        self.assertEqual(self.ids(by_alias_late)[-1], "S_late")
        chapter = self.plan("book chapter")
        self.assertIn("S_also", self.ids(chapter))
        self.assertIn("S_deep", self.ids(chapter))
        self.assertNotIn("S_schema", self.ids(chapter))
        section = self.plan("Other Section")
        self.assertEqual(
            set(self.ids(section)),
            {"S_mid", "S_also", "S_dup1", "S_dup2", "S_foo1", "S_foo2"},
        )
        self.assertNotIn("S_ext", self.ids(section))
        deep = self.plan("Deep Page")
        self.assertEqual(self.ids(deep), ["S_deep"])
        self.assertEqual(deep["units"][0]["section"]["id"], "SA")
        self.assertEqual(deep["units"][0]["page"], "DEEP")
        by_page_id = self.plan("SA")
        self.assertIn("S_deep", self.ids(by_page_id))
        self.assertIn("S_mid", self.ids(by_page_id))
        self.assertNotIn("S_also", self.ids(by_page_id))

    def test_label_status_is_not_migration(self):
        data = self.plan("axiom: extensionality")
        self.assertIn("S_ext", self.ids(data))

    def test_ambiguity_and_errors(self):
        ambiguous = self.run_plan(["plan", "Duplicate"])
        self.assertEqual(ambiguous.returncode, 2)
        self.assertEqual(ambiguous.stdout, "")
        self.assertIn("S_dup1", ambiguous.stderr)
        self.assertIn("S_dup2", ambiguous.stderr)
        stems = self.run_plan(["plan", "Foo"])
        self.assertEqual(stems.returncode, 2)
        self.assertIn("S_foo1", stems.stderr)
        self.assertIn("S_foo2", stems.stderr)
        missing = self.run_plan(["plan", "Ghost"])
        self.assertEqual(missing.returncode, 2)
        self.assertIn("cannot resolve target: Ghost", missing.stderr)
        unpaired_module = self.run_plan(["plan", "Prim"])
        self.assertEqual(unpaired_module.returncode, 2)
        self.assertIn("not paired with a statement", unpaired_module.stderr)
        bad = self.run_plan(["outline"], config=self.source / "missing-config.json")
        self.assertEqual(bad.returncode, 2)
        self.assertIn("config not found", bad.stderr)

    def test_dependency_order_and_tie_break(self):
        late = self.plan("Late Result")
        self.assertEqual(self.ids(late), ["S_mid", "S_late"])
        self.assertEqual(late["units"][0]["reason"], "dependency of S_late")
        self.assertEqual(late["units"][1]["reason"], "target")
        self.assertEqual(late["units"][1]["depends"], ["S_mid"])
        self.assertEqual(
            [unit["role"] for unit in late["units"]],
            ["statement", "statement"],
        )
        self.assertEqual(
            late["units"][1]["modules"],
            [{"from": "assets/lean/MkLib/Late.lean", "to": "lean/MkLib/Late.lean"}],
        )
        tied = self.plan("S_also", "S_solo")
        self.assertEqual(self.ids(tied), ["S_solo", "S_also"])
        section = self.plan("Classes and Membership")
        positions = {unit["id"]: unit["position"] for unit in section["units"] if "id" in unit}
        self.assertLess(positions["S_mid"], positions["S_late"])
        self.assertLess(positions["S_ext"], positions["S_russ"])
        self.assertNotIn("S_schema", positions)
        self.assertNotIn("S_also", positions)
        unpaired = next(unit for unit in section["units"] if unit.get("id") == "S_unpaired")
        self.assertTrue(unpaired["unpaired"])
        self.assertEqual(unpaired["modules"], [])
        ext = next(unit for unit in section["units"] if unit.get("id") == "S_ext")
        mem = next(unit for unit in section["units"] if unit.get("source", "").endswith("Mem.lean"))
        prim = next(unit for unit in section["units"] if unit.get("source", "").endswith("Prim.lean"))
        self.assertLess(prim["position"], mem["position"])
        self.assertLess(mem["position"], ext["position"])

    def test_migrated_units_and_vault_modules(self):
        russ = self.plan("Russell's Paradox")
        self.assertEqual(
            [unit["role"] for unit in russ["units"]],
            ["vault-module", "vault-module", "statement"],
        )
        self.assertEqual(russ["units"][0]["source"], "assets/lean/MkLib/Prim.lean")
        self.assertEqual(russ["units"][1]["source"], "assets/lean/MkLib/Mem.lean")
        self.assertEqual(russ["units"][2]["id"], "S_russ")
        self.assertEqual(russ["units"][2]["kind"], "lemma")
        self.assertEqual(russ["units"][2]["type"], "theorem")
        self.assertEqual(russ["units"][2]["depends"], ["S_schema"])
        self.assertEqual(russ["units"][0]["reason"], "dependency of S_russ")
        schema = self.plan("S_schema")
        self.assertEqual([unit["role"] for unit in schema["units"]], ["vault-module", "vault-module"])
        self.assertTrue(all(unit["reason"] == "dependency of S_schema" for unit in schema["units"]))
        text = self.run_plan(["plan", "S_schema"])
        self.assertNotIn("nothing to migrate", text.stdout)
        present = Path(self.tmp.name) / "vault-present"
        shutil.copytree(self.vault, present)
        for rel in ("MkLib/Prim.lean", "MkLib/Mem.lean"):
            path = present / "lean" / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("-- present\n", encoding="utf-8")
        cleared = self.run_plan(["plan", "S_schema"], vault=present)
        self.assertEqual(cleared.returncode, 0, cleared.stderr)
        self.assertEqual(
            cleared.stdout.strip().splitlines()[0],
            "nothing to migrate for this target",
        )
        self.assertIn("notation gaps: none", cleared.stdout)
        payload = self.plan("S_schema", vault=present)
        self.assertEqual(payload["units"], [])
        self.assertEqual(payload["message"], "nothing to migrate for this target")
        self.assertEqual(payload["notationGaps"], [])

    def test_show_renders_neighbourhood(self):
        proc = self.run_plan(["show", "S_russ"], json_out=True)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        data = json.loads(proc.stdout)
        self.assertEqual(data["page"], "NB/SA")
        self.assertEqual(data["chapter"]["title"], "Book Chapter")
        self.assertEqual(data["section"]["title"], "Classes and Membership")
        self.assertEqual(data["statement"]["kind"], "lemma")
        self.assertEqual(data["statement"]["type"], "theorem")
        markdown = data["statement"]["markdown"]
        self.assertIn(
            "[[REF S_schema | Schema of Class-Comprehension | "
            "wiki-nodes/set-theory/schema-of-class-comprehension.md]]",
            markdown,
        )
        self.assertIn("[[REF S_ext | Extensionality | NOT MIGRATED]]", markdown)
        self.assertIn("page proof words", data["proof"])
        self.assertIn("remark body", data["remarks"][0])
        self.assertIn("A page remark", data["remarks"][0])
        self.assertIn("before russ exposition", data["before"])
        self.assertNotIn("Opening words about classes.", data["before"])
        self.assertNotIn("Between extensionality", data["before"])
        self.assertIn("after russ exposition", data["after"])
        self.assertIn("line two [^see].", data["after"])
        self.assertNotIn("remark body", data["after"])
        self.assertEqual(data["tex"]["labels"], ["lemma: russell"])
        self.assertIn(r"\begin{lemma}", data["tex"]["environments"][0])
        self.assertIn("The proof text.", data["tex"]["environments"][0])
        following = "\n".join(data["tex"]["following"])
        self.assertIn(r"\begin{remark}", following)
        self.assertIn(r"\begin{notation}", following)
        self.assertNotIn(r"\begin{theorem}", following)
        self.assertIn("mklib:link node=NB/S_russ", data["lean"][0]["header"])
        ext = json.loads(self.run_plan(["show", "S_ext"], json_out=True).stdout)
        body = ext["statement"]["markdown"]
        self.assertIn("Let a _class_ **note** satisfy $x \\in Y$.", body)
        self.assertIn("$$\nX = Y\n$$", body)
        self.assertIn("- item one", body)
        self.assertIn("1. first", body)
        self.assertIn("Opening words about classes.", ext["before"])
        self.assertIn("Between extensionality and the schema.", ext["after"])
        self.assertEqual(ext["proof"], "")
        solo = self.run_plan(["show", "S_solo"])
        self.assertIn("no TeX label", solo.stdout)
        self.assertIn("## proof", solo.stdout)
        missing = self.run_plan(["show", "S_rem"])
        self.assertEqual(missing.returncode, 2)

    def test_remaining_totals(self):
        proc = self.run_plan(["remaining"])
        self.assertEqual(proc.returncode, 0, proc.stderr)
        lines = proc.stdout.splitlines()
        self.assertEqual(lines[-1], "remaining: 14")
        self.assertNotIn("nothing to migrate", lines)
        self.assertIn("paired: 5", proc.stdout)
        self.assertIn("unpaired: 1", proc.stdout)
        self.assertIn("missing: 2", proc.stdout)
        data = json.loads(self.run_plan(["remaining"], json_out=True).stdout)
        self.assertEqual(data["remaining"], 14)
        roles = [(group["role"], group.get("id"), group.get("paired"), group.get("unpaired")) for group in data["groups"]]
        self.assertEqual(roles[0], ("chapter", "CH", 0, 0))
        self.assertEqual(roles[1], ("section", "SA", 5, 1))
        self.assertEqual(roles[2], ("section", "SB", 6, 0))
        self.assertEqual(data["groups"][-1]["missing"], 2)
        clear = Path(self.tmp.name) / "vault-clear"
        clear.mkdir()
        self._write_ledger(clear, ALL_IDS)
        for rel in ("MkLib/Prim.lean", "MkLib/Mem.lean"):
            path = clear / "lean" / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("-- present\n", encoding="utf-8")
        done = self.run_plan(["remaining"], vault=clear)
        done_lines = done.stdout.splitlines()
        self.assertEqual(done_lines[-2], "nothing to migrate")
        self.assertEqual(done_lines[-1], "remaining: 0")
        payload = json.loads(self.run_plan(["remaining"], vault=clear, json_out=True).stdout)
        self.assertEqual(payload["remaining"], 0)
        self.assertEqual(payload["message"], "nothing to migrate")

    def test_notation_gaps(self):
        ext = self.plan("S_ext")
        tokens = [gap["token"] for gap in ext["notationGaps"]]
        self.assertEqual(tokens.count("\\mathbb{N}"), 1)
        mathbb = next(gap for gap in ext["notationGaps"] if gap["token"] == "\\mathbb{N}")
        self.assertEqual(mathbb["count"], 2)
        self.assertEqual(mathbb["statements"], ["S_ext"])
        self.assertEqual(mathbb["candidateMacros"], [])
        self.assertIn("\\newcommand{\\Foo}", tokens)
        self.assertIn("\\Foo", tokens)
        self.assertIn("\\begin{matrix}", tokens)
        self.assertNotIn("\\begin{aligned}", tokens)
        self.assertNotIn("\\in", tokens)
        self.assertNotIn("\\forall", tokens)
        self.assertNotIn("\\,", tokens)
        self.assertNotIn("\\badcmd", tokens)
        text = self.run_plan(["plan", "S_ext"])
        self.assertIn("notation gaps:", text.stdout)
        self.assertIn("\\mathbb{N}  count: 2  statements: S_ext  hint: no macro", text.stdout)
        russ = self.plan("S_russ")
        by_token = {gap["token"]: gap for gap in russ["notationGaps"]}
        self.assertEqual(by_token["\\mathcal{P}"]["candidateMacros"], ["Power"])
        self.assertEqual(by_token["\\mathcal{P}"]["statements"], ["S_russ"])
        self.assertEqual(by_token["\\mathcal{A}"]["candidateMacros"], [])
        self.assertEqual(by_token["\\mathrm{id}"]["candidateMacros"], [])
        self.assertEqual(by_token["\\mathrm{MK}"]["candidateMacros"], ["MK"])
        self.assertEqual(by_token["\\mathrm{rank}"]["candidateMacros"], [])
        self.assertEqual(by_token["\\langle"]["candidateMacros"], ["Tuple", "Classpair"])
        self.assertNotIn("\\badcmd", by_token)
        self.assertNotIn("\\mathbb{N}", by_token)
        shown = self.run_plan(["show", "S_russ"])
        self.assertIn("## notation", shown.stdout)
        self.assertIn("\\mathcal{P}", shown.stdout)
        self.assertIn("hint: Power", shown.stdout)
        self.assertIn("\\langle", shown.stdout)
        self.assertNotIn("\\badcmd", shown.stdout)
        solo = self.run_plan(["show", "S_solo"])
        self.assertIn("## notation\nnone", solo.stdout)

    def test_standard_command_covered_by_macro(self):
        sys.path.insert(0, str(PLAN.parent))
        try:
            import plan
        finally:
            sys.path.pop(0)
        rules = plan.NotationRules(
            {"Power"},
            {"mathcal", "mathrm", "in"},
            set(),
            {"mathcal": ["Power"]},
            {("mathcal", "P"): ["Power"]},
        )
        found = plan.gap_tokens("\\mathcal{P}(x) \\in \\mathcal{A} \\in \\mathrm{Min}", rules)
        self.assertEqual([shown for shown, _command, _arg in found], ["\\mathcal{P}", "\\mathrm{Min}"])

    def test_unresolved_suggestions(self):
        missing = self.run_plan(["plan", "Zorn"])
        self.assertEqual(missing.returncode, 2)
        self.assertEqual(missing.stdout, "")
        lines = [line for line in missing.stderr.splitlines() if line.startswith("  ")]
        self.assertLessEqual(len(lines), 10)
        self.assertEqual(
            lines,
            [
                "  statement S_solo Zorn\u2019s Lemma",
                "  statement S_deep lemma: zorn helper",
            ],
        )
        apostrophe = self.run_plan(["plan", "Zorn's"])
        self.assertEqual(apostrophe.returncode, 2)
        self.assertIn("statement S_solo Zorn\u2019s Lemma", apostrophe.stderr)
        self.assertNotIn("S_deep", apostrophe.stderr)
        chapter = self.run_plan(["plan", "Chapter"])
        self.assertEqual(chapter.returncode, 2)
        self.assertIn("chapter CH Book Chapter", chapter.stderr)


if __name__ == "__main__":
    unittest.main()
