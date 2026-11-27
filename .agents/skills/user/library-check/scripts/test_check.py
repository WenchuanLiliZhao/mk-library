#!/usr/bin/env python3
"""Build a temporary workspace and check its pages and Lean headers.\n\nRun from the workspace root:\n\n    python3 .agents/skills/user/library-check/scripts/test_check.py\n"""

from __future__ import annotations

import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

WS = Path(__file__).resolve().parents[5]
EDITOR = os.environ.get("PHERECLUS_EDITOR", "/Users/wenchuanzhao/Desktop/my-projects/submodules/phereclus/repo/editor")
FIX = CLEAN = NOMIG = SRC = SRC_CLEAN = None

failures: list[str] = []
rows: list[tuple[str, str, str]] = []


def expect(ok: bool, check: str, case: str, observed: str):
    rows.append((check, case, observed))
    if not ok:
        failures.append(f"{check} | {case} | {observed}")


def ident(prefix: str) -> str:
    if not re.fullmatch(r"[A-Za-z0-9_-]+", prefix) or prefix.endswith("0") or len(prefix) > 21:
        raise SystemExit(f"bad prefix {prefix}")
    return prefix + "0" * (21 - len(prefix))


def dump(path: Path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def text(value: str, marks=None):
    node = {"type": "text", "text": value}
    if marks:
        node["marks"] = marks
    return node


def para(*content, comments=None):
    node = {"type": "paragraph"}
    if content:
        node["content"] = list(content)
    if comments:
        node["attrs"] = {"comments": list(comments)}
    return node


def doc(*blocks):
    return {"version": 1, "doc": {"type": "doc", "content": list(blocks)}}


def statement(kind: str, sid: str, name: str, blocks, comments=None):
    attrs = {"kind": kind, "id": sid}
    if comments:
        attrs["comments"] = list(comments)
    head = {"type": "statementName"}
    if name:
        head["content"] = [text(name)]
    return {"type": "statement", "attrs": attrs, "content": [head, *blocks]}


def ref(target: str, form: str = "full"):
    return {"type": "statementRef", "attrs": {"target": target, "form": form}}


def meta(title: str, brief: str = "", deck=""):
    return {
        "title": title,
        "aliases": [],
        "brief": brief,
        "deck": deck,
        "created": "2026-11-26T00:00:00.000Z",
        "updated": "2026-11-26T00:00:00.000Z",
    }


def notebook(title: str):
    return {
        "title": title,
        "created": "2026-11-26T00:00:00.000Z",
        "updated": "2026-11-26T00:00:00.000Z",
        "style": "mathematics",
        "numbering": {
            "enabled": False,
            "mainFrom": None,
            "appendixFrom": None,
            "backFrom": None,
            "join": ".",
            "main": [],
            "appendix": [],
            "unnumbered": [],
        },
        "statements": {},
        "notation": {"words": {}, "environments": [], "forms": [], "macros": [], "lists": {"enumerate": []}},
    }


FIDELITY = {}


def manuscript_text():
    lines = []

    def add(line=""):
        lines.append(line)
        return len(lines)

    add("\\part{Fixture}")
    add("\\chapter{Chapter}")
    fidelity = add("\\section{Fidelity}")
    add("\\label{section: fidelity}")
    for path in ("lean/MkTex/Primitives.lean", "lean/MkTex/IsElement.lean", "lean/MkTex/MemImpliesIsElement.lean"):
        add(f"% mk-tex:link lean={path}")
    add("\\begin{para}")
    add("Hello.")
    add("\\end{para}")
    add("% mk-tex:link lean=lean/MkTex/FidGood.lean")
    axiom = add("\\begin{axiom}[Extensionality]")
    add("\\label{axiom: fidelity}")
    add("Two classes.")
    add("\\end{axiom}")
    add("\\begin{lemma}")
    add("\\label{lemma: fidelity proof}")
    add("Claim.")
    proof = add("\\begin{proof}")
    add("Because.\\qedstep")
    add("\\end{proof}")
    add("\\end{lemma}")
    add("% mk-tex:example-verification")
    add("% ---")
    add("% status: verified")
    add("% lean: lean/MkTex/Verifications/Ex.lean")
    add("% ---")
    add("\\begin{example}[Sample]")
    add("\\label{example: fidelity}")
    add("An example.")
    add("\\end{example}")
    add("\\begin{para}[A title]")
    add("Text.")
    add("\\end{para}")
    add("See \\ref{axiom: fidelity}.")
    add("$$")
    add("x = y")
    add("$$")
    add("\\footnote{A note.}")
    broken = add("\\section{Broken}")
    add("\\label{section: broken}")
    stray = add("% mk-tex:link lean=lean/MkTex/NotANode.lean")
    add("\\begin{para}")
    add("Nope.")
    add("\\end{para}")
    add("% mk-tex:link lean=lean/MkTex/FidBad.lean")
    add("% mk-tex:link lean=lean/MkTex/FidOther.lean")
    theorem = add("\\begin{theorem}[Right Name]")
    add("\\label{theorem: broken}")
    add("Text.")
    bad_proof = add("\\begin{proof}")
    add("Step.\\qedstep\\qedstep")
    add("\\end{proof}")
    add("\\end{theorem}")
    add("\\begin{axiom}[Extra]")
    add("\\label{axiom: broken extra}")
    add("\\end{axiom}")
    add("\\begin{note}")
    add("\\label{note: broken missing}")
    add("Absent from the page.")
    add("\\end{note}")
    add("$$")
    add("a")
    add("$$")
    add("$$")
    add("b")
    add("$$")
    add("\\ref{theorem: broken}")
    add("\\ref{axiom: broken extra}")
    add("\\begin{para}[One]")
    add("\\end{para}")
    add("\\begin{para}[Two]")
    add("\\end{para}")
    add("\\footnote{a}\\footnote{b}")
    reorder = add("\\section{Reorder}")
    add("\\label{section: reorder}")
    add("\\begin{axiom}[Alpha]")
    add("\\label{axiom: reorder alpha}")
    add("\\end{axiom}")
    add("\\begin{lemma}[Beta]")
    add("\\label{lemma: reorder beta}")
    add("\\end{lemma}")
    comments = add("\\section{Comments}")
    add("\\label{section: comments}")
    add("% mk-tex:link lean=lean/MkTex/FidComment.lean")
    add("% mk-tex:link lean=lean/MkTex/FidNested.lean")
    add("\\begin{axiom}[Commented]")
    add("\\label{axiom: comments}")
    add("A comment may change.")
    add("\\end{axiom}")
    marks = {
        "fidelity": fidelity,
        "axiom": axiom,
        "proof": proof,
        "broken": broken,
        "stray": stray,
        "theorem": theorem,
        "bad_proof": bad_proof,
        "reorder": reorder,
        "comments": comments,
    }
    return "\n".join(lines) + "\n", marks


def lean_header(marker_lines, prose=None):
    lines = [f"  {line}" for line in marker_lines]
    if prose:
        lines.append(f"  {prose}")
    return "/-\n" + "\n".join(lines) + "\n-/\nimport MkLib.Placeholder\n"


def write_page(root: Path, nb: str, page: str, title: str, body, brief="", deck=""):
    base = root / nb / page
    dump(base / "meta.json", meta(title, brief, deck))
    dump(base / "body.json", body)


def git_commit(repo: Path) -> str:
    env = os.environ.copy()
    env.update(
        {
            "GIT_AUTHOR_NAME": "Fixture",
            "GIT_AUTHOR_EMAIL": "fixture@example.com",
            "GIT_COMMITTER_NAME": "Fixture",
            "GIT_COMMITTER_EMAIL": "fixture@example.com",
        }
    )
    subprocess.run(["git", "-C", str(repo), "init", "-b", "main"], check=True, capture_output=True, text=True)
    subprocess.run(["git", "-C", str(repo), "add", "."], check=True, capture_output=True, text=True)
    subprocess.run(["git", "-C", str(repo), "commit", "-m", "fixture"], check=True, capture_output=True, text=True, env=env)
    return subprocess.check_output(["git", "-C", str(repo), "rev-parse", "HEAD"], text=True).strip()


def run(cmd, cwd, editor: bool):
    env = os.environ.copy()
    if editor:
        env["PHERECLUS_EDITOR"] = EDITOR
    else:
        env.pop("PHERECLUS_EDITOR", None)
    return subprocess.run(cmd, cwd=str(cwd), env=env, capture_output=True, text=True)


def findings_of(proc):
    try:
        payload = json.loads(proc.stdout)
    except json.JSONDecodeError as exc:
        return None, f"invalid JSON ({exc}): {proc.stdout[:400]} stderr={proc.stderr[:400]}"
    if not isinstance(payload, dict) or not isinstance(payload.get("findings"), list):
        return None, "JSON has no findings list"
    return payload, None


def hit(findings, check, token, severity=None):
    found = []
    for finding in findings:
        if finding["check"] != check:
            continue
        blob = f"{finding['file']} {finding['where']} {finding['message']}"
        if token not in blob:
            continue
        if severity is not None and finding["severity"] != severity:
            continue
        found.append(finding)
    return found


def build_ids():
    prefixes = [
        "NbFixture", "NbBadSide", "NbOther",
        "PgGood", "PgChild", "PgTypo", "PgExample", "PgLink", "PgMal", "PgRefs", "PgDup", "PgOther",
        "PgSchema", "PgBadJson", "PgVersion", "PgNoMeta", "PgUnlisted", "PgNotReal",
        "StGood", "StUnpaired", "StNoBack", "StPoints", "StNoFile", "StDup", "StWrong",
        "StExOk", "StExOos", "StExBad", "StOosBad", "StExThm", "StMissRef", "StReserved", "StOther",
        "StWas", "StLean", "StHash", "StMissMod", "StDiffer", "StStale",         "StGone", "StStill",
        "StListed",
        "PgFidelity", "PgBroken", "PgReorder", "PgComments",
        "StFidAx", "StFidLem", "StFidEx", "StBrThm", "StBrExtra", "StBrAx", "StReAlpha", "StReBeta", "StCom",
    ]
    ids = {name: ident(name) for name in prefixes}
    values = list(ids.values())
    if len(values) != len(set(values)):
        raise SystemExit("id collision")
    return ids


def copy_agents(dest: Path):
    if dest.exists():
        shutil.rmtree(dest)
    dest.mkdir(parents=True)
    shutil.copytree(WS / ".agents", dest / ".agents")
    shutil.copy(WS / "settings.json", dest / "settings.json")


def build_full(ids):
    copy_agents(FIX)
    nb = ids["NbFixture"]
    dump(FIX / nb / "notebook.json", notebook("Morse--Kelley Fixture"))
    dump(FIX / nb / "intro.json", doc(para(text("The introduction."), ref(ids["StGood"]))))
    items = []

    def add_page(key, title, body, brief="", deck="", parent=None):
        write_page(FIX, nb, ids[key], title, body, brief, deck)
        entry = {"id": ids[key], "children": []}
        if parent is None:
            items.append(entry)
        else:
            parent["children"].append(entry)
        return entry

    good_link = "assets/lean/MkLib/Good.lean"
    good = add_page(
        "PgGood",
        "Extensionality",
        doc(
            statement(
                "axiom",
                ids["StGood"],
                "Extensionality",
                [para(text("Two classes with the same members are equal."))],
                comments=["A human note with $ and \\emph.", f"mklib:link lean={good_link}"],
            ),
            statement("theorem", ids["StUnpaired"], "Unpaired", [para(text("This node has no module."))]),
            statement("theorem", ids["StNoBack"], "No back link", [para(text("The module does not link back."))]),
            statement(
                "theorem",
                ids["StPoints"],
                "Points away",
                [para(text("This comment names another nodes module."))],
                comments=[f"mklib:link lean={good_link}"],
            ),
            statement(
                "theorem",
                ids["StNoFile"],
                "Missing file",
                [para(text("The path is absent."))],
                comments=["mklib:link lean=assets/lean/MkLib/NoSuch.lean"],
            ),
            statement("theorem", "", "", [para(text("The id is empty."))]),
        ),
    )
    add_page(
        "PgChild",
        "Child",
        doc(
            statement("lemma", ids["StDup"], "First copy", [para(text("The first copy of a duplicated id."))]),
            statement(
                "axiom",
                ids["StWas"],
                "Was pending",
                [para(text("The section is migrated and the header is still pending."))],
                comments=["mklib:link lean=assets/lean/MkLib/WasPending.lean"],
            ),
            statement(
                "theorem",
                ids["StLean"],
                "Lean diff",
                [para(text("The live link is not the ledger module."))],
                comments=["mklib:link lean=assets/lean/MkLib/RecLive.lean"],
            ),
            statement(
                "theorem",
                ids["StHash"],
                "Hash",
                [para(text("The source file changed after migration."))],
                comments=["mklib:link lean=assets/lean/MkLib/RecHash.lean"],
            ),
            statement(
                "theorem",
                ids["StMissMod"],
                "Missing module",
                [para(text("The ledger path is not on disk."))],
                comments=["mklib:link lean=assets/lean/MkLib/RecMissing.lean"],
            ),
            statement(
                "theorem",
                ids["StDiffer"],
                "Differ",
                [para(text("The header kind is not the ledger marker."))],
                comments=["mklib:link lean=assets/lean/MkLib/RecDiffer.lean"],
            ),
            statement("axiom", ids["StStale"], "Stale reserved", [para(text("The ledger still says reserved."))]),
        ),
        parent=good,
    )
    deck = {"type": "paragraph", "content": [text("Deck's apostrophe")]}
    add_page(
        "PgTypo",
        'Quoted "title"',
        doc(
            para(text('DQUOTE straight " quote')),
            para(text("BTICK grave ` accent")),
            para(text("TQ before '' after")),
            para(text("DASH en -- dash")),
            para(text("TILDE tilde ~ mark")),
            para(text("DOLLAR dollar $ sign")),
            para(text("CMD command \\emph here")),
            para(text("APOS Kelley's book")),
            statement("remark", ids["StListed"] + "x", "NAMEQUOTE \" name", [para(text("A named remark."))])
            if False
            else statement("remark", ident("StName"), "NAMEQUOTE \" name", [para(text("A named remark."))]),
            {
                "type": "environment",
                "attrs": {"kind": "proof"},
                "content": [
                    {"type": "environmentHead", "content": [text("HEADDASH -- here")]},
                    para(text("The proof ends.")),
                ],
            },
            para(text("See the note."), {"type": "footnote", "attrs": {"text": 'FOOT " quote'}}),
            para(text("CODEMARKER", marks=[{"type": "code"}]), text(" after code.")),
            {"type": "codeBlock", "content": [text("CODEBLOCKMARKER $ \\emph")]},
            para(text("A formula "), {"type": "inlineMath", "attrs": {"latex": "LATEXMARKER \\emph"}}),
            para(text("Clean prose beside a note."), comments=["human note HUMANNOTEMARKER $ \\emph"]),
        ),
        brief="see \\ref{later}",
        deck=deck,
    )
    # The remark id above used ident("StName"), which is not in the collision set with build_ids
    # if StName doesn't end with 0. ident("StName") is unique relative to StListed. Check later.
    add_page(
        "PgExample",
        "Examples",
        doc(
            statement(
                "example",
                ids["StExOk"],
                "Verified",
                [para(text("This example is checked."))],
                comments=["mklib:example-verification status=verified lean=assets/lean/MkLib/ExampleVer.lean"],
            ),
            statement(
                "example",
                ids["StExOos"],
                "Out of scope",
                [para(text("This example is not checked."))],
                comments=["mklib:example-verification status=out-of-scope reason=Needs a representation that is not enacted."],
            ),
            statement(
                "example",
                ids["StExBad"],
                "Wrong module",
                [para(text("This verification points at the wrong header."))],
                comments=[f"mklib:example-verification status=verified lean={good_link}"],
            ),
            statement(
                "example",
                ids["StOosBad"],
                "Empty reason",
                [para(text("The reason is empty."))],
                comments=["mklib:example-verification status=out-of-scope reason="],
            ),
            statement(
                "theorem",
                ids["StExThm"],
                "Wrong host",
                [para(text("A theorem cannot carry example verification."))],
                comments=["mklib:example-verification status=verified lean=assets/lean/MkLib/ExampleVer.lean"],
            ),
        ),
    )
    add_page(
        "PgLink",
        "Primitives",
        doc(
            para(text("A paragraph must not carry a link."), comments=["mklib:link lean=assets/lean/MkLib/Good.lean"]),
            para(text("A workspace module is not linked here."), comments=["mklib:link lean=assets/lean/MkLib/Primitives.lean"]),
        ),
    )
    add_page(
        "PgMal",
        "Malformed",
        doc(
            statement(
                "remark",
                ids["StWrong"],
                "Not a theory node",
                [para(text("A remark is not paired."))],
                comments=["mklib:link lean=assets/lean/MkLib/WrongKind.lean"],
            ),
            statement("remark", "short", "Bad id", [para(text("The id is too short."))]),
            para(text("Bad marker."), comments=["mklib:not-a-form"]),
            para(text("Trailing junk."), comments=["mklib:link lean=assets/lean/MkLib/Good.lean extra"]),
        ),
    )
    add_page(
        "PgRefs",
        "References",
        doc(
            para(
                text("See "),
                ref(ids["StGood"], "full"),
                text(" and "),
                ref(ids["StMissRef"], "number"),
                text(" and "),
                ref(ids["StReserved"], "name"),
                text(" and "),
                ref(ids["StOther"], "number"),
                text("."),
            )
        ),
    )
    add_page("PgDup", "Duplicate", doc(statement("lemma", ids["StDup"], "Second copy", [para(text("The second copy."))])))
    add_page(
        "PgFidelity",
        "Fidelity",
        doc(
            para(text("Hello.")),
            statement(
                "axiom",
                ids["StFidAx"],
                "Extensionality",
                [para(text("Two classes."))],
                comments=["mklib:link lean=assets/lean/MkLib/FidGood.lean"],
            ),
            statement("lemma", ids["StFidLem"], "", [para(text("Claim."))]),
            {
                "type": "environment",
                "attrs": {"kind": "proof"},
                "content": [
                    {"type": "environmentHead"},
                    {
                        "type": "paragraph",
                        "content": [
                            text("Because."),
                            {"type": "qed", "attrs": {"kind": "step"}},
                            {"type": "qed", "attrs": {"kind": "end"}},
                        ],
                    },
                ],
            },
            statement(
                "example",
                ids["StFidEx"],
                "Sample",
                [para(text("An example."))],
                comments=["mklib:example-verification status=verified lean=assets/lean/MkLib/Verifications/Ex.lean"],
            ),
            {"type": "heading", "attrs": {"level": 2}, "content": [text("A title")]},
            para(text("See "), ref(ids["StFidAx"], "number"), text(".")),
            {"type": "blockMath", "attrs": {"latex": "x = y"}},
            para(text("Note"), {"type": "footnote", "attrs": {"text": "A note."}}),
        ),
    )
    add_page(
        "PgBroken",
        "Broken",
        doc(
            para(text("Nope.")),
            statement(
                "theorem",
                ids["StBrThm"],
                "Wrong Name",
                [para(text("Text."))],
                comments=["mklib:link lean=assets/lean/MkLib/FidBad.lean"],
            ),
            {
                "type": "environment",
                "attrs": {"kind": "proof"},
                "content": [
                    {"type": "environmentHead"},
                    {"type": "paragraph", "content": [text("Step."), {"type": "qed", "attrs": {"kind": "step"}}]},
                ],
            },
            statement("remark", ids["StBrExtra"], "Extra", [para(text("Extra."))]),
            {"type": "heading", "attrs": {"level": 2}, "content": [text("One")]},
            para(text("See "), ref(ids["StBrThm"], "number"), text(".")),
            {"type": "blockMath", "attrs": {"latex": "a"}},
        ),
    )
    add_page(
        "PgComments",
        "Comments",
        doc(
            statement(
                "axiom",
                ids["StCom"],
                "Commented",
                [para(text("A comment may change."))],
                comments=[
                    "mklib:link lean=assets/lean/MkLib/FidComment.lean",
                    "mklib:link lean=assets/lean/MkLib/FidNested.lean",
                ],
            ),
        ),
    )
    add_page(
        "PgReorder",
        "Reorder",
        doc(
            statement("lemma", ids["StReBeta"], "Beta", [para(text("Beta."))]),
            statement("axiom", ids["StReAlpha"], "Alpha", [para(text("Alpha."))]),
        ),
    )
    add_page("PgSchema", "Schema", {"version": 1, "doc": {"type": "doc", "content": [{"type": "notARealNode"}]}})
    bad = FIX / nb / ids["PgBadJson"]
    dump(bad / "meta.json", meta("Bad JSON"))
    (bad / "body.json").write_text("{\n", encoding="utf-8")
    items.append({"id": ids["PgBadJson"], "children": []})
    add_page("PgVersion", "Version", {"version": 2, "doc": {"type": "doc", "content": [{"type": "paragraph", "content": [text("Version is wrong.")]}]}})
    nometa = FIX / nb / ids["PgNoMeta"]
    dump(nometa / "body.json", doc(para(text("Meta is missing."))))
    items.append({"id": ids["PgNoMeta"], "children": []})
    # Unlisted on purpose.
    write_page(FIX, nb, ids["PgUnlisted"], "Unlisted", doc(statement("remark", ids["StListed"], "Listed late", [para(text("This page is not in the sidebar."))])))
    dump(FIX / nb / "sidebar.json", {"version": 1, "items": items})
    other = ids["NbOther"]
    dump(FIX / other / "notebook.json", notebook("Other notebook"))
    dump(FIX / other / "sidebar.json", {"version": 1, "items": [{"id": ids["PgOther"], "children": []}]})
    write_page(
        FIX,
        other,
        ids["PgOther"],
        "Elsewhere",
        doc(statement("lemma", ids["StOther"], "Elsewhere", [para(text("A statement in another notebook."))])),
    )

    bad_nb = ids["NbBadSide"]
    dump(FIX / bad_nb / "notebook.json", notebook("Bad sidebar"))
    (FIX / bad_nb / "sidebar.json").write_text("{\n", encoding="utf-8")

    modules = {
        "Good.lean": lean_header([f"mklib:link node={nb}/{ids['StGood']}"]),
        "Orphan.lean": lean_header([f"mklib:link node={nb}/{ids['StNoBack']}"]),
        "WrongKind.lean": lean_header([f"mklib:link node={nb}/{ids['StWrong']}"]),
        "PageLink.lean": lean_header([f"mklib:link page={nb}/{ids['PgLink']}"]),
        "Primitives.lean": lean_header(["mklib:link workspace"]),
        "IsElement.lean": lean_header([f"mklib:link node={nb}/{ids['StGone']}"]),
        "MemImpliesIsElement.lean": lean_header(["mklib:link workspace"]),
        "NotFoundation.lean": lean_header(["mklib:foundation"]),
        "NotWorkspace.lean": lean_header(["mklib:link workspace"]),
        "ExampleVer.lean": lean_header([f"mklib:example-verification status=verified node={nb}/{ids['StExOk']}"]),
        "Companion.lean": lean_header(["mklib:companion of=assets/lean/MkLib/Good.lean"]),
        "MkTex.lean": lean_header(["mk-tex:link tex=old::label", "mklib:companion of=assets/lean/MkLib/Good.lean"]),
        "TwoMarkers.lean": lean_header([f"mklib:link node={nb}/{ids['StGood']}", f"mklib:link page={nb}/{ids['PgLink']}"]),
        "NoHeader.lean": "import MkLib.Placeholder\n",
        "HeaderAfter.lean": f"import MkLib.Placeholder\n/-\n  mklib:link node={nb}/{ids['StGood']}\n-/\n",
        "StillPending.lean": lean_header(["mklib:link pending=axiom: still-pending"]),
        "WasPending.lean": lean_header(["mklib:link pending=axiom: was-pending"]),
        "RecLedger.lean": lean_header([f"mklib:link node={nb}/{ids['StLean']}"]),
        "RecLive.lean": lean_header([f"mklib:link node={nb}/{ids['StLean']}"]),
        "RecHash.lean": lean_header([f"mklib:link node={nb}/{ids['StHash']}"]),
        "RecDiffer.lean": lean_header(["mklib:companion of=assets/lean/MkLib/Good.lean"]),
        "FidGood.lean": f"/-\n  mklib:link node={nb}/{ids['StFidAx']}\n-/\nimport MkLib.Bar\n\ndef faithful := 1\n",
        "FidBad.lean": f"/-\n  mklib:link node={nb}/{ids['StBrThm']}\n-/\ndef broken := 2\n",
        "FidHash.lean": "/-\n  mklib:link workspace\n-/\ndef hashed := 1\n",
        "FidComment.lean": f"/-\n  mklib:link node={nb}/{ids['StCom']}\n-/\nimport MkLib.Bar\n\n/-- The skeleton file is its theory-node -/\ndef commented := 1\n",
        "FidNested.lean": f"/-\n  mklib:link node={nb}/{ids['StCom']}\n-/\ndef nested := 1 /- outer /- inner -/ VISIBLE -/\n",
        "FidString.lean": "/-\n  mklib:link workspace\n-/\ndef marker := \"--drop\"\n",
    }
    for name, content in modules.items():
        path = FIX / "assets" / "lean" / "MkLib" / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content, encoding="utf-8")
    (FIX / "assets" / "lean" / "MkLib.lean").write_text("import MkLib.Good\n", encoding="utf-8")
    lake = FIX / "assets" / "lean" / "MkLib" / ".lake" / "ignored.lean"
    lake.parent.mkdir(parents=True, exist_ok=True)
    lake.write_text("import Oops\n", encoding="utf-8")
    outer = FIX / "assets" / "lean" / ".lake" / "ignored.lean"
    outer.parent.mkdir(parents=True, exist_ok=True)
    outer.write_text("import Oops\n", encoding="utf-8")

    manuscript, marks = manuscript_text()
    if SRC.exists():
        shutil.rmtree(SRC)
    (SRC / "manuscript.tex").parent.mkdir(parents=True, exist_ok=True)
    (SRC / "manuscript.tex").write_text(manuscript, encoding="utf-8")
    fid_good_src = "/-\n  mk-tex:link tex=file::axiom: fidelity\n-/\nimport MkTex.Bar\n\ndef faithful := 1\n"
    fid_bad_src = "/-\n  mk-tex:link tex=file::theorem: broken\n-/\ndef broken := 1\n"
    fid_hash_src = "/-\n  mk-tex: old\n-/\ndef hashed := 1\n"
    fid_comment_src = "/-\n  mk-tex:link tex=file::axiom: comments\n-/\nimport MkTex.Bar\n\n/-- The skeleton file is outputs/skeletons/foundations-skeleton.tex -/\ndef commented := 1\n"
    fid_nested_src = "/-\n  mk-tex:link tex=file::axiom: comments\n-/\ndef nested := 1 /- outer /- inner -/ hidden -/\n"
    fid_string_src = "/-\n  mk-tex: old\n-/\ndef marker := \"--keep\"\n"
    for rel, content in {
        "lean/MkTex/FidGood.lean": fid_good_src,
        "lean/MkTex/FidBad.lean": fid_bad_src,
        "lean/MkTex/FidHash.lean": fid_hash_src,
        "lean/MkTex/FidComment.lean": fid_comment_src,
        "lean/MkTex/FidNested.lean": fid_nested_src,
        "lean/MkTex/FidString.lean": fid_string_src,
    }.items():
        path = SRC / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content, encoding="utf-8")
    FIDELITY.update(marks)
    FIDELITY["hashes"] = {
        "lean/MkTex/FidGood.lean": hashlib.sha256(fid_good_src.encode()).hexdigest(),
        "lean/MkTex/FidBad.lean": hashlib.sha256(fid_bad_src.encode()).hexdigest(),
        "lean/MkTex/FidHash.lean": hashlib.sha256(b"not-the-file").hexdigest(),
        "lean/MkTex/FidComment.lean": hashlib.sha256(fid_comment_src.encode()).hexdigest(),
        "lean/MkTex/FidNested.lean": hashlib.sha256(fid_nested_src.encode()).hexdigest(),
        "lean/MkTex/FidString.lean": hashlib.sha256(fid_string_src.encode()).hexdigest(),
    }
    hashes = {}
    wrong = hashlib.sha256(b"original\n").hexdigest()
    for name in ("Good", "StillPending", "WasPending", "RecLedger", "RecMissing", "RecDiffer", "PageLink", "MemImpliesIsElement", "NotFoundation"):
        rel = f"lean/MkTex/{name}.lean"
        path = SRC / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        data = f"source {name}\n".encode()
        path.write_bytes(data)
        hashes[rel] = hashlib.sha256(data).hexdigest()
    rel_hash = "lean/MkTex/RecHash.lean"
    hash_path = SRC / rel_hash
    hash_path.write_bytes(b"changed\n")
    hashes[rel_hash] = wrong
    git_commit(SRC)

    def entry(old, new, marker, label, digest):
        return old, {"path": new, "marker": marker, "label": label, "sourceSha256": digest}

    module_entries = dict(
        [
            entry("lean/MkTex/Good.lean", good_link, "node", "axiom: good", hashes["lean/MkTex/Good.lean"]),
            entry("lean/MkTex/StillPending.lean", "assets/lean/MkLib/StillPending.lean", "pending", "axiom: still-pending", hashes["lean/MkTex/StillPending.lean"]),
            entry("lean/MkTex/WasPending.lean", "assets/lean/MkLib/WasPending.lean", "pending", "axiom: was-pending", hashes["lean/MkTex/WasPending.lean"]),
            entry("lean/MkTex/RecLedger.lean", "assets/lean/MkLib/RecLedger.lean", "node", "theorem: lean-diff", hashes["lean/MkTex/RecLedger.lean"]),
            entry("lean/MkTex/RecHash.lean", "assets/lean/MkLib/RecHash.lean", "node", "theorem: hash", hashes[rel_hash]),
            entry("lean/MkTex/RecMissing.lean", "assets/lean/MkLib/RecMissing.lean", "node", "theorem: missing-file", hashes["lean/MkTex/RecMissing.lean"]),
            entry("lean/MkTex/RecDiffer.lean", "assets/lean/MkLib/RecDiffer.lean", "node", "theorem: differ", hashes["lean/MkTex/RecDiffer.lean"]),
            entry("lean/MkTex/PageLink.lean", "assets/lean/MkLib/PageLink.lean", "page", "section: page link", hashes["lean/MkTex/PageLink.lean"]),
            entry("lean/MkTex/MemImpliesIsElement.lean", "assets/lean/MkLib/MemImpliesIsElement.lean", "workspace", "section: primitives", hashes["lean/MkTex/MemImpliesIsElement.lean"]),
            entry("lean/MkTex/NotFoundation.lean", "assets/lean/MkLib/NotFoundation.lean", "foundation", "section: old marker", hashes["lean/MkTex/NotFoundation.lean"]),
            entry("lean/MkTex/FidGood.lean", "assets/lean/MkLib/FidGood.lean", "node", "axiom: fidelity", FIDELITY["hashes"]["lean/MkTex/FidGood.lean"]),
            entry("lean/MkTex/FidBad.lean", "assets/lean/MkLib/FidBad.lean", "node", "theorem: broken", FIDELITY["hashes"]["lean/MkTex/FidBad.lean"]),
            entry("lean/MkTex/FidHash.lean", "assets/lean/MkLib/FidHash.lean", "workspace", "section: broken", FIDELITY["hashes"]["lean/MkTex/FidHash.lean"]),
            entry("lean/MkTex/FidComment.lean", "assets/lean/MkLib/FidComment.lean", "node", "axiom: comments", FIDELITY["hashes"]["lean/MkTex/FidComment.lean"]),
            entry("lean/MkTex/FidNested.lean", "assets/lean/MkLib/FidNested.lean", "node", "axiom: comments", FIDELITY["hashes"]["lean/MkTex/FidNested.lean"]),
            entry("lean/MkTex/FidString.lean", "assets/lean/MkLib/FidString.lean", "workspace", "section: broken", FIDELITY["hashes"]["lean/MkTex/FidString.lean"]),
        ]
    )
    ledger = {
        "version": 1,
        "source": {"repo": str(SRC), "tex": "manuscript.tex", "lean": "lean", "commit": "0" * 40},
        "outline": [
            {"kind": "part", "title": "Fixture", "texLabel": "part: fixture", "texLine": 1, "notebook": nb},
            {"kind": "section", "title": "Fidelity", "texLabel": "section: fidelity", "texLine": FIDELITY["fidelity"], "page": ids["PgFidelity"], "status": "migrated"},
            {"kind": "section", "title": "Broken", "texLabel": "section: broken", "texLine": FIDELITY["broken"], "page": ids["PgBroken"], "status": "migrated"},
            {"kind": "section", "title": "Reorder", "texLabel": "section: reorder", "texLine": FIDELITY["reorder"], "page": ids["PgReorder"], "status": "migrated"},
            {"kind": "section", "title": "Comments", "texLabel": "section: comments", "texLine": FIDELITY["comments"], "page": ids["PgComments"], "status": "migrated"},
            {"kind": "chapter", "title": "Extensionality", "texLabel": "chapter: extensionality", "texLine": 2, "page": ids["PgGood"], "status": "migrated"},
            {"kind": "section", "title": "Primitives", "texLabel": "section: page link", "texLine": 3, "page": ids["PgLink"], "status": "migrated"},
            {"kind": "section", "title": "Missing", "texLabel": "section: missing", "texLine": 4, "page": ids["PgNotReal"], "status": "migrated"},
            {"kind": "section", "title": "Later", "texLabel": "section: later", "texLine": 5, "page": None, "status": "pending"},
        ],
        "labels": {
            "axiom: good": {"notebook": nb, "statement": ids["StGood"], "status": "migrated"},
            "axiom: still-pending": {"notebook": nb, "statement": ids["StStill"], "status": "reserved"},
            "axiom: was-pending": {"notebook": nb, "statement": ids["StWas"], "status": "migrated"},
            "theorem: lean-diff": {"notebook": nb, "statement": ids["StLean"], "status": "migrated"},
            "theorem: hash": {"notebook": nb, "statement": ids["StHash"], "status": "migrated"},
            "theorem: missing-file": {"notebook": nb, "statement": ids["StMissMod"], "status": "migrated"},
            "theorem: differ": {"notebook": nb, "statement": ids["StDiffer"], "status": "migrated"},
            "axiom: gone": {"notebook": nb, "statement": ids["StGone"], "status": "migrated"},
            "axiom: stale": {"notebook": nb, "statement": ids["StStale"], "status": "reserved"},
            "axiom: reserved-ref": {"notebook": nb, "statement": ids["StReserved"], "status": "reserved"},
            "axiom: fidelity": {"notebook": nb, "statement": ids["StFidAx"], "status": "migrated"},
            "lemma: fidelity proof": {"notebook": nb, "statement": ids["StFidLem"], "status": "migrated"},
            "example: fidelity": {"notebook": nb, "statement": ids["StFidEx"], "status": "migrated"},
            "theorem: broken": {"notebook": nb, "statement": ids["StBrThm"], "status": "migrated"},
            "axiom: broken extra": {"notebook": nb, "statement": ids["StBrAx"], "status": "reserved"},
            "axiom: reorder alpha": {"notebook": nb, "statement": ids["StReAlpha"], "status": "migrated"},
            "lemma: reorder beta": {"notebook": nb, "statement": ids["StReBeta"], "status": "migrated"},
            "axiom: comments": {"notebook": nb, "statement": ids["StCom"], "status": "migrated"},
        },
        "modules": module_entries,
        "deviations": [
            {
                "section": "section: broken",
                "texLine": FIDELITY["theorem"],
                "what": "The theorem name on this line was changed on purpose.",
            }
        ],
    }
    dump(FIX / ".agents" / "skills" / "user" / "migrate-from-tex" / "ledger.json", ledger)
    return ident("StName")


def build_clean():
    copy_agents(CLEAN)
    nb = ident("NbClean")
    page = ident("PgClean")
    axiom = ident("StClean")
    later = ident("StLater")
    dump(CLEAN / nb / "notebook.json", notebook("Clean Notebook"))
    dump(
        CLEAN / nb / "sidebar.json",
        {"version": 1, "items": [{"id": page, "children": []}]},
    )
    link = "assets/lean/MkLib/Clean.lean"
    write_page(
        CLEAN,
        nb,
        page,
        "Opening",
        doc(
            statement("axiom", axiom, "Extensionality", [para(text("Two classes with the same members are equal."))], comments=[f"mklib:link lean={link}"]),
            statement("theorem", later, "Later", [para(text("This node has no module."))]),
        ),
    )
    path = CLEAN / "assets" / "lean" / "MkLib" / "Clean.lean"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(lean_header([f"mklib:link node={nb}/{axiom}"]), encoding="utf-8")
    if SRC_CLEAN.exists():
        shutil.rmtree(SRC_CLEAN)
    source = SRC_CLEAN / "lean" / "MkTex" / "Clean.lean"
    source.parent.mkdir(parents=True, exist_ok=True)
    data = b"source clean\n"
    source.write_bytes(data)
    digest = hashlib.sha256(data).hexdigest()
    head = git_commit(SRC_CLEAN)
    dump(
        CLEAN / ".agents" / "skills" / "user" / "migrate-from-tex" / "ledger.json",
        {
            "version": 1,
            "source": {"repo": str(SRC_CLEAN), "tex": "manuscript.tex", "lean": "lean", "commit": head},
            "outline": [
                {"kind": "part", "title": "Clean", "texLabel": "part: clean", "texLine": 1, "notebook": nb},
                {"kind": "section", "title": "Opening", "texLabel": "section: opening", "texLine": 2, "page": page, "status": "migrated"},
            ],
            "labels": {"axiom: clean": {"notebook": nb, "statement": axiom, "status": "migrated"}},
            "modules": {"lean/MkTex/Clean.lean": {"path": link, "marker": "node", "label": "axiom: clean", "sourceSha256": digest}},
            "deviations": [],
        },
    )


def main():
    global FIX, CLEAN, NOMIG, SRC, SRC_CLEAN
    base = Path(tempfile.mkdtemp(prefix="mklib-check-"))
    FIX = base / "fixture"
    CLEAN = base / "clean"
    NOMIG = base / "nomig"
    SRC = base / "source"
    SRC_CLEAN = base / "source-clean"
    ids = build_ids()
    name_id = build_full(ids)
    # ident("StName") must not collide with generated ids.
    if name_id in ids.values():
        raise SystemExit("StName collided")
    build_clean()
    if NOMIG.exists():
        shutil.rmtree(NOMIG)
    shutil.copytree(FIX, NOMIG)
    shutil.rmtree(NOMIG / ".agents" / "skills" / "user" / "migrate-from-tex")

    check = lambda root: root / ".agents/skills/user/library-check/scripts/check.py"
    reconcile = lambda root: root / ".agents/skills/user/migrate-from-tex/scripts/reconcile.py"

    full = run([sys.executable, str(check(FIX)), "--json", "--inventory"], FIX, editor=True)
    payload, error = findings_of(full)
    expect(error is None and full.returncode == 1, "exit", "full fixture with schema", f"exit {full.returncode}" + (f" ({error})" if error else ""))
    if error:
        print(full.stdout[:2000])
        print(full.stderr[:2000])
        print("\n".join(failures))
        return 1
    findings = payload["findings"]
    inventory = payload["inventory"]
    (Path("/tmp/mklib-check-full.json")).write_text(full.stdout, encoding="utf-8")

    def sev(check_no, token):
        hits = [f for f in findings if f["check"] == check_no and token in f"{f['file']} {f['where']} {f['message']}"]
        if not hits:
            return "absent"
        severities = sorted({f["severity"] for f in hits})
        return ",".join(severities)

    def one(check_no, token, severity, case):
        observed = sev(check_no, token)
        expect(observed == severity, str(check_no), case, observed)

    nb = ids["NbFixture"]
    one(1, "sidebar.json", "error", "sidebar.json is not valid JSON")
    one(1, ids["PgBadJson"], "error", "body.json does not parse")
    one(1, "version", "error", "body.json version is not 1")
    one(1, "meta.json", "error", "meta.json is missing")
    one(2, ids["StDup"], "error", "duplicated statement id")
    one(2, "empty id", "error", "theory-node id is empty")
    one(2, "short", "error", "statement id fails the grammar")
    one(3, ids["StMissRef"], "error", "statementRef does not resolve")
    one(3, ids["StReserved"], "warning", "statementRef to a reserved id, migration present")
    one(3, ids["StGood"], "absent", "statementRef to an existing statement")
    one(3, ids["StOther"], "warning", "statementRef names a statement in another notebook")
    one(4, "DQUOTE", "error", "straight double quote")
    one(4, "BTICK", "error", "backtick")
    one(4, "TQ", "error", "TeX quote ''")
    one(4, "DASH", "error", "TeX dash --")
    one(4, "TILDE", "error", "tilde")
    one(4, "DOLLAR", "error", "dollar sign")
    one(4, "CMD", "error", "TeX command")
    one(4, "APOS", "warning", "ASCII apostrophe")
    one(4, "HEADDASH", "error", "environment head")
    one(4, "NAMEQUOTE", "error", "statement name")
    one(4, "FOOT", "error", "footnote text")
    one(4, "notebook.json", "error", "notebook title")
    one(4, "\\ref", "error", "meta brief")
    deck_hits = [f for f in findings if f["check"] == 4 and str(f["where"]).startswith("deck")]
    expect(len(deck_hits) == 1 and deck_hits[0]["severity"] == "warning", "4", "deck paragraph apostrophe", deck_hits[0]["severity"] if deck_hits else "absent")
    for token in ("HUMANNOTEMARKER", "CODEMARKER", "CODEBLOCKMARKER", "LATEXMARKER"):
        expect(all(token not in f["message"] for f in findings), "4", f"skip {token}", "skipped" if all(token not in f["message"] for f in findings) else "flagged")
    tq_warn = [f for f in findings if f["check"] == 4 and f["severity"] == "warning" and "TQ" in f["message"]]
    expect(not tq_warn, "4", "'' is not also an apostrophe warning", "none" if not tq_warn else "warning")
    one(5, "mklib:not-a-form", "error", "malformed mklib comment")
    one(5, "Good.lean extra", "error", "link comment with trailing text")
    one(5, "kind remark", "error", "mklib:link on a remark")
    one(5, "kind theorem", "error", "example-verification on a theorem")
    one(5, "reason=", "error", "out-of-scope reason is empty")
    one(5, "not enacted", "absent", "well-formed out-of-scope example")
    one(6, "MkTex.lean", "error", "header still contains mk-tex:")
    one(6, "TwoMarkers.lean", "error", "header has two markers")
    one(6, "NoHeader.lean", "error", "no header before the first import")
    one(6, "HeaderAfter.lean", "error", "block comment after the first import")
    one(6, "StillPending.lean", "warning", "pending marker while migration exists")
    one(6, "WasPending.lean", "warning", "second pending marker while migration exists")
    one(6, "Companion.lean", "absent", "companion marker is accepted")
    one(6, "assets/lean/MkLib.lean", "absent", "barrel MkLib.lean is ignored")
    one(6, ".lake", "absent", ".lake files are ignored")
    one(7, ids["StNoBack"], "error", "module names a statement that does not link it")
    one(7, ids["StPoints"], "error", "statement links a module whose header names another node")
    one(7, "NoSuch.lean", "error", "linked module does not exist")
    one(7, ids["StWrong"], "error", "node= target is not a theory-node")
    one(7, ids["StExBad"], "error", "verified example whose header is not example-verification")
    one(5, "non-statement block", "error", "mklib:link on a paragraph")
    one(6, "MemImpliesIsElement.lean", "absent", "workspace marker on a listed module")
    one(7, "MemImpliesIsElement.lean", "absent", "workspace module is not paired")
    one(6, "NotFoundation.lean", "error", "mklib:foundation is a malformed marker")
    one(6, "NotWorkspace.lean", "error", "workspace marker on a module outside the list")
    one(6, "IsElement.lean", "error", "listed module with a node= marker")
    one(6, "PageLink.lean", "error", "page= marker is malformed")
    one(7, "not linked from pages", "error", "page comment names a workspace module")
    one(7, ids["StExOk"], "absent", "example verification agrees")
    good_file_hits = [f for f in findings if f["check"] == 7 and f["file"].endswith("Good.lean")]
    expect(not good_file_hits, "7", "good pair produces no agreement finding on the module", "none" if not good_file_hits else good_file_hits[0]["message"])
    one(8, ids["StUnpaired"], "warning", "theory-node with no link")
    schema = [f for f in findings if f["check"] == 9]
    schema_err = [f for f in schema if f["severity"] == "error"]
    expect(len(schema_err) == 1 and ids["PgSchema"] in schema_err[0]["file"] and "Unknown node type" in schema_err[0]["message"], "9", "unknown node type", schema_err[0]["message"] if len(schema_err) == 1 else f"{len(schema_err)} errors")
    expect(not any(f["severity"] == "warning" for f in schema), "9", "schema runs when PHERECLUS_EDITOR is set", "no skip warning" if not any(f["severity"] == "warning" for f in schema) else "skipped")

    nb_inv = next(item for item in inventory["notebooks"] if item["id"] == nb)
    page_ids = [page["id"] for page in nb_inv["pages"]]
    expected_pages = [
        None,
        ids["PgGood"], ids["PgChild"], ids["PgTypo"], ids["PgExample"], ids["PgLink"], ids["PgMal"],
        ids["PgRefs"], ids["PgDup"], ids["PgFidelity"], ids["PgBroken"], ids["PgComments"], ids["PgReorder"],
        ids["PgSchema"], ids["PgBadJson"], ids["PgVersion"], ids["PgNoMeta"],
        ids["PgUnlisted"],
    ]
    expect(page_ids == expected_pages, "inventory", "sidebar order then unlisted, introduction first", "match" if page_ids == expected_pages else str(page_ids))
    by_id = {}
    for page in nb_inv["pages"]:
        for statement in page["statements"]:
            if statement["id"]:
                by_id[statement["id"]] = statement
    expect(by_id[ids["StGood"]]["status"] == "paired" and by_id[ids["StGood"]]["lean"] == ["assets/lean/MkLib/Good.lean"], "inventory", "good pair status", by_id[ids["StGood"]]["status"])
    expect("A human note" in " ".join(by_id[ids["StGood"]]["comments"]), "inventory", "human note is kept", "kept")
    expect(by_id[ids["StUnpaired"]]["status"] == "unpaired", "inventory", "unpaired theory-node", by_id[ids["StUnpaired"]]["status"])
    expect(by_id[ids["StNoBack"]]["status"] == "malformed", "inventory", "missing back-link status", by_id[ids["StNoBack"]]["status"])
    expect(by_id[ids["StExOk"]]["status"] == "paired", "inventory", "verified example status", by_id[ids["StExOk"]]["status"])
    expect(by_id[ids["StExOos"]]["status"] == "unpaired" and by_id[ids["StExOos"]]["lean"] == [], "inventory", "out-of-scope example status", by_id[ids["StExOos"]]["status"])
    modules = inventory["modules"]
    expect(modules.get("assets/lean/MkLib/Good.lean") == {"kind": "node", "value": f"{nb}/{ids['StGood']}"}, "inventory", "module node marker", str(modules.get("assets/lean/MkLib/Good.lean")))
    expect(modules.get("assets/lean/MkLib/MemImpliesIsElement.lean") == {"kind": "workspace", "value": "workspace"}, "inventory", "workspace marker", str(modules.get("assets/lean/MkLib/MemImpliesIsElement.lean")))
    expect(modules.get("assets/lean/MkLib/PageLink.lean", {}).get("kind") is None, "inventory", "page= marker is not a kind", str(modules.get("assets/lean/MkLib/PageLink.lean")))
    expect(modules.get("assets/lean/MkLib/ExampleVer.lean", {}).get("kind") == "example-verification", "inventory", "module example marker", str(modules.get("assets/lean/MkLib/ExampleVer.lean")))
    expect(modules.get("assets/lean/MkLib/StillPending.lean", {}).get("kind") == "pending", "inventory", "module pending marker", str(modules.get("assets/lean/MkLib/StillPending.lean")))
    expect("assets/lean/MkLib.lean" not in modules and all(".lake" not in key for key in modules), "inventory", "barrel and .lake omitted", "omitted")
    ref_targets = {item["target"] for item in inventory["refs"]}
    expect(ids["StGood"] in ref_targets and ids["StMissRef"] in ref_targets and ids["StReserved"] in ref_targets, "inventory", "statementRef targets", "present")

    text = run([sys.executable, str(check(FIX)), "--inventory"], FIX, editor=False)
    expect(text.returncode == 1 and "status=paired" in text.stdout and ids["StGood"] in text.stdout, "exit", "text inventory", f"exit {text.returncode}")

    bare = run([sys.executable, str(check(FIX)), "--not-a-real-flag"], FIX, editor=False)
    expect(bare.returncode == 2, "exit", "unknown flag", f"exit {bare.returncode}")

    nomig = run([sys.executable, str(check(NOMIG)), "--json"], NOMIG, editor=False)
    nomig_payload, nomig_error = findings_of(nomig)
    expect(nomig_error is None and nomig.returncode == 1, "exit", "migration directory removed", f"exit {nomig.returncode}" + (f" ({nomig_error})" if nomig_error else ""))
    if nomig_payload:
        nomig_findings = nomig_payload["findings"]

        def nsev(check_no, token):
            hits = [f for f in nomig_findings if f["check"] == check_no and token in f"{f['file']} {f['where']} {f['message']}"]
            if not hits:
                return "absent"
            return ",".join(sorted({f["severity"] for f in hits}))

        one_n = nsev(6, "StillPending.lean")
        expect(one_n == "error", "6", "pending marker after migration directory is removed", one_n)
        expect(nsev(6, "WasPending.lean") == "error", "6", "second pending marker after removal", nsev(6, "WasPending.lean"))
        expect(nsev(3, ids["StReserved"]) == "error", "3", "reserved ref after migration directory is removed", nsev(3, ids["StReserved"]))
        expect(nsev(3, ids["StOther"]) == "warning", "3", "cross-notebook ref stays a warning without migration", nsev(3, ids["StOther"]))
        expect(nsev(2, ids["StDup"]) == "error", "2", "duplicate id stays an error without migration", nsev(2, ids["StDup"]))
        skipped = [f for f in nomig_findings if f["check"] == 9 and f["severity"] == "warning"]
        expect(len(skipped) == 1 and "PHERECLUS_EDITOR" in skipped[0]["message"], "9", "schema skipped when PHERECLUS_EDITOR is unset", "warning" if skipped else "absent")

    clean = run([sys.executable, str(check(CLEAN)), "--json"], CLEAN, editor=True)
    clean_payload, clean_error = findings_of(clean)
    expect(clean_error is None and clean.returncode == 0, "exit", "clean fixture with schema", f"exit {clean.returncode}" + (f" ({clean_error})" if clean_error else ""))
    if clean_payload:
        kinds = [(f["severity"], f["check"]) for f in clean_payload["findings"]]
        expect(kinds == [("warning", 8)], "8", "clean fixture warning does not fail the run", str(kinds))
    clean_off = run([sys.executable, str(check(CLEAN)), "--json"], CLEAN, editor=False)
    off_payload, off_error = findings_of(clean_off)
    expect(off_error is None and clean_off.returncode == 0, "exit", "warnings only, schema unset", f"exit {clean_off.returncode}")
    if off_payload:
        kinds = sorted((f["severity"], f["check"]) for f in off_payload["findings"])
        expect(kinds == [("warning", 8), ("warning", 9)], "9", "unset editor on a clean workspace", str(kinds))


    print("CHECK\tCASE\tOBSERVED")
    for check_name, case, observed in rows:
        print(f"{check_name}\t{case}\t{observed}")
    print(f"\n{len(rows)} assertions, {len(failures)} failures")
    if failures:
        print("FAILURES:")
        for failure in failures:
            print(" -", failure)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
