#!/usr/bin/env python3
"""Build a temporary workspace and reconcile its ledger.\n\nRun from the workspace root:\n\n    python3 .agents/skills/user/migrate-from-tex/scripts/test_reconcile.py\n"""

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
    add("$$")
    add("x = y")
    add("$$")
    add("\\end{axiom}")
    add("\\begin{lemma}")
    add("\\label{lemma: fidelity proof}")
    add("Claim\\footnote{A note.}.")
    proof = add("\\begin{proof}")
    add("Because \\ref{axiom: fidelity}, \\ref{remark: fidelity skipped}, and \\ref{para: fidelity titled}.\\qedstep")
    add("\\end{proof}")
    add("\\end{lemma}")
    add("% mk-tex:example-verification")
    add("% ---")
    add("% status: verified")
    add("% lean: lean/MkTex/Verifications/Ex.lean")
    add("% ---")
    add("% mk-tex:link lean=lean/MkTex/Verifications/Ex.lean")
    add("\\begin{example}[Sample]")
    add("\\label{example: fidelity}")
    add("An example, by \\ref{axiom: fidelity}.")
    add("$$")
    add("z")
    add("$$")
    add("\\begin{proof}")
    add("Shown.")
    add("\\end{proof}")
    add("\\end{example}")
    add("% mk-tex:link lean=lean/MkTex/RemarkOnly.lean")
    add("\\begin{remark}")
    add("\\label{remark: fidelity skipped}")
    add("A remark\\footnote{Left out.}.")
    add("\\end{remark}")
    add("\\begin{para}[A title]")
    add("\\label{para: fidelity titled}")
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
    add("Text \\ref{axiom: broken extra}\\footnote{f}.")
    add("$$")
    add("q")
    add("$$")
    bad_proof = add("\\begin{proof}")
    add("Step.\\qedstep\\qedstep")
    add("\\end{proof}")
    add("\\end{theorem}")
    add("\\begin{axiom}[Extra]")
    add("\\label{axiom: broken extra}")
    add("\\end{axiom}")
    note = add("\\begin{note}")
    add("\\label{note: broken missing}")
    add("Absent from the page.")
    add("\\end{note}")
    add("\\begin{remark}")
    add("\\label{remark: broken skipped}")
    add("\\begin{proof}")
    add("A proof of a skipped statement.")
    add("\\end{proof}")
    add("\\end{remark}")
    add("$$")
    add("a")
    add("$$")
    add("\\ref{theorem: broken}")
    add("\\begin{para}[One]")
    add("\\end{para}")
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
    extra = add("\\section{Extra}")
    add("\\label{section: extra}")
    add("\\begin{remark}")
    add("\\label{remark: extra skipped}")
    add("Only a remark.")
    add("\\end{remark}")
    empty = add("\\section{Empty}")
    add("\\label{section: empty}")
    add("Only prose here.")
    add("\\begin{remark}")
    add("\\label{remark: empty skipped}")
    add("Only a remark.")
    add("\\end{remark}")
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
        "extra": extra,
        "empty": empty,
        "note": note,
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
        "NbFixture", "NbBadSide",
        "PgGood", "PgChild", "PgTypo", "PgExample", "PgLink", "PgMal", "PgRefs", "PgDup",
        "PgSchema", "PgBadJson", "PgVersion", "PgNoMeta", "PgUnlisted", "PgNotReal",
        "StGood", "StUnpaired", "StNoBack", "StPoints", "StNoFile", "StDup", "StWrong",
        "StExOk", "StExOos", "StExBad", "StOosBad", "StExThm", "StMissRef", "StReserved",
        "StWas", "StLean", "StHash", "StMissMod", "StDiffer", "StStale",         "StGone", "StStill",
        "StListed",
        "PgFidelity", "PgBroken", "PgReorder", "PgComments", "PgExtra", "PgEmpty",
        "StExtraLem", "StWeird",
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
                text("."),
            )
        ),
    )
    add_page("PgDup", "Duplicate", doc(statement("lemma", ids["StDup"], "Second copy", [para(text("The second copy."))])))
    add_page(
        "PgFidelity",
        "Fidelity",
        doc(
            para(),
            statement(
                "axiom",
                ids["StFidAx"],
                "Extensionality",
                [para(text("Two classes.")), {"type": "blockMath", "attrs": {"latex": "x = y"}}],
                comments=["mklib:link lean=assets/lean/MkLib/FidGood.lean"],
            ),
            statement("lemma", ids["StFidLem"], "", [para(text("Claim"), {"type": "footnote", "attrs": {"text": "A note."}}, text("."))]),
            {
                "type": "environment",
                "attrs": {"kind": "proof"},
                "content": [
                    {"type": "environmentHead"},
                    {
                        "type": "paragraph",
                        "content": [
                            text("Because "),
                            ref(ids["StFidAx"], "number"),
                            text(", “fidelity skipped”, and “A title”."),
                            {"type": "qed", "attrs": {"kind": "step"}},
                            {"type": "qed", "attrs": {"kind": "end"}},
                        ],
                    },
                ],
            },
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
            {
                "type": "environment",
                "attrs": {"kind": "proof"},
                "content": [
                    {"type": "environmentHead"},
                    {"type": "paragraph", "content": [text("A proof of a skipped statement."), {"type": "qed", "attrs": {"kind": "end"}}]},
                ],
            },
            {"type": "heading", "attrs": {"level": 2}, "content": [text("One")]},
            para(text("See "), ref(ids["StBrThm"], "number"), text(".")),
            {"type": "blockMath", "attrs": {"latex": "a"}},
            para(),
        ),
    )
    add_page(
        "PgExtra",
        "Extra",
        doc(
            statement("lemma", ids["StExtraLem"], "Extra", [para(text("Not in the section."))]),
            {"type": "heading", "attrs": {"level": 2}, "content": [text("A heading")]},
        ),
    )
    add_page("PgEmpty", "Empty", doc(para()))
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
            {"kind": "section", "title": "Comments", "texLabel": "section: comments", "texLine": FIDELITY["comments"], "page": ids["PgComments"], "status": "migrated", "reviewed": True},
            {"kind": "section", "title": "Extra", "texLabel": "section: extra", "texLine": FIDELITY["extra"], "page": ids["PgExtra"], "status": "migrated", "reviewed": False},
            {"kind": "section", "title": "Empty", "texLabel": "section: empty", "texLine": FIDELITY["empty"], "page": ids["PgEmpty"], "status": "migrated", "reviewed": False},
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
            "example: fidelity": {"status": "skipped"},
            "remark: fidelity skipped": {"status": "skipped"},
            "remark: broken skipped": {"status": "skipped"},
            "remark: extra skipped": {"status": "skipped"},
            "remark: empty skipped": {"status": "skipped"},
            "remark: present skipped": {"notebook": nb, "statement": ids["StListed"], "status": "skipped"},
            "axiom: weird": {"notebook": nb, "statement": ids["StWeird"], "status": "maybe"},
            "theorem: broken": {"notebook": nb, "statement": ids["StBrThm"], "status": "migrated"},
            "axiom: broken extra": {"notebook": nb, "statement": ids["StBrAx"], "status": "reserved"},
            "axiom: reorder alpha": {"notebook": nb, "statement": ids["StReAlpha"], "status": "migrated"},
            "lemma: reorder beta": {"notebook": nb, "statement": ids["StReBeta"], "status": "migrated"},
            "axiom: comments": {"notebook": nb, "statement": ids["StCom"], "status": "migrated"},
        },
        "modules": module_entries,
        "questions": [
            {"section": "section: broken", "texLine": FIDELITY["theorem"], "question": "Should the theorem keep its old name?", "status": "open"},
            {"section": "section: broken", "texLine": FIDELITY["note"], "question": "Is the note needed?", "status": "resolved", "answer": "No."},
            {"question": "A malformed entry."},
        ],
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

    rec = run([sys.executable, str(reconcile(FIX)), "--json"], FIX, editor=False)
    rec_payload, rec_error = findings_of(rec)
    expect(rec_error is None and rec.returncode == 1, "exit", "reconcile fixture ledger", f"exit {rec.returncode}" + (f" ({rec_error})" if rec_error else ""))
    if rec_payload:
        rec_findings = rec_payload["findings"]
        (Path("/tmp/mklib-check-reconcile.json")).write_text(rec.stdout, encoding="utf-8")

        def rsev(check_name, token):
            hits = [f for f in rec_findings if f["check"] == check_name and token in f"{f['file']} {f['where']} {f['message']}"]
            if not hits:
                return "absent"
            return ",".join(sorted({f["severity"] for f in hits}))

        expect(rsev("outline", ids["PgNotReal"]) == "error", "reconcile outline", "migrated page is missing", rsev("outline", ids["PgNotReal"]))
        expect(rsev("outline", ids["PgGood"]) == "absent", "reconcile outline", "migrated page that exists", "no finding")
        expect(rsev("label", ids["StGone"]) == "error" and any("deleted or moved by the human?" in f["message"] for f in rec_findings if f["check"] == "label"), "reconcile label", "migrated statement is missing", rsev("label", ids["StGone"]))
        expect(rsev("module-path", "RecMissing.lean") == "error", "reconcile module-path", "new path is missing", rsev("module-path", "RecMissing.lean"))
        expect(rsev("module-marker", "RecDiffer.lean") == "error", "reconcile module-marker", "header differs from the ledger", rsev("module-marker", "RecDiffer.lean"))
        expect(rsev("module-marker", "PageLink.lean") == "error" and any("abolished" in f["message"] for f in rec_findings if f["check"] == "module-marker"), "reconcile module-marker", "ledger marker page is an error", rsev("module-marker", "PageLink.lean"))
        expect(rsev("module-marker", "NotFoundation.lean") == "error" and any("marker foundation" in f["message"] for f in rec_findings if f["check"] == "module-marker"), "reconcile module-marker", "ledger marker foundation is an error", rsev("module-marker", "NotFoundation.lean"))
        expect(rsev("module-marker", "MemImpliesIsElement.lean") == "absent", "reconcile module-marker", "workspace marker agrees", "no finding")
        expect(rsev("pending-migrated", "was-pending") == "error", "reconcile pending-migrated", "pending module whose label is migrated", rsev("pending-migrated", "was-pending"))
        expect(rsev("lean-set", "lean-diff") == "warning", "reconcile lean-set", "live links differ from ledger modules", rsev("lean-set", "lean-diff"))
        expect(rsev("lean-set", "was-pending") == "absent", "reconcile lean-set", "matching link set is silent", "no finding")
        expect(rsev("source-hash", "RecHash.lean") == "warning", "reconcile source-hash", "source SHA-256 changed", rsev("source-hash", "RecHash.lean"))
        hash_hits = [f for f in rec_findings if f["check"] == "source-hash"]
        expect(len(hash_hits) == 2 and any("RecHash" in f["file"] for f in hash_hits) and any("FidHash" in f["file"] for f in hash_hits), "reconcile source-hash", "each changed source is reported", str(len(hash_hits)))
        expect(rsev("reserved-stale", ids["StStale"]) == "warning", "reconcile reserved-stale", "reserved id already present", rsev("reserved-stale", ids["StStale"]))
        expect(rsev("reserved-unused", "still-pending") == "info", "reconcile reserved-unused", "reserved label not yet used", rsev("reserved-unused", "still-pending"))
        expect(rsev("reserved-unused", "reserved-ref") == "info", "reconcile reserved-unused", "reserved ref target not yet a statement", rsev("reserved-unused", "reserved-ref"))
        expect(rsev("source-commit", "0" * 8) == "info", "reconcile source-commit", "HEAD differs from source.commit", rsev("source-commit", "0" * 8))
        expect(rsev("unlisted-module", "RecLive.lean") == "info", "reconcile unlisted-module", "live module absent from the ledger", rsev("unlisted-module", "RecLive.lean"))
        expect(rsev("unlisted-module", "Good.lean") == "absent", "reconcile unlisted-module", "ledger module is not unlisted", "no finding")
        expect(rsev("outline-counts", "migrated=") == "info", "reconcile outline-counts", "counts by status", rsev("outline-counts", "migrated="))
        unreviewed = [f for f in rec_findings if f["check"] == "coverage-unreviewed"]
        expect(len(unreviewed) == 9 and any(ids["StFidAx"] in f["message"] for f in unreviewed) and any(ids["StCom"] in f["message"] for f in unreviewed), "coverage-unreviewed", "migrated linked theory-nodes without a review", str(len(unreviewed)))
        err_names = sorted(f["check"] for f in rec_findings if f["severity"] == "error")
        expect(err_names == ["label", "label", "module-marker", "module-marker", "module-marker", "module-path", "outline", "pending-migrated", "question"], "reconcile", "error set", str(err_names))
        expect(rsev("label", "axiom: weird") == "error", "label", "an unknown label status is an error", rsev("label", "axiom: weird"))
        expect(rsev("skipped-present", "remark: present skipped") == "warning", "skipped-present", "a skipped label whose statement is on a page", rsev("skipped-present", "remark: present skipped"))
        expect(rsev("skipped-present", "remark: fidelity skipped") == "absent", "skipped-present", "a skipped label without a statement id", "no finding")
        expect(rsev("label", "example: fidelity") == "absent", "label", "status skipped is valid", "no finding")
        open_hits = [f for f in rec_findings if f["check"] == "question-open"]
        expect(len(open_hits) == 1 and "old name" in open_hits[0]["message"] and open_hits[0]["where"] == "questions[0]", "question-open", "one open question, the resolved one is silent", str(len(open_hits)))
        expect(rsev("question", "questions[2]") == "error", "question", "a malformed question entry", rsev("question", "questions[2]"))
        unreviewed_info = [f for f in rec_findings if f["check"] == "outline-unreviewed"]
        expect(
            len(unreviewed_info) == 1
            and unreviewed_info[0]["severity"] == "info"
            and "section: fidelity" in unreviewed_info[0]["message"]
            and "section: extra" in unreviewed_info[0]["message"]
            and "section: comments" not in unreviewed_info[0]["message"],
            "outline-unreviewed",
            "unreviewed migrated sections are listed, reviewed ones are not",
            unreviewed_info[0]["message"][:60] if unreviewed_info else "absent",
        )
        ready = [f for f in rec_findings if f["check"] == "cleanup-ready"]
        expect(
            len(ready) == 1 and ready[0]["message"].startswith("cleanup-ready: no (") and "questions open" in ready[0]["message"] and "modules pending" in ready[0]["message"],
            "cleanup-ready",
            "an unfinished migration lists its reasons",
            ready[0]["message"][:60] if ready else "absent",
        )

    rec_text = run([sys.executable, str(reconcile(FIX))], FIX, editor=False)
    expect(rec_text.returncode == 1 and "error (" in rec_text.stdout and "warning (" in rec_text.stdout and "info (" in rec_text.stdout, "reconcile", "text report grouped by severity", f"exit {rec_text.returncode}")
    missing = run([sys.executable, str(reconcile(FIX)), "--ledger", "/tmp/no-such-ledger.json"], FIX, editor=False)
    expect(missing.returncode == 2, "exit", "reconcile missing ledger", f"exit {missing.returncode}")

    clean_rec = run([sys.executable, str(reconcile(CLEAN)), "--json"], CLEAN, editor=False)
    clean_rec_payload, clean_rec_error = findings_of(clean_rec)
    expect(clean_rec_error is None and clean_rec.returncode == 0, "exit", "reconcile clean ledger", f"exit {clean_rec.returncode}" + (f" ({clean_rec_error})" if clean_rec_error else ""))
    if clean_rec_payload:
        kinds = [(f["severity"], f["check"]) for f in clean_rec_payload["findings"]]
        expect(kinds == [("warning", "coverage-unreviewed"), ("info", "cleanup-ready"), ("info", "outline-counts"), ("info", "outline-unreviewed")], "reconcile", "clean ledger warns that the linked node is unreviewed", str(kinds))

    def section_run(label):
        return run([sys.executable, str(reconcile(FIX)), "--ledger", str(FIX / ".agents/skills/user/migrate-from-tex/ledger.json"), "--section", label, "--json"], FIX, editor=False)

    good_sec = section_run("section: fidelity")
    good_payload, good_error = findings_of(good_sec)
    expect(good_error is None and good_sec.returncode == 0 and good_payload["findings"] == [], "exit", "faithful section", f"exit {good_sec.returncode}" + (f" ({good_error})" if good_error else " findings=" + str(len(good_payload["findings"]) if good_payload else None)))
    if good_payload and good_payload["findings"]:
        print("GOOD SECTION FINDINGS")
        for finding in good_payload["findings"]:
            print(finding["severity"], finding["check"], finding["message"])
    broken_sec = section_run("section: broken")
    broken_payload, broken_error = findings_of(broken_sec)
    expect(broken_error is None and broken_sec.returncode == 1, "exit", "broken section", f"exit {broken_sec.returncode}")
    if broken_payload:
        def bsev(check_name, token, severity):
            hits = [f for f in broken_payload["findings"] if f["check"] == check_name and token in f"{f['where']} {f['message']}" and f["severity"] == severity]
            return "present" if hits else "absent"
        expect(bsev("fidelity-statement", "no statement on the page", "error") == "present", "fidelity-statement", "missing statement", bsev("fidelity-statement", "no statement on the page", "error"))
        expect(bsev("fidelity-statement", "the page holds only theory-nodes", "error") == "present", "fidelity-statement", "a statement of another kind on the page", bsev("fidelity-statement", "the page holds only theory-nodes", "error"))
        expect(bsev("fidelity-statement", "not skipped", "error") == "present", "fidelity-statement", "a left-out statement that is not skipped", bsev("fidelity-statement", "not skipped", "error"))
        expect(bsev("fidelity-statement", "remark: broken skipped", "error") == "absent", "fidelity-statement", "a skipped left-out statement is silent", "no finding")
        expect(bsev("fidelity-proof", "no theory-node of the section has", "error") == "present", "fidelity-proof", "a proof of a skipped statement", bsev("fidelity-proof", "no theory-node of the section has", "error"))
        extra_blocks = sorted(f["where"] for f in broken_payload["findings"] if f["check"] == "fidelity-extra")
        expect(extra_blocks == ["block 0", "block 5", "block 6", "block 7"], "fidelity-extra", "paragraph, heading, paragraph, and blockMath at top level", str(extra_blocks))
        expect("block 8" not in extra_blocks, "fidelity-extra", "an empty paragraph is allowed", "allowed")
        expect(bsev("fidelity-statement", "named", "info") == "present", "fidelity-statement", "wrong name covered by a deviation", bsev("fidelity-statement", "named", "info"))
        expect(bsev("fidelity-proof", "kind end", "error") == "present", "fidelity-proof", "proof does not end with qed end", bsev("fidelity-proof", "kind end", "error"))
        expect(bsev("fidelity-proof", "qedstep", "error") == "present", "fidelity-proof", "qedstep count differs", bsev("fidelity-proof", "qedstep", "error"))
        expect(bsev("fidelity-link", "left-out paragraph", "info") == "present", "fidelity-link", "link above a left-out paragraph", bsev("fidelity-link", "left-out paragraph", "info"))
        expect(bsev("fidelity-link", "FidOther", "info") == "present", "fidelity-link", "link mismatch covered by a deviation", bsev("fidelity-link", "FidOther", "info"))
        expect(bsev("fidelity-count", "display formula", "error") == "present", "fidelity-count", "display formula count", bsev("fidelity-count", "display formula", "error"))
        expect(bsev("fidelity-count", "References to theory-nodes", "error") == "present", "fidelity-count", "statementRef count and order inside theory-nodes", bsev("fidelity-count", "References to theory-nodes", "error"))
        expect(bsev("fidelity-count", "titled paragraph", "error") == "absent", "fidelity-count", "titled paragraphs are no longer counted", "no finding")
        expect(bsev("fidelity-count", "footnote", "error") == "present", "fidelity-count", "footnote count", bsev("fidelity-count", "footnote", "error"))
        expect(bsev("fidelity-lean", "outside comments", "error") == "present", "fidelity-lean", "a declaration differs", bsev("fidelity-lean", "outside comments", "error"))
        expect(bsev("fidelity-lean", "FidString.lean", "error") == "present", "fidelity-lean", "a -- inside a string is code", bsev("fidelity-lean", "FidString.lean", "error"))
        expect(bsev("fidelity-lean", "Only comments of assets/lean/MkLib/FidString.lean", "info") == "absent", "fidelity-lean", "a string difference is not comment-only", "not info")
        expect(bsev("fidelity-lean", "has changed", "info") == "present", "fidelity-lean", "source hash changed", bsev("fidelity-lean", "has changed", "info"))
    comments_sec = section_run("section: comments")
    comments_payload, comments_error = findings_of(comments_sec)
    expect(comments_error is None and comments_sec.returncode == 0, "exit", "comment-only Lean differences", f"exit {comments_sec.returncode}")
    if comments_payload:
        infos = [f for f in comments_payload["findings"] if f["severity"] == "info" and f["check"] == "fidelity-lean" and "Only comments" in f["message"]]
        errors = [f for f in comments_payload["findings"] if f["severity"] == "error"]
        expect(not errors and {("FidComment.lean" in f["message"], "FidNested.lean" in f["message"]) for f in infos} >= {(True, False), (False, True)} and len(infos) == 2, "fidelity-lean", "a doc comment and a nested block comment", f"{len(infos)} info, {len(errors)} error")
    reorder_sec = section_run("section: reorder")
    reorder_payload, reorder_error = findings_of(reorder_sec)
    expect(reorder_error is None and reorder_sec.returncode == 1, "exit", "reordered section", f"exit {reorder_sec.returncode}")
    if reorder_payload:
        kinds = [(f["severity"], f["check"]) for f in reorder_payload["findings"]]
        expect(kinds == [("error", "fidelity-statement")], "fidelity-statement", "reordered statements", str(kinds))
        expect("reordered" in reorder_payload["findings"][0]["message"], "fidelity-statement", "reorder message", reorder_payload["findings"][0]["message"])
    unknown = section_run("section: no-such")
    expect(unknown.returncode == 2, "exit", "unknown section label", f"exit {unknown.returncode}")
    extra_sec = section_run("section: extra")
    extra_payload, extra_error = findings_of(extra_sec)
    expect(extra_error is None and extra_sec.returncode == 1, "exit", "section without a theory-node and a non-empty page", f"exit {extra_sec.returncode}")
    if extra_payload:
        checks = sorted((f["check"], f["where"]) for f in extra_payload["findings"])
        expect(("fidelity-extra", "body") in checks, "fidelity-extra", "the page of a section without a theory-node must be empty", str(checks))
        expect(any(c == "fidelity-statement" and "StExtraLem" in w for c, w in checks), "fidelity-statement", "extra statement", str(checks))
    empty_sec = section_run("section: empty")
    empty_payload, empty_error = findings_of(empty_sec)
    expect(empty_error is None and empty_sec.returncode == 0 and empty_payload["findings"] == [], "exit", "section without a theory-node and an empty page", f"exit {empty_sec.returncode}")
    pending = section_run("section: later")
    expect(pending.returncode == 2, "exit", "unmigrated section label", f"exit {pending.returncode}")

    def ledger_run(ledger_path, *extra):
        return run([sys.executable, str(reconcile(FIX)), "--ledger", str(ledger_path), *extra], FIX, editor=False)

    question_ledger = FIX.parent / "question-ledger.json"
    shutil.copy(FIX / ".agents/skills/user/migrate-from-tex/ledger.json", question_ledger)
    before = question_ledger.read_text(encoding="utf-8")
    listing = ledger_run(question_ledger, "--review-list")
    expect(listing.returncode == 0 and question_ledger.read_text(encoding="utf-8") == before, "review-list", "exit 0 and the ledger is not written", f"exit {listing.returncode}")
    out = listing.stdout
    expect("Broken [section: broken]" in out and "reviewed: no" in out and "reviewed: yes" in out, "review-list", "title, label, and reviewed state", "present" if "Broken [section: broken]" in out else out[:80])
    expect("The theorem name on this line was changed on purpose." in out, "review-list", "deviations with their TeX line", "present")
    expect("[0] line" in out and "old name" in out and "Is the note needed?" not in out, "review-list", "open questions only", "present")
    expect(out.index("Fidelity [section: fidelity]") < out.index("Broken [section: broken]") < out.index("Empty [section: empty]"), "review-list", "manuscript order", "ordered")
    one_section = ledger_run(question_ledger, "--review-list", "section: comments")
    expect(one_section.returncode == 0 and "Comments [section: comments]" in one_section.stdout and "Broken" not in one_section.stdout, "review-list", "one section", f"exit {one_section.returncode}")
    bad_list = ledger_run(question_ledger, "--review-list", "section: later")
    expect(bad_list.returncode == 2, "exit", "review list of an unmigrated section", f"exit {bad_list.returncode}")
    resolved = ledger_run(question_ledger, "--resolve-question", "0", "--answer", "Keep the new name.")
    saved_question = json.loads(question_ledger.read_text(encoding="utf-8"))["questions"][0]
    expect(resolved.returncode == 0 and saved_question["status"] == "resolved" and saved_question["answer"] == "Keep the new name.", "resolve-question", "an open question is resolved", f"exit {resolved.returncode}")
    expect(question_ledger.read_text(encoding="utf-8").endswith("}\n") and '\n  "questions": [' in question_ledger.read_text(encoding="utf-8"), "resolve-question", "two-space JSON with a trailing newline", "formatted")
    again_resolved = ledger_run(question_ledger, "--resolve-question", "0", "--answer", "Twice.")
    expect(again_resolved.returncode == 2, "exit", "a resolved question cannot be resolved again", f"exit {again_resolved.returncode}")
    bad_index = ledger_run(question_ledger, "--resolve-question", "9", "--answer", "Nothing.")
    expect(bad_index.returncode == 2, "exit", "resolve a question that does not exist", f"exit {bad_index.returncode}")
    no_answer = ledger_run(question_ledger, "--resolve-question", "1")
    expect(no_answer.returncode == 2, "exit", "resolve without an answer", f"exit {no_answer.returncode}")
    after_resolve = ledger_run(question_ledger, "--json")
    after_payload, _after_error = findings_of(after_resolve)
    expect(after_payload is not None and not any(f["check"] == "question-open" for f in after_payload["findings"]), "question-open", "a resolved question is no longer reported", "none")
    marked = ledger_run(question_ledger, "--mark-reviewed", "section: fidelity")
    marked_outline = json.loads(question_ledger.read_text(encoding="utf-8"))["outline"]
    expect(marked.returncode == 0 and any(item.get("texLabel") == "section: fidelity" and item.get("reviewed") is True for item in marked_outline), "mark-reviewed", "a migrated section is marked reviewed", f"exit {marked.returncode}")
    after_mark = ledger_run(question_ledger, "--json")
    after_mark_payload, _mark_error = findings_of(after_mark)
    if after_mark_payload:
        info = [f["message"] for f in after_mark_payload["findings"] if f["check"] == "outline-unreviewed"]
        expect(info and "section: fidelity" not in info[0] and "section: broken" in info[0], "outline-unreviewed", "a section marked reviewed leaves the list", info[0][:60] if info else "absent")
    for label, case in (("chapter: extensionality", "mark a chapter reviewed"), ("section: later", "mark an unmigrated section reviewed"), ("section: no-such", "mark an unknown label reviewed")):
        refused = ledger_run(question_ledger, "--mark-reviewed", label)
        expect(refused.returncode == 2, "exit", case, f"exit {refused.returncode}")

    fid_anchor = f"{ids['NbFixture']}/{ids['StFidAx']}"
    ledger_run(question_ledger, "--record-review", fid_anchor, "--verdict", "fail", "--finding", "The body omits the converse.")
    failed_list = ledger_run(question_ledger, "--review-list", "section: fidelity")
    expect(
        failed_list.returncode == 0 and fid_anchor in failed_list.stdout and "axiom: fidelity (failed)" in failed_list.stdout and "- The body omits the converse." in failed_list.stdout,
        "review-list",
        "a failed coverage review with its findings",
        "present" if fid_anchor in failed_list.stdout else failed_list.stdout[:120],
    )
    data = json.loads(question_ledger.read_text(encoding="utf-8"))
    data["reviews"][fid_anchor]["verdict"] = "pass"
    data["reviews"][fid_anchor]["statementSha256"] = "0" * 64
    question_ledger.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    stale_list = ledger_run(question_ledger, "--review-list", "section: fidelity")
    expect("(stale: the statement changed)" in stale_list.stdout, "review-list", "a stale coverage review says what changed", "present" if "stale" in stale_list.stdout else stale_list.stdout[:120])

    ready_ledger = FIX.parent / "ready-ledger.json"
    shutil.copy(CLEAN / ".agents/skills/user/migrate-from-tex/ledger.json", ready_ledger)
    clean_script = CLEAN / ".agents/skills/user/migrate-from-tex/scripts/reconcile.py"

    def clean_run(*extra):
        return run([sys.executable, str(clean_script), "--ledger", str(ready_ledger), *extra], CLEAN, editor=False)

    not_ready = findings_of(clean_run("--json"))[0]
    expect(not_ready is not None and any(f["check"] == "cleanup-ready" and "sections not reviewed" in f["message"] and "without a coverage review" in f["message"] for f in not_ready["findings"]), "cleanup-ready", "an unreviewed section and an unreviewed node block cleanup", "no")
    clean_ledger = json.loads(ready_ledger.read_text(encoding="utf-8"))
    clean_anchor = next(f"{info['notebook']}/{info['statement']}" for info in clean_ledger["labels"].values())
    clean_run("--record-review", clean_anchor, "--verdict", "pass")
    clean_run("--mark-reviewed", "section: opening")
    ready_run = clean_run("--json")
    ready_payload, _ready_error = findings_of(ready_run)
    ready_messages = [f["message"] for f in (ready_payload or {"findings": []})["findings"] if f["check"] == "cleanup-ready"]
    expect(ready_run.returncode == 0 and ready_messages == ["cleanup-ready: yes"], "cleanup-ready", "a finished migration", str(ready_messages))

    review_ledger = FIX.parent / "review-ledger.json"
    shutil.copy(FIX / ".agents/skills/user/migrate-from-tex/ledger.json", review_ledger)
    anchor = f"{ids['NbFixture']}/{ids['StGood']}"
    recorded = run([sys.executable, str(reconcile(FIX)), "--ledger", str(review_ledger), "--record-review", anchor, "--verdict", "pass"], FIX, editor=False)
    saved = json.loads(review_ledger.read_text(encoding="utf-8"))["reviews"][anchor]
    expect(recorded.returncode == 0 and saved["verdict"] == "pass" and saved["statementSha256"] and "assets/lean/MkLib/Good.lean" in saved["modules"], "record-review", "round trip writes the review", f"exit {recorded.returncode}")
    again = run([sys.executable, str(reconcile(FIX)), "--ledger", str(review_ledger), "--record-review", anchor, "--verdict", "fail", "--finding", "The body omits a hypothesis."], FIX, editor=False)
    replaced = json.loads(review_ledger.read_text(encoding="utf-8"))["reviews"][anchor]
    expect(again.returncode == 0 and replaced["verdict"] == "fail" and replaced["findings"] == ["The body omits a hypothesis."], "record-review", "a later review replaces the entry", f"exit {again.returncode}")
    no_finding = run([sys.executable, str(reconcile(FIX)), "--ledger", str(review_ledger), "--record-review", anchor, "--verdict", "fail"], FIX, editor=False)
    expect(no_finding.returncode == 2, "exit", "fail without a finding", f"exit {no_finding.returncode}")
    missing_stmt = run([sys.executable, str(reconcile(FIX)), "--ledger", str(review_ledger), "--record-review", f"{ids['NbFixture']}/{ids['StGone']}", "--verdict", "pass"], FIX, editor=False)
    expect(missing_stmt.returncode == 2, "exit", "review of a missing statement", f"exit {missing_stmt.returncode}")
    no_link = run([sys.executable, str(reconcile(FIX)), "--ledger", str(review_ledger), "--record-review", f"{ids['NbFixture']}/{ids['StUnpaired']}", "--verdict", "pass"], FIX, editor=False)
    expect(no_link.returncode == 2, "exit", "review of a statement with no link", f"exit {no_link.returncode}")
    replaced["statementSha256"] = "0" * 64
    replaced["modules"]["assets/lean/MkLib/Good.lean"] = "1" * 64
    data = json.loads(review_ledger.read_text(encoding="utf-8"))
    data["reviews"][anchor] = replaced
    data["reviews"][f"{ids['NbFixture']}/{ids['StGone']}"] = {"label": None, "verdict": "pass", "findings": [], "reviewed": "2026-11-26T00:00:00Z", "statementSha256": "abc", "modules": {}}
    review_ledger.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    reviewed = run([sys.executable, str(reconcile(FIX)), "--ledger", str(review_ledger), "--json"], FIX, editor=False)
    reviewed_payload, reviewed_error = findings_of(reviewed)
    expect(reviewed_error is None and reviewed.returncode == 1, "exit", "default run after reviews", f"exit {reviewed.returncode}")
    if reviewed_payload:
        def csev(check_name, token):
            hits = [f for f in reviewed_payload["findings"] if f["check"] == check_name and token in f"{f['where']} {f['message']}"]
            if not hits:
                return "absent"
            return ",".join(sorted({f["severity"] for f in hits}))
        expect(csev("coverage-open", anchor) == "warning", "coverage-open", "failed review lists its findings", csev("coverage-open", anchor))
        expect(csev("coverage-stale", anchor) == "warning", "coverage-stale", "statement or module hash changed", csev("coverage-stale", anchor))
        expect(csev("coverage-orphan", ids["StGone"]) == "warning", "coverage-orphan", "review whose statement is gone", csev("coverage-orphan", ids["StGone"]))
        expect("The body omits a hypothesis." in " ".join(f["message"] for f in reviewed_payload["findings"] if f["check"] == "coverage-open"), "coverage-open", "finding text is reported", "present")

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
