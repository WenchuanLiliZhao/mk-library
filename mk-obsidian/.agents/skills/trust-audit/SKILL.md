---
name: trust-audit
description: Verifies the Lean trusted base of lean, read-only. It checks closed imports, banned constructs, placeholder text, the build, the axiom whitelist through collectAxioms, the placement of sorry, kernel replay module by module, notation and instance changes for review, the guarded files, and a self-test of its own logic check. Use it with --draft while drafting, and without flags before every commit or when the human asks whether a green build can be trusted.
---

# Trust audit

The audit runs every machine check of `.agents/rules/lean-trusted-base.md`. It never edits a source, the whitelist, or itself; all three are guarded.

## Run

From the vault root:

```bash
bash .agents/skills/trust-audit/scripts/trust-audit.sh --draft   # while drafting
bash .agents/skills/trust-audit/scripts/trust-audit.sh           # before a commit
```

`--skip-build` reuses the existing `.olean` files. `--allow-guard-diff` lowers section 7 to a warning and is for the human only, after reading the guarded diff. Exit 0 is a pass, 1 at least one violation, and 2 a setup error.

## Sections

| # | Check | Fails in draft | Fails in final |
| --- | --- | --- | --- |
| 1 | `lake-manifest.json` has no packages, there is no `require`, and every import is `MkLib.*` | yes | yes |
| 2 | Banned text: `native_decide`, `implemented_by`, `@[extern`, `unsafe`, `partial def`, `debug.*`, `#eval`, `run_cmd`, `run_elab`, `run_meta`, `elab`, `macro`, `syntax`, `addDecl`, `Lean.Elab`, `Lean.Meta` | yes | yes |
| 3 | `sorry`, `admit`, and `TODO(review)` in text | no, listed | yes |
| 4 | `lake build MkLib` in draft mode, `lake build` in final mode, which includes the lakefile's no-sorry and metalanguage targets | yes | yes |
| 5 | `TrustAudit.lean`: the axioms of every `MkLib` constant lie in `trusted-axioms.txt`; no undeclared `axiom`; no public `unsafe`, `partial`, `implemented_by`, or `extern`; `sorry` never in a definition body or a statement type; dependents of `sorryAx` listed in draft mode and rejected in final mode; kernel replay of every module over its own imports; every declaration uses the logic only, read from its elaborated terms (`lean-trusted-base.md` § The logic only) | yes | yes |
| 6 | Notation, instance, attribute, `set_option`, and `open … in` lines added since `HEAD`, and changes to the primitives or the axiom files | no, listed | no, listed |
| 7 | Guarded paths that differ from `HEAD` | no, a warning | yes, unless `--allow-guard-diff` |
| 8 | Self-test of the logic check: `tests/LogicOnlySelfTest.lean` is compiled outside the library and scanned, and every declaration it marks `-- reject` must draw a violation while every one it marks `-- accept` draws none | yes | yes |

## Reading the result

1. A `FAIL` line, or a block `RESULT: n violation(s)`, blocks a commit. Fix the cause under the drafting rules of `lean-workflow.md`. Never fix a failure by editing `trusted-axioms.txt`, the lakefile, or these scripts.
2. `WARN derivable axiom kept on the whitelist` names an axiom provable from the others. It passes; removing it is a decision of the human.
3. Section 6 is a reading list, not a verdict. Report every line to the human, who decides whether the meaning of a statement changed.
4. Section 7 in final mode: stop and hand the guarded diff to the human. Until the human first commits `lean/` and this directory, every guarded path is untracked and section 7 reports it.

## Report

```markdown
# Trust audit — <date>, <draft|final>

Result: PASS | FAIL (exit <code>)

## Violations (block commit)
- <section>: <line>

## Draft placeholders (draft mode only)
- <declaration> (<module>)

## For human review
- Derivable axioms on the whitelist: <names>
- Section 6: <file:line — construct>
- Section 7: <guarded path — status>
```

## Limits

Section 5 trusts the kernel of Lean itself for the replay; no independent kernel is installed. No check here decides whether a formal statement means what its wiki-node says; that remains a reading, as `wiki-node.md` § Coverage states.
