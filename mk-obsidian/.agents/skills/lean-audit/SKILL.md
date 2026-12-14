---
name: lean-audit
description: Audits the Lean modules of lean against the statement style of lean-workflow.md and produces a classified report, read-only. Use it after a pair is complete, when a section is finished, or when the human asks for a style audit of Lean.
---

# Lean audit

The audit reads `lean/MkLib/` and reports departures from `.agents/rules/lean-workflow.md`. It never edits a Lean file. Whether a committed module is restyled is stated in `.agents/rules/lean-workflow.md` § Enrollment and in the closing paragraph of § Statement style. The remedy for an old finding is a decision of the human.

## Workflow

1. Run the script from the vault root:
   ```bash
   bash .agents/skills/lean-audit/scripts/audit.sh
   ```
2. Remove false positives by reading the lines around each finding.
   - Section 2 (`let`): the script matches every `let`. Where a `let` is excluded is stated in `.agents/rules/lean-workflow.md` § Statement style item 1. The auditor reads the lines around the match; a `let` inside a tactic proof, after `:= by`, is not a finding.
   - Section 4 (long statements): the measure is approximate; confirm it by reading the declaration.
   - Section 5 (`private`): the script lists each private declaration. What is done with a private lemma of an old module is stated in `.agents/rules/lean-workflow.md` § Companion API files. A private declaration is a finding only when a later file duplicates it. Search `lean/MkLib/` for its name or the shape of its statement.
   - The script does not search for the types named in `.agents/rules/lean-workflow.md` § Statement style item 7; `lake build` rejects them. The build does not search for `Fin`, so a `Fin` that item 7 leaves to the reading is a finding when the auditor meets it.
3. A file is old when `git log -1 -- <file>` shows a commit from before the current session, and new otherwise.
4. Put every confirmed finding in exactly one tier and write the report.

## Tiers

| Tier | Meaning | Action |
| --- | --- | --- |
| A, new-file violation | A finding in a new or uncommitted file | Fix it in the current session, before the commit |
| B, old and recorded | A finding in a committed module with no effect downstream | Record it only |
| C, companion candidate | A private or missing API of a committed module that newer files duplicate or need | Propose a companion file `<OldModule>Api.lean`; the human decides |

`sorry` and `TODO(review)` are always tier A, whatever the age of the file.

## Report

```markdown
# Lean audit — <date>

## Tier A — must fix now
- <file>:<line> — <finding> — <suggested fix>

## Tier B — recorded only
- <file>:<line> — <finding>

## Tier C — companion candidates (human decision)
- <old module> — <private lemma or missing iff'> — needed in <newer files> — propose <OldModule>Api.lean
```

The agreement of links is not part of this audit; the library check verifies it.
