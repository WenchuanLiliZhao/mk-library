---
name: library-check
description: Checks the pages and the Lean headers of this workspace together, read-only. It verifies statement ids, references, typography, and every Lean link in both directions, and prints an inventory of theory-nodes. Use it after changing a page that holds a statement, a Lean header, or the location of a module, and before reporting work as done.
---

# Library check

The check reads every notebook and every module under `assets/lean/MkLib/` and reports what does not agree with `theory-node.md`, `lean-link.md`, and `prose.md`. It never writes a file.

## Run

From the workspace root:

```bash
python3 .agents/skills/user/library-check/scripts/check.py              # report
python3 .agents/skills/user/library-check/scripts/check.py --inventory  # and list every statement with its modules and status
python3 .agents/skills/user/library-check/scripts/check.py --json       # machine-readable inventory and findings
```

Exit 0 means no error, 1 at least one error, and 2 a setup error. Warnings do not change the exit code.

When the environment variable `PHERECLUS_EDITOR` names the `editor` directory of a Phereclus checkout with its `node_modules` installed, the check also validates each `body.json` and `intro.json` against the schema of the editor, through `scripts/schema-check.ts` and the editor's `vite-node`. Without it, that section is skipped with a warning. On the machine of the human the directory is `/Users/wenchuanzhao/Desktop/my-projects/submodules/phereclus/repo/editor`, and the check should be run with it set.

## Checks

| # | Check | Severity |
| --- | --- | --- |
| 1 | Each notebook and page directory is well formed: `notebook.json`, `sidebar.json`, `meta.json`, and `body.json` parse, and `body.json` has `version` 1. | error |
| 2 | Every statement id matches the id grammar and is unique in its notebook; a theory-node's id is not empty. | error |
| 3 | Every `statementRef` names an existing statement in its notebook. A target that exists only in another notebook is a warning. | error |
| 4 | Text nodes, statement names, environment heads, footnotes, titles, and decks hold no straight double quote, no TeX quote, no `--`, no `~`, no `$`, and no leftover TeX command such as `\emph` or `\ref`. A straight apostrophe is reported too. | error; the apostrophe is a warning |
| 5 | Every `mklib:` comment has one of the forms of `lean-link.md`, and stands on a block that may carry it. `mklib:link lean=` stands only on a theory-node. `mklib:example-verification` stands only on an example. | error |
| 6 | Every module under `assets/lean/MkLib/` has exactly one marker in its header, and no header still holds `mk-tex:`. The forms `mklib:link page=…` and `mklib:foundation` are malformed markers. `mklib:link workspace` is allowed only on the workspace modules named in `theory-node.md`, and a module in that list carries that marker alone. | error |
| 7 | Every link holds in both directions, as `lean-link.md` states. A workspace module is not linked from a page, and it takes part in no pairing. | error |
| 8 | A theory-node without a `mklib:link` comment is unpaired. | warning |
| 9 | The schema of the editor accepts every document, when `PHERECLUS_EDITOR` is set. | error |

While `.agents/skills/user/migrate-from-tex/` exists, two errors are lowered to warnings: a module whose marker is `mklib:link pending=…`, and a `statementRef` whose target is a reserved id of that skill's ledger. Once that directory is deleted they are errors again.

## Reading the result

Each finding names the file, the block or the line, and the anchor. An error blocks the report of work as done. A finding about a statement or a page that the human has edited is reported to the human, as `lean-link.md` § Keeping links true states; it is not repaired by writing the material again.

## Changing the check

After a change to `scripts/check.py`, run its fixture suite, `python3 .agents/skills/user/library-check/scripts/test_check.py`, and add a case for every new finding.
