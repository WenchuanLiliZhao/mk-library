---
name: node-review
description: Reviews a wiki-node, or drafts one, on two separate counts, the register of its prose and its coverage of the linked Lean declarations, by two subagents with fixed briefs. Use it when enrolling a wiki-node, before a node becomes ready, when a statement or a proof is rewritten, or when the human asks whether a node and its Lean agree.
---

# Node review

A wiki-node is judged on two counts that are kept apart. The register count asks whether the statement is written in first-order-logic-styled natural language and the proof as a traditional argument, as `.agents/rules/prose.md` § Register states. The coverage count asks whether the body fully expresses the main declaration of every module it links, as `.agents/rules/wiki-node.md` § Coverage states, and whether the proof follows the argument of the Lean proof. One reviewer does not do both, because each count hides the faults of the other.

## Briefs

| Count | Brief |
| --- | --- |
| Register | [register.md](register.md) |
| Coverage | [coverage.md](coverage.md) |

Launch one subagent per count, in parallel, following the standing delegation preference of the human for the model. Each prompt is the brief, followed by:

- the absolute path of the vault on this machine, which the brief calls the vault;
- the absolute path of the wiki-node, or the draft text when it is not yet on disk;
- for coverage, the absolute path of every Lean module the node lists or will list in `lean`;
- whether the subagent reviews only or drafts a fix.

## The parent

1. Launch both subagents and merge their reports.
2. Apply fixes only when the human asked for edits. Prefer fixing the note, both for register and for most gaps of coverage. Committed Lean is not edited to fit a weak statement; a true fault on the Lean side is its own change, as `lean-workflow.md` § Enrollment states. A unit being migrated under `migrate-to-vault` is a new pair, so either side may be fixed until the unit is recorded in the ledger.
3. After a fix, run the subagent whose count failed again.
4. Set `ready` to `true` and leave `drafted` true, with its modules in `lean` and their headers naming it, only when both verdicts are pass.
5. While the migration skill `migrate-to-vault` exists, record every coverage verdict of a migrated node in its ledger, as that skill states.

## Enrolling a node

1. Draft the statement and run the register review.
2. Write the main Lean declaration to match it, skeleton first.
3. Run the coverage review and close its gaps.
4. When both pass and the module is complete, write the links on both sides, set `ready` to `true` and leave `drafted` true, and run the library check.

Motivation and history go into the node's `## _Remark_` or into `discussions/`; examples wait for the decision that `example-verification.md` records.
