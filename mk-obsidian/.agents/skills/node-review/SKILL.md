---
name: node-review
description: Reviews a wiki-node, or drafts one, on two separate counts, its coverage of the linked Lean declarations and, for the passages an agent drafted, the register of its prose, by two subagents with fixed briefs. Use it when enrolling a wiki-node, before a node becomes ready, when a statement or a proof is rewritten, or when the human asks whether a node and its Lean agree.
---

# Node review

A wiki-node is judged on two counts that are kept apart, and the two counts are done by separate subagents. Coverage is judged as `.agents/rules/wiki-node.md` § Coverage states, and whether the statement and the proof agree with the Lean proof is judged as `.agents/rules/prose.md` § Agreement with Lean states. Register is judged as `.agents/rules/prose.md` § Default style states, and only on the passages an agent drafted. One reviewer does not do both, because each count hides the faults of the other.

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
2. A finding marked protected is not fixed. Write a report for those findings, as `.agents/rules/reports.md` states, and leave the passages as they are. Only coverage marks a finding protected, because register does not judge a passage of the human.
3. Apply other fixes only when the human asked for edits. Prefer fixing the note, both for register and for most gaps of coverage. Committed Lean is not edited to fit a weak statement; a true fault on the Lean side is its own change, as `lean-workflow.md` § Enrollment states. A unit being migrated under `migrate-to-vault` is a new pair, so either side may be fixed until the unit is recorded in the ledger.
4. After a fix, run the subagent whose count failed again.
5. Set `ready` to `true` and leave `drafted` true, with its modules in `lean` and their headers naming it, only when both verdicts are pass, or when the only failures are protected findings that the human has kept.
6. While the migration skill `migrate-to-vault` exists, record every coverage verdict of a migrated node in its ledger, as that skill states.

## Enrolling a node

1. Draft the statement and run the register review.
2. Write the main Lean declaration to match it, skeleton first.
3. Run the coverage review and close its gaps.
4. When both pass and the module is complete, write the links on both sides, set `ready` to `true` and leave `drafted` true, and run the library check.

Motivation and history are handled as `.agents/rules/prose.md` § Register states, and examples wait for the decision that `example-verification.md` records.
