---
name: node-review
description: Reviews a theory-node, or drafts one, on two separate counts, the register of its prose and its coverage of the linked Lean declarations, by two subagents with fixed briefs. Use it when enrolling a theory-node, before adding a mklib:link, when a statement or a proof is rewritten, or when the human asks whether a node and its Lean agree.
---

# Node review

A theory-node is judged on two counts that are kept apart. The register count asks whether the statement is written in first-order-logic-styled natural language and the proof as a traditional argument, as `.agents/rules/user/prose.md` § Register states. The coverage count asks whether the body fully expresses the main declaration of every module it links, as `.agents/rules/user/theory-node.md` § Coverage states, and whether the proof follows the argument of the Lean proof. One reviewer does not do both, because each count hides the faults of the other.

## Briefs

| Count | Brief |
| --- | --- |
| Register | [register.md](register.md) |
| Coverage | [coverage.md](coverage.md) |

Launch one subagent per count, in parallel, following the standing delegation preference of the human for the model. Each prompt is the brief, followed by:

- the absolute path of the page's `body.json` and the statement id, or the draft text when it is not yet on disk;
- for coverage, the absolute path of every Lean module the node links or will link;
- whether the subagent reviews only or drafts a fix.

## The parent

1. Launch both subagents and merge their reports.
2. Apply fixes only when the human asked for edits. Prefer fixing the page, both for register and for most gaps of coverage. Committed Lean is not edited to fit a weak statement; a true fault on the Lean side is its own change, as `lean-workflow.md` § Enrollment states.
3. After a fix, run the subagent whose count failed again.
4. Add `mklib:link` only when both verdicts are pass.
5. While `migrate-from-tex` exists, record every coverage verdict of a migrated node with its `reconcile.py --record-review`, as that skill states, so that a later edit of either side shows the review as stale.

## Enrolling a node

1. Draft the statement and run the register review.
2. Write the main Lean declaration to match it, skeleton first.
3. Run the coverage review and close its gaps.
4. When both pass and the module is complete, add the links on both sides and run the library check.

Motivation, history, and examples go into exposition outside the node.
