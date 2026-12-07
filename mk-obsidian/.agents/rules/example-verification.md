# Example verification

This rule states when an example is checked in Lean and how the check is kept apart from the enacted theory. An example is exposition, not a wiki-node.

## Where examples stand

The structure of a wiki-node, as `wiki-node.md` states it, has no section for examples, and the human has not yet decided where an example stands or how a note marks it as verified or out of scope. Until the human decides, no verification module is written, and an example met during the migration is reported to the human rather than carried over. The rules below bind verification modules once they exist.

## Status

| Status | Meaning | Action |
| --- | --- | --- |
| `verified` | The example can be expressed with the Lean API of wiki-nodes that are already enacted. | Write a module under `lean/MkLib/SetTheory/Verifications/` and mark both sides. |
| `out-of-scope` | A proof would need theory that is not enacted. | Mark the example only, with a reason, and write no Lean. |

## Rules

1. Do not enroll a wiki-node in order to unlock an example. Helpers stay inside the verification module.
2. If a verification seems to need only a small new wiki-node, ask the human first. Only after approval is that node enrolled, by the ordinary workflow of `lean-workflow.md`, and the example then verified.
3. The formal trees `lean/MkLib/SetTheory/Axioms/`, `lean/MkLib/SetTheory/Definitions/`, and `lean/MkLib/SetTheory/Theorems/` never import a module under `Verifications/`. A verification module may import those trees and other verification modules. `lean/lakefile.lean` enforces this at build time.
4. The barrel `lean/MkLib.lean` does not import verification modules. Lake still builds them, because the library globs every submodule of `MkLib`.
5. A verification module carries the header marker `mklib:example-verification status=verified node=<wiki-node path>`, never `mklib:link`, and contains no `sorry`.
