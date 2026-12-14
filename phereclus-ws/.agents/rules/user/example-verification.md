# Example verification

This rule states when an example is checked in Lean and how the check is kept apart from the enacted theory. An example is a statement of kind `example`; it is exposition, not a theory-node.

## Status

| Status | Meaning | Action |
| --- | --- | --- |
| `verified` | The example can be expressed with the Lean API of theory-nodes that are already enacted. | Write a module under `assets/lean/MkLib/SetTheory/Verifications/` and mark both sides. |
| `out-of-scope` | A proof would need theory that is not enacted. | Mark the example only, with a reason, and write no Lean. |

The comment forms are stated in `lean-link.md`.

## Rules

1. Do not enroll a theory-node in order to unlock an example. Helpers stay inside the verification module.
2. If a verification seems to need only a small new theory-node, ask the human first. Only after approval is that node enrolled, by the ordinary workflow of `lean-workflow.md`, and the example then verified.
3. The formal trees `MkLib/SetTheory/Axioms/`, `MkLib/SetTheory/Definitions/`, and `MkLib/SetTheory/Theorems/` never import a module under `Verifications/`. A verification module may import those trees and other verification modules.
4. The barrel `MkLib.lean` does not import verification modules. Lake still builds them, because the library globs every submodule of `MkLib`.
5. A verification module carries `mklib:example-verification`, never `mklib:link`, and contains no `sorry`.

## Workflow

1. Read the example and decide its status against the enacted API only.
2. If it is out of scope, add the comment to the example and stop.
3. If it is verified, write the module, mark both sides, and run the library check and the trust audit.
4. If a new theory-node seems necessary, stop and ask the human.
