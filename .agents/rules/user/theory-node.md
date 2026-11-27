# Theory-nodes

This rule states what a theory-node is, how it pairs with Lean, where it stands in a notebook, and when it is complete. The page skill of Phereclus states the `statement` node itself. The comment syntax of a pairing is in `lean-link.md`, and the Lean side is governed by `lean-workflow.md` and `lean-trusted-base.md`.

## What a theory-node is

A theory-node is a `statement` whose `kind` is one of the kinds below. It is an enacted unit of the theory: it is stated in a page and checked in Lean.

| Kind | Role |
| --- | --- |
| `axiom` | A primitive assumption. |
| `definition` | An introduced concept or notation that the theory uses. |
| `theorem`, `lemma`, `corollary` | A derived result. |

Every other statement kind in `settings.json` is exposition and is not a theory-node. At present these are `notation`, `remark`, `example`, and `note`. Headings, paragraphs, lists, block formulas, and proofs are not theory-nodes either. A kind that is to become a theory-node, such as `proposition` or `problem`, is first added to `settings.json` and to the table above, and the human approves both changes.

## Identity

The anchor of a theory-node is `<notebook-id>/<statement-id>`. The statement id is drawn with the id grammar of the workspace skill and is unique in its notebook. It is never empty and never reused.

Do not delete a theory-node and write it again in order to change it. Edit the statement in place, so that its id, and with it every Lean anchor and every `statementRef`, survives. When a theory-node moves to another notebook, its anchor changes, and every Lean header that names it is updated in the same change.

## Pairing

Each theory-node pairs with one or more Lean modules under `assets/lean/MkLib/`, and each such module pairs with exactly one theory-node.

| Constraint | Rule |
| --- | --- |
| A theory-node | One `mklib:link lean=…` comment per Lean module it covers. |
| A paired Lean module | One `mklib:link node=…` line in its header, naming exactly one theory-node. |
| Helper lemmas in a paired module | Allowed, and not linked separately. |
| Forbidden | Two `node=` lines in one header; a theory-node that is finished but has no module; a paired module whose node is absent. |

The barrel `MkLib.lean`, workspace modules, companion API files, and verification modules are not paired. `lean-link.md` states the markers they carry instead.

The workspace modules are a closed list: `assets/lean/MkLib/Primitives.lean`, `assets/lean/MkLib/IsElement.lean`, and `assets/lean/MkLib/MemImpliesIsElement.lean`. They hold the primitives of the theory and the conventions of its logical setup, and they concern the whole workspace rather than any theory-node: every notebook may rely on them, and their header names the workspace itself. Prose may explain them, but such an explanation is not a link, and no page comment names them. A change to them is a review item of `lean-trusted-base.md`. Adding a module to this list needs the approval of the human, and the library check holds a copy of the list that is changed in the same change.

### Bundling

One theory-node may cover several Lean modules when the declarations are of the same kind, short, and genuinely parallel, as with injective, surjective, and bijective functions. Do not bundle declarations of different kinds, a declaration that needs its own proof or discussion, or concepts that are merely adjacent. A bundled node has one id, and its parts are not separately referable. Each linked module's declaration must still be recoverable from the body, for instance as one displayed formula per concept. When a bundled declaration later needs its own treatment, split it into its own theory-node and move its module's `node=` to the new id.

## Coverage

The body of a theory-node fully expresses the main declaration of every module it links: its quantifiers, its hypotheses, and its conclusion. Lean may encode proof conveniences, such as `Fin n`, `Classical.choose`, or guard hypotheses; the node states the mathematical content.

| The node expresses | The node need not express |
| --- | --- |
| The main declaration of each linked module | Proof scripts and tactics |
| Side conditions that belong to the claim, such as `\IsElement(x)` in comprehension | Helper lemmas in the same module |
| | Encoding details of Lean |
| | A lead-in of a definition that justifies the defining clause by citing an earlier theory-node |

The node and the main declaration are the same mathematical claim, and the agreement holds in both directions: everything the main declarations state is recoverable from the body, apart from an existence module attached as the next subsection states, and everything the body claims, apart from such a lead-in, is stated by a main declaration of a linked module. A lead-in counts as one only when each claim in it is attributed by a `statementRef` to an earlier theory-node. When they diverge, fix the side that is wrong before a link is added or kept, and say which side it was. No tool decides coverage; it is decided by reading, and the human has the last word.

### Existence that licenses a definition

A definition is often licensed by an existence proof, such as an application of class-comprehension that produces the class being named. Unless the necessity of that proof is itself under discussion, the proof is not written in the definition, and it is not a separate theory-node. The Lean module that carries the proof is paired with the definition. The definition's comments include one `mklib:link lean=…` for that module, and the module's header names the definition, as `lean-link.md` states. This attachment is not bundling: the existence module is not a second claim of the node. The body states the defining equation or biconditional. It does not restate the existence claim, and that claim is not part of the coverage agreement above. When the necessity of the existence proof is under discussion, the proof is its own theory-node, it stands before the definition, and its module is linked from that node.

## Order follows Lean dependencies

The reading order of theory-nodes follows the import graph of their modules. If module `B` imports module `A`, the node of `B` stands after the node of `A`. Reading order is the order of the sidebar, walked depth first, and within a page the order of its blocks. Across notebooks, a notebook may depend only on notebooks that the human has placed before it. Exposition may stand between nodes, but it may not move a node before something its module depends on. When a node moves, move its exposition and its proof with it, and check the order again.

## Naming of variables

In pages and in Lean, classes are written with uppercase `X`, `Y`, `Z`, including witness classes; members are lowercase `x`, `z`; formula parameters are \(x_1, \ldots, x_n\). In Lean, write `X Y : Class` and hypotheses `hX`, `hY`.

## Completion

A theory-node is complete when its statement is written, every module it covers has a complete proof that passes the trust audit, and the links stand on both sides. Until then it carries no `mklib:link` comment, and its module carries no `node=` line. A theory-node without a link is reported by the library check as unpaired; that report is a reminder, not a licence to formalize it without being asked.

## Prose-only notebooks

Every notebook of this workspace is enacted unless it is listed here. In a prose-only notebook, statements of every kind are prose: they carry no `mklib:` comment, no module is written for them, and copying one into an enacted notebook does not enact it.

| Notebook id | Title |
| --- | --- |
