# Handoff: embedding merged into injection

Embedding is no longer its own note or its own Lean definition. The word lives in the convention of the injection note, and Lean reads it as the existence of an injection. Equipotent is handled the same way on the bijection module: a comment only, with no definition.

## Notes

`wiki-nodes/set-theory/embedding.md` is deleted. Its aliases (`embeds into`, `embed into`, `embedding`, and the rest) stand on `wiki-nodes/set-theory/injective.md`. The convention there says that $X$ embeds into $Y$, written $X \Embedto Y$, when there is an injection from $X$ to $Y$.

Every wikilink that pointed at `embedding` now points at `injective`, with the same display text. The notes touched are the axiom of limitation of size, the subset of a set, Cantor’s theorem, embedding is transitive, the replacement theorem, and the Schröder–Bernstein theorem.

`review/set-theory.md` no longer lists Embedding. The later items of Functions are renumbered. Injection gained a convention, so its reviewed and published boxes are clear.

## Lean

`lean/MkLib/SetTheory/Definitions/Functions/EmbedsInto.lean` is deleted, and the barrel no longer imports it. There is no `embedsInto`.

`Injective.lean` carries a header comment: in the note, “$X$ embeds into $Y$” means `∃ f, IsFunctionFrom f X Y ∧ IsInjective f`. `Bijective.lean` carries the corresponding comment for equipotent: “$X$ and $Y$ are equipotent” means `∃ f, IsBijectiveFrom f X Y`.

Former uses of `embedsInto` are that existential.

| Module | What changed |
| --- | --- |
| `Axioms/LimitationOfSize.lean` | The axiom and its two theorems use the existential. The theorems are `not_isElement_of_injection_from_universe` and `injection_from_universe_of_not_isElement`. |
| `Theorems/EmbedsIntoTransitive.lean` | `exists_injection_trans`. The file name is unchanged, because the note is still Embedding Is Transitive. |
| `Theorems/SubsetOfElement.lean` | `injection_of_codomain_subset`. |
| `Theorems/CantorTheorem.lean` | `exists_injection_singletonIntoPowerMap`. `cantor_theorem` denies an injection from the power class into $X$. |
| `Theorems/SchroederBernstein.lean` | `schroeder_bernstein` takes the two existentials. |

Those modules built. The library check, apart from the pre-existing `Untitled.md`, does not report this merge.
