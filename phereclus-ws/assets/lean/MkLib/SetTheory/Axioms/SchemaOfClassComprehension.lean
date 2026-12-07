/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/RdYkk6KGYNgYBEl6KlcPc

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.MemImpliesIsElement

namespace MkLib

/--
  Class comprehension with parameters.

  Textbook schema: `∀ x₁ … ∀ xₙ ∃ y ∀ x (x ∈ y ↔ (φ(x, x₁, …, xₙ) ∧ IsElement x))`.
  Lean encodes `φ` second-order; `Fin.cases x params` supplies `(x, x₁, …, xₙ)`.
-/
axiom schemaOfClassComprehension {n : Nat} (φ : (Fin (n + 1) → Class) → Prop) :
    ∀ (params : Fin n → Class),
      ∃ Y : Class, ∀ x, x ∈ Y ↔ φ (Fin.cases x params) ∧ IsElement x

end MkLib
