/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/_wmx2OeeJxN8eJRCQu08V
-/

import MkLib.SetTheory.Axioms.Extensionality
import MkLib.SetTheory.Axioms.SchemaOfClassComprehension

namespace MkLib

/-- The class produced by comprehension is unique. -/
theorem schemaOfClassComprehension_unique {n : Nat}
    (φ : (Fin (n + 1) → Class) → Prop) (params : Fin n → Class)
    {X Y : Class}
    (hX : ∀ x, x ∈ X ↔ φ (Fin.cases x params) ∧ IsElement x)
    (hY : ∀ x, x ∈ Y ↔ φ (Fin.cases x params) ∧ IsElement x) :
    X = Y :=
  extensionality fun x => (hX x).trans (hY x).symm

end MkLib
