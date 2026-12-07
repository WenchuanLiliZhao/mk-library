/-
  mklib:link node=wiki-nodes/set-theory/universal-class.md
-/

import MkLib.SetTheory.Axioms.SchemaOfClassComprehension

namespace MkLib

def universeClassFormula (v : Fin 1 → Class) : Prop :=
  IsElement (v 0)

/-- Comprehension with $\phi(x) := \isElement(x)$ yields a class of all sets. -/
theorem universeClass_exists : ∃ X : Class, ∀ x, x ∈ X ↔ IsElement x := by
  obtain ⟨X, hX⟩ := schemaOfClassComprehension (n := 0) universeClassFormula Fin.elim0
  refine ⟨X, fun x => ?_⟩
  constructor
  · intro hx
    exact ((hX x).mp hx).2
  · intro hx
    exact (hX x).mpr ⟨hx, hx⟩

end MkLib
