/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/voriq57zCz9HEJhIgaru_
-/

import MkLib.SetTheory.Axioms.SchemaOfClassComprehension

namespace MkLib

abbrev ClassHasNoMembers (X : Class) : Prop :=
  ∀ x, x ∉ X

def emptyClassFormula (v : Fin 1 → Class) : Prop :=
  v 0 ≠ v 0

theorem emptyClassFormula_iff (x : Class) :
    emptyClassFormula (Fin.cases x Fin.elim0) ↔ x ≠ x := by
  simp [emptyClassFormula]

/-- Comprehension with $\phi(x) := x \ne x$ yields a class with no members. -/
theorem emptyClass_exists : ∃ X : Class, ClassHasNoMembers X := by
  obtain ⟨X, hX⟩ := schemaOfClassComprehension (n := 0) emptyClassFormula Fin.elim0
  refine ⟨X, fun x hx => ?_⟩
  have ⟨hne, _⟩ := (hX x).mp hx
  exact hne rfl

end MkLib
