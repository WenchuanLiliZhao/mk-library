/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/B8x8pQw9WOprnXZtgWo2I

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Axioms.SchemaOfClassComprehension

namespace MkLib

def russellFormula (v : Fin 1 → Class) : Prop :=
  v 0 ∉ v 0

theorem russellFormula_iff (x : Class) :
    russellFormula (Fin.cases x Fin.elim0) ↔ x ∉ x := by
  simp [russellFormula]

/-- The Russell class `{x : x ∉ x}`, built via comprehension, is not itself an element:
    the `IsElement` guard in the schema is exactly what blocks the paradox. -/
theorem russellClass_not_element :
    ∃ R : Class, (∀ x, x ∈ R ↔ x ∉ x ∧ IsElement x) ∧ ¬ IsElement R := by
  obtain ⟨R, hR⟩ := schemaOfClassComprehension (n := 0) russellFormula Fin.elim0
  have hR' : ∀ x, x ∈ R ↔ x ∉ x ∧ IsElement x := fun x => by
    simpa [russellFormula_iff] using hR x
  refine ⟨R, hR', fun hElem => ?_⟩
  have hRR : R ∈ R ↔ R ∉ R := by simpa [hElem] using hR' R
  have hnp : R ∉ R := fun h => hRR.mp h h
  exact hnp (hRR.mpr hnp)

end MkLib
