/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/WTqCnw-4kpqtmeMFhAIEN

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Axioms.SchemaOfClassComprehension

namespace MkLib

def powerClassFormulaFor (X : Class) (v : Fin 1 → Class) : Prop :=
  IsElement (v 0) ∧ v 0 ⊆ X

theorem powerClassFormulaFor_iff (X S : Class) :
    powerClassFormulaFor X (Fin.cases S Fin.elim0) ↔ IsElement S ∧ S ⊆ X := by
  simp [powerClassFormulaFor]

/--
  Power class: comprehension for $\phi(S) := \isElement(S) \land S \subseteq X$ with $X$ fixed in the family.

  Matches $\power{X} := \class{S : S \subseteq X \land \isElement(S)}$ in `the theory-node`.
-/
noncomputable def powerClass (X : Class) : Class :=
  Classical.choose (schemaOfClassComprehension (n := 0) (powerClassFormulaFor X) Fin.elim0)

theorem mem_powerClass_iff (X S : Class) :
    S ∈ powerClass X ↔ powerClassFormulaFor X (Fin.cases S Fin.elim0) ∧ IsElement S := by
  simpa [powerClass] using
    Classical.choose_spec (schemaOfClassComprehension (n := 0) (powerClassFormulaFor X) Fin.elim0) S

theorem mem_powerClass_iff' (X S : Class) :
    S ∈ powerClass X ↔ IsElement S ∧ S ⊆ X := by
  rw [mem_powerClass_iff, powerClassFormulaFor_iff]
  constructor
  · intro ⟨hform, _⟩
    exact hform
  · intro hform
    exact ⟨hform, hform.1⟩

end MkLib

notation "𝒫" X => MkLib.powerClass X
