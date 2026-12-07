/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/q8ki6s82u3KYF-gWUUwCR

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.MemImpliesIsElement
import MkLib.SetTheory.Axioms.SchemaOfClassComprehension

namespace MkLib

def equivClassFormulaFor (R x : Class) (v : Fin 1 → Class) : Prop :=
  ∃ (hx : IsElement x) (hy : IsElement (v 0)), orderedPair x (v 0) hx hy ∈ R

theorem equivClassFormulaFor_iff (R x y : Class) :
    equivClassFormulaFor R x (Fin.cases y Fin.elim0) ↔
      ∃ (hx : IsElement x) (hy : IsElement y), orderedPair x y hx hy ∈ R := by
  simp [equivClassFormulaFor, Fin.cases]

/--
  Equivalence class of `x` under `R`: comprehension for $\psi(y) := \tuple{x,y} \in R$.

  Matches $\eqclass{x}{R} := \class{y : \tuple{x,y} \in R}$ in `the theory-node`.
-/
noncomputable def equivClass (R x : Class) : Class :=
  Classical.choose (schemaOfClassComprehension (n := 0) (equivClassFormulaFor R x) Fin.elim0)

theorem mem_equivClass_iff (R x y : Class) :
    y ∈ equivClass R x ↔ equivClassFormulaFor R x (Fin.cases y Fin.elim0) ∧ IsElement y :=
  Classical.choose_spec (schemaOfClassComprehension (n := 0) (equivClassFormulaFor R x) Fin.elim0) y

theorem mem_equivClass_iff' (R x y : Class) :
    y ∈ equivClass R x ↔ ∃ (hx : IsElement x) (hy : IsElement y), orderedPair x y hx hy ∈ R := by
  rw [mem_equivClass_iff, equivClassFormulaFor_iff]
  refine Iff.intro (fun h => h.1) (fun h => ⟨h, ?_⟩)
  obtain ⟨_, hy, _⟩ := h
  exact hy

end MkLib

notation "⟦" x "⟧_[" R "]" => MkLib.equivClass R x
