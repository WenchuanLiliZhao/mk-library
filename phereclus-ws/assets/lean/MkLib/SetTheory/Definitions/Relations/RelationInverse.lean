/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/SJHChPYHrrRlpOnTdGDyg

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Axioms.SchemaOfClassComprehension
import MkLib.SetTheory.Theorems.OrderedPairIsElement
import MkLib.SetTheory.Theorems.OrderedPairCharacterization

namespace MkLib

def relationInverseFormulaFor (R : Class) (v : Fin 1 → Class) : Prop :=
  ∃ x y, ∃ (hx : IsElement x) (hy : IsElement y),
    v 0 = orderedPair y x hy hx ∧ orderedPair x y hx hy ∈ R

theorem relationInverseFormulaFor_iff (R p : Class) :
    relationInverseFormulaFor R (Fin.cases p Fin.elim0) ↔
      ∃ x y, ∃ (hx : IsElement x) (hy : IsElement y),
        p = orderedPair y x hy hx ∧ orderedPair x y hx hy ∈ R := by
  simp [relationInverseFormulaFor, Fin.cases]

/--
  Inverse relation: comprehension for
  $\psi(p) := \exists x\,\exists y\,(p = \tuple{y,x} \land \tuple{x,y} \in R)$.

  Matches $R^{-1} := \class{\tuple{y,x} : \tuple{x,y} \in R}$ in `the theory-node`.
-/
noncomputable def relationInverse (R : Class) : Class :=
  Classical.choose (schemaOfClassComprehension (n := 0) (relationInverseFormulaFor R) Fin.elim0)

theorem mem_relationInverse_iff (R p : Class) :
    p ∈ relationInverse R ↔ relationInverseFormulaFor R (Fin.cases p Fin.elim0) ∧ IsElement p :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0) (relationInverseFormulaFor R) Fin.elim0) p

theorem mem_relationInverse_iff' (R p : Class) :
    p ∈ relationInverse R ↔
      ∃ x y, ∃ (hx : IsElement x) (hy : IsElement y),
        p = orderedPair y x hy hx ∧ orderedPair x y hx hy ∈ R := by
  rw [mem_relationInverse_iff, relationInverseFormulaFor_iff]
  refine Iff.intro (fun h => h.1) (fun h => ⟨h, ?_⟩)
  obtain ⟨_, _, _, _, rfl, _⟩ := h
  exact isElement_orderedPair _ _ _ _

/-- Membership in an inverse relation, stated directly on ordered pairs: `⟨a,b⟩ ∈ R⁻¹` iff
    `⟨b,a⟩ ∈ R`. This is the form used when reasoning about `IsFunction (relationInverse R)`. -/
theorem mem_relationInverse_iff'' (R : Class) {a b : Class} (ha : IsElement a) (hb : IsElement b) :
    orderedPair a b ha hb ∈ relationInverse R ↔ orderedPair b a hb ha ∈ R := by
  rw [mem_relationInverse_iff']
  constructor
  · rintro ⟨x, y, hx, hy, heq, hxy⟩
    obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff ha hb hy hx).mp heq
    exact hxy
  · intro hba
    exact ⟨b, a, hb, ha, rfl, hba⟩

end MkLib
