/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/LCcTukIxlCB2hm2RBleyy

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.MemImpliesIsElement
import MkLib.SetTheory.Axioms.SchemaOfClassComprehension

namespace MkLib

def domainFormulaFor (R : Class) (v : Fin 1 → Class) : Prop :=
  ∃ y, ∃ (hx : IsElement (v 0)) (hy : IsElement y),
    orderedPair (v 0) y hx hy ∈ R

theorem domainFormulaFor_iff (R x : Class) :
    domainFormulaFor R (Fin.cases x Fin.elim0) ↔
      ∃ y, ∃ (hx : IsElement x) (hy : IsElement y), orderedPair x y hx hy ∈ R := by
  simp [domainFormulaFor, Fin.cases]

/--
  Domain: comprehension for $\psi(x) := \exists y\,(\tuple{x,y} \in R)$.

  Matches $\dom(R) := \class{x : \exists y\,(\tuple{x,y} \in R)}$ in `the theory-node`.
-/
noncomputable def relationDomain (R : Class) : Class :=
  Classical.choose (schemaOfClassComprehension (n := 0) (domainFormulaFor R) Fin.elim0)

theorem mem_relationDomain_iff (R x : Class) :
    x ∈ relationDomain R ↔ domainFormulaFor R (Fin.cases x Fin.elim0) ∧ IsElement x :=
  Classical.choose_spec (schemaOfClassComprehension (n := 0) (domainFormulaFor R) Fin.elim0) x

theorem mem_relationDomain_iff' (R x : Class) :
    x ∈ relationDomain R ↔ ∃ y, ∃ (hx : IsElement x) (hy : IsElement y), orderedPair x y hx hy ∈ R := by
  rw [mem_relationDomain_iff, domainFormulaFor_iff]
  refine Iff.intro (fun h => h.1) (fun h => ⟨h, ?_⟩)
  obtain ⟨_, hx, _, _⟩ := h
  exact hx

end MkLib

notation "dom " R => MkLib.relationDomain R
