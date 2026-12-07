/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/AGNPmqC8MDhJAl_8KD85C

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.CartesianProduct
import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Definitions.Relations.RelationFrom
import MkLib.MemImpliesIsElement
import MkLib.SetTheory.Axioms.SchemaOfClassComprehension
import MkLib.SetTheory.Theorems.OrderedPairCharacterization
import MkLib.SetTheory.Theorems.OrderedPairIsElement

namespace MkLib

def membershipRelationFormulaFor (X : Class) (v : Fin 1 → Class) : Prop :=
  ∃ x y, ∃ (hx : IsElement x) (hy : IsElement y),
    v 0 = orderedPair x y hx hy ∧ x ∈ X ∧ y ∈ X ∧ x ∈ y

theorem membershipRelationFormulaFor_iff (X p : Class) :
    membershipRelationFormulaFor X (Fin.cases p Fin.elim0) ↔
      ∃ x y, ∃ (hx : IsElement x) (hy : IsElement y),
        p = orderedPair x y hx hy ∧ x ∈ X ∧ y ∈ X ∧ x ∈ y := by
  simp [membershipRelationFormulaFor]

noncomputable def membershipRelationOn (X : Class) : Class :=
  Classical.choose
    (schemaOfClassComprehension (n := 0) (membershipRelationFormulaFor X) Fin.elim0)

theorem mem_membershipRelationOn_iff (X p : Class) :
    p ∈ membershipRelationOn X ↔
      membershipRelationFormulaFor X (Fin.cases p Fin.elim0) ∧ IsElement p :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0) (membershipRelationFormulaFor X) Fin.elim0) p

theorem mem_membershipRelationOn_iff' (X : Class) {x y : Class} (hxX : x ∈ X) (hyX : y ∈ X) :
    let hx := mem_implies_isElement x X hxX
    let hy := mem_implies_isElement y X hyX
    orderedPair x y hx hy ∈ membershipRelationOn X ↔ x ∈ y := by
  intro hx hy
  rw [mem_membershipRelationOn_iff, membershipRelationFormulaFor_iff]
  refine Iff.intro (fun h => ?_) (fun hxy => ?_)
  · obtain ⟨x', y', hx', hy', heq, _, _, hxy'⟩ := h.1
    obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hx hy hx' hy').mp heq
    exact hxy'
  · exact ⟨⟨_, _, _, _, rfl, hxX, hyX, hxy⟩, isElement_orderedPair _ _ _ _⟩

theorem isRelationFrom_membershipRelationOn (X : Class) :
    IsRelationFrom (membershipRelationOn X) X X := by
  intro p hp
  rw [mem_membershipRelationOn_iff, membershipRelationFormulaFor_iff] at hp
  obtain ⟨x, y, hx, hy, rfl, hxX, hyX, _⟩ := hp.1
  exact (mem_cartesianProduct_iff' X X (orderedPair x y hx hy)).mpr ⟨x, y, hx, hy, rfl, hxX, hyX⟩

end MkLib
