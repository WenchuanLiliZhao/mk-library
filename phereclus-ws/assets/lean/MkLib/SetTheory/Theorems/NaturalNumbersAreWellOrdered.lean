/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/eRkU_TABslc5u6tqN2FeA

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Classes.EmptyClass
import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.MemImpliesIsElement
import MkLib.SetTheory.Definitions.Relations.MembershipRelationOn
import MkLib.SetTheory.Axioms.Foundation
import MkLib.SetTheory.Definitions.Numbers.NaturalNumber
import MkLib.SetTheory.Definitions.Orderings.WellOrderedByMembership
import MkLib.SetTheory.Theorems.NaturalNumberClassIsTransitive
import MkLib.SetTheory.Theorems.NaturalNumbersAreTransitive
import MkLib.SetTheory.Theorems.RegularityOfMembershipOnNaturalNumbers
import MkLib.SetTheory.Theorems.TrichotomyForNaturalNumbers
import MkLib.SetTheory.Theorems.ZeroIsMinimalInNaturalNumbers

namespace MkLib

private theorem components_of_mem_membershipRelationOn {X x y : Class}
    (hx : IsElement x) (hy : IsElement y)
    (h : orderedPair x y hx hy ∈ membershipRelationOn X) :
    x ∈ X ∧ y ∈ X ∧ x ∈ y := by
  rcases (mem_membershipRelationOn_iff X (orderedPair x y hx hy)).mp h with ⟨hform, _⟩
  rw [membershipRelationFormulaFor_iff] at hform
  obtain ⟨x', y', hx', hy', heq, hxX, hyX, hxy⟩ := hform
  obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hx hy hx' hy').mp heq
  exact ⟨hxX, hyX, hxy⟩

private theorem exists_minimal_mem_naturalNumbers_subset {Y : Class}
    (hY : Y ⊆ naturalNumbers) {n : Class} (hn : n ∈ naturalNumbers) (hnY : n ∈ Y) :
    ∃ x, x ∈ Y ∧ ∀ ⦃z⦄ (_ : z ∈ Y), x ∈ z ∨ x = z := by
  have h :=
    epsilon_induction
      (φ := fun w =>
        ∀ (Y : Class), Y ⊆ naturalNumbers → w ∈ Y →
          ∃ x, x ∈ Y ∧ ∀ z, z ∈ Y → x ∈ z ∨ x = z)
      (by
        intro w _ ih Y hY hwY
        by_cases hmin : ∀ z ∈ Y, w ∈ z ∨ w = z
        · exact ⟨w, hwY, hmin⟩
        · rcases Classical.not_forall.mp hmin with ⟨z, hzneg⟩
          rcases Classical.not_imp.mp hzneg with ⟨hzY, hnot⟩
          rcases (trichotomy_for_naturalNumbers (hm := hY w hwY) (hn := hY z hzY)).1 with
            hwz | heqw | hzw
          · exact absurd (Or.inl hwz) hnot
          · exact absurd (Or.inr heqw) hnot
          · exact ih z hzw Y hY hzY)
  exact h n (isElement_of_mem_naturalNumbers hn) Y hY hnY

theorem naturalNumbers_are_wellOrderedByMembership :
    IsWellOrderedByMembershipOn naturalNumbers := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨isRelationFrom_membershipRelationOn naturalNumbers, ?_, ?_⟩
    · intro x y hx hy _ _
      intro hxy hyx
      have hxy' := (mem_membershipRelationOn_iff' naturalNumbers hx hy).mp hxy
      have hyx' := (mem_membershipRelationOn_iff' naturalNumbers hy hx).mp hyx
      exact not_mem_mutual_of_mem_naturalNumbers
        (naturalNumberClass_isTransitive hy hxy')
        (naturalNumberClass_isTransitive hx hyx')
        ⟨hxy', hyx'⟩
    · intro x y z hx hy hz hxy hyz
      rcases components_of_mem_membershipRelationOn hx hy hxy with ⟨_, hyN, hxy'⟩
      rcases components_of_mem_membershipRelationOn hy hz hyz with ⟨_, hzN, hyz'⟩
      exact (mem_membershipRelationOn_iff' naturalNumbers
        (naturalNumberClass_isTransitive hyN hxy') hzN).mpr
        (naturalNumbers_are_transitive z hzN y hyz' x hxy')
  · refine ⟨?_, ?_⟩
    · refine ⟨isRelationFrom_membershipRelationOn naturalNumbers, ?_, ?_⟩
      · intro x y hx hy _ _
        intro hxy hyx
        have hxy' := (mem_membershipRelationOn_iff' naturalNumbers hx hy).mp hxy
        have hyx' := (mem_membershipRelationOn_iff' naturalNumbers hy hx).mp hyx
        exact not_mem_mutual_of_mem_naturalNumbers
          (naturalNumberClass_isTransitive hy hxy')
          (naturalNumberClass_isTransitive hx hyx')
          ⟨hxy', hyx'⟩
      · intro x y z hx hy hz hxy hyz
        rcases components_of_mem_membershipRelationOn hx hy hxy with ⟨_, hyN, hxy'⟩
        rcases components_of_mem_membershipRelationOn hy hz hyz with ⟨_, hzN, hyz'⟩
        exact (mem_membershipRelationOn_iff' naturalNumbers
          (naturalNumberClass_isTransitive hyN hxy') hzN).mpr
          (naturalNumbers_are_transitive z hzN y hyz' x hxy')
    · intro x y hx hy heq
      rcases (trichotomy_for_naturalNumbers (hm := hx) (hn := hy)).1 with hxy | heq' | hyx
      · left
        exact (mem_membershipRelationOn_iff' naturalNumbers hx hy).mpr hxy
      · exact absurd heq' heq
      · right
        exact (mem_membershipRelationOn_iff' naturalNumbers hy hx).mpr hyx
  · refine ⟨isRelationFrom_membershipRelationOn naturalNumbers, ?_⟩
    intro Y hY hne
    obtain ⟨n, hn⟩ := hne
    have hnN : n ∈ naturalNumbers := hY n hn
    obtain ⟨x, hxY, hmin⟩ := exists_minimal_mem_naturalNumbers_subset hY hnN hn
    refine ⟨x, hxY, fun z hz => ?_⟩
    rcases hmin hz with h | h
    · left
      exact (mem_membershipRelationOn_iff' naturalNumbers (hY x hxY) (hY z hz)).mpr h
    · right
      exact h

end MkLib
