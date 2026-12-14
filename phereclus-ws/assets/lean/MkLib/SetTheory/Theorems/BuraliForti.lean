/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/PdIaAQkH_Q7L99O7jdWqe

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Relations.MembershipRelationOn
import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Definitions.Ordinals.OrdinalNumber
import MkLib.SetTheory.Theorems.ClassOfOrdinalsIsTransitive
import MkLib.SetTheory.Theorems.NoOrdinalContainsItself
import MkLib.SetTheory.Theorems.OrderedPairCharacterization
import MkLib.SetTheory.Theorems.OrdinalMembershipHelpers
import MkLib.SetTheory.Theorems.OrdinalsAreComparable
import MkLib.SetTheory.Theorems.OrdinalsClassWellFounded

namespace MkLib

/-! Local copies of the $(\ordinals,\in)$-ordering facts used by Burali–Forti.
These also appear later in `TransfiniteRecursion`, but that module is not a dependency
of this theorem. -/

private theorem components_of_mem_membershipOn_ordinals {x y : Class}
    (hx : IsElement x) (hy : IsElement y)
    (h : orderedPair x y hx hy ∈ membershipRelationOn ordinals) :
    x ∈ ordinals ∧ y ∈ ordinals ∧ x ∈ y := by
  rcases (mem_membershipRelationOn_iff ordinals (orderedPair x y hx hy)).mp h with ⟨hform, _⟩
  rcases hform with ⟨x', y', hx', hy', heq, hxX, hyX, hxy⟩
  obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hx hy hx' hy').mp heq
  exact ⟨hxX, hyX, hxy⟩

private theorem mem_left_of_pair_mem_membershipOn_ordinals {x y : Class}
    (hx : IsElement x) (hy : IsElement y)
    (hxy : orderedPair x y hx hy ∈ membershipRelationOn ordinals) : x ∈ ordinals :=
  (components_of_mem_membershipOn_ordinals hx hy hxy).1

private theorem mem_right_of_pair_mem_membershipOn_ordinals {x y : Class}
    (hx : IsElement x) (hy : IsElement y)
    (hxy : orderedPair x y hx hy ∈ membershipRelationOn ordinals) : y ∈ ordinals :=
  (components_of_mem_membershipOn_ordinals hx hy hxy).2.1

private theorem ordinals_isStrictOrderingOn :
    IsStrictOrderingOn (membershipRelationOn ordinals) ordinals := by
  refine ⟨isRelationFrom_membershipRelationOn ordinals, ?_, ?_⟩
  · intro x y hxX hyX hx hy hxy hyx
    have hxy' := (components_of_mem_membershipOn_ordinals hx hy hxy).2.2
    have hyx' := (components_of_mem_membershipOn_ordinals hy hx hyx).2.2
    exact absurd hyx' (not_mem_of_mem_isOrdinal ((mem_ordinals_iff' y).mp hyX) hxy')
  · intro x y z hx hy hz hxy hyz
    have hxy' := (components_of_mem_membershipOn_ordinals hx hy hxy).2.2
    have hyz' := (components_of_mem_membershipOn_ordinals hy hz hyz).2.2
    have hxX := mem_left_of_pair_mem_membershipOn_ordinals hx hy hxy
    have hzX := mem_right_of_pair_mem_membershipOn_ordinals hy hz hyz
    have hzOrd := (mem_ordinals_iff' z).mp hzX
    have hxz : x ∈ z := hzOrd.2.1 y hyz' x hxy'
    exact (mem_membershipRelationOn_iff' ordinals hxX hzX).mpr hxz

private theorem ordinals_isWellFoundedOn :
    IsWellFoundedOn (membershipRelationOn ordinals) ordinals := by
  refine ⟨isRelationFrom_membershipRelationOn ordinals, ?_⟩
  intro Y hY hne
  obtain ⟨α, hαY, hmin⟩ := ordinals_class_wellFounded hY hne
  refine ⟨α, hαY, fun β hβY => ?_⟩
  rcases hmin hβY with hαβ | heq
  · left
    exact (mem_membershipRelationOn_iff' ordinals (hY α hαY) (hY β hβY)).mpr hαβ
  · right
    exact heq

private theorem ordinals_isStrictTotalOrderingOn :
    IsStrictTotalOrderingOn (membershipRelationOn ordinals) ordinals := by
  refine ⟨ordinals_isStrictOrderingOn, ?_⟩
  intro x y hx hy hne
  rcases ordinals_are_comparable x ((mem_ordinals_iff' x).mp hx) y ((mem_ordinals_iff' y).mp hy) with
      hxy | heq | hyx
  · exact Or.inl ((mem_membershipRelationOn_iff' ordinals hx hy).mpr hxy)
  · exact absurd heq hne
  · exact Or.inr ((mem_membershipRelationOn_iff' ordinals hy hx).mpr hyx)

private theorem ordinals_isWellOrderedByMembershipOn :
    IsWellOrderedByMembershipOn ordinals :=
  ⟨ordinals_isStrictOrderingOn, ordinals_isStrictTotalOrderingOn, ordinals_isWellFoundedOn⟩

private theorem isOrdinal_ordinals_of_isElement (hOrdElem : IsElement ordinals) : IsOrdinal ordinals :=
  ⟨hOrdElem, ordinals_isTransitiveClass, ordinals_isWellOrderedByMembershipOn⟩

theorem burali_forti : ¬ IsElement ordinals := by
  intro hOrdElem
  have hOrd := isOrdinal_ordinals_of_isElement hOrdElem
  exact not_mem_self_of_isOrdinal hOrd ((mem_ordinals_iff' ordinals).mpr hOrd)

end MkLib
