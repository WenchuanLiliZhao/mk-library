/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/pciSauD-66JZJwP5vwqVh

  Coverage failed. The displayed equation applies G to the restriction of F to alpha. The main
  declaration applies G to the restriction to the initial segment of alpha. Identifying alpha
  with that segment is a helper. The coverage review is stale: the statement changed since the
  review.
-/

import MkLib.SetTheory.Axioms.Extensionality
import MkLib.SetTheory.Definitions.Ordinals.OrdinalNumber
import MkLib.SetTheory.Definitions.Recursion.WellOrderRecursionApproximation
import MkLib.SetTheory.Theorems.ClassOfOrdinalsIsTransitive
import MkLib.SetTheory.Theorems.NoOrdinalContainsItself
import MkLib.SetTheory.Theorems.NoOrdinalIsomorphicToInitialSegment
import MkLib.SetTheory.Theorems.OrderedPairCharacterization
import MkLib.SetTheory.Theorems.OrdinalsClassWellFounded
import MkLib.SetTheory.Theorems.WellOrderRecursion
import MkLib.SetTheory.Definitions.PairsAndProducts.CartesianProduct
import MkLib.SetTheory.Definitions.Functions.FunctionFrom
import MkLib.SetTheory.Definitions.Orderings.InitialSegment
import MkLib.SetTheory.Definitions.Functions.FunctionFromInto
import MkLib.SetTheory.Definitions.PairsAndProducts.MemRelPair
import MkLib.SetTheory.Definitions.Relations.MembershipRelationOn
import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Definitions.Relations.RelationDomain
import MkLib.SetTheory.Definitions.Classes.UniversalClass
import MkLib.SetTheory.Definitions.Orderings.WellFounded

namespace MkLib

/-! ### Hypotheses for recursion along $(\ordinals, \in)$ -/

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

theorem initialSegment_membershipOn_ordinals_eq {a : Class} (ha : a ∈ ordinals) :
    initialSegment (membershipRelationOn ordinals) ordinals a = a := by
  have haOrd : IsOrdinal a := (mem_ordinals_iff' a).mp ha
  apply extensionality
  intro x
  constructor
  · intro hx
    rcases (mem_initialSegment_iff (membershipRelationOn ordinals) ordinals a x).mp hx with
      ⟨⟨hxOrd, ⟨_, _, hp⟩⟩, _⟩
    rcases (mem_membershipRelationOn_iff' ordinals hxOrd ha).mp hp with hxa
    exact hxa
  · intro hxa
    have hxOrd : x ∈ ordinals :=
      ordinals_isTransitiveClass a ha x hxa
    refine (mem_initialSegment_iff' (membershipRelationOn ordinals) ordinals a
      (hxX := hxOrd)).mpr ?_
    refine ⟨mem_implies_isElement x ordinals hxOrd, haOrd.1,
      (mem_membershipRelationOn_iff' ordinals hxOrd ha).mpr hxa⟩

theorem ordinals_isSetLikeWellOrder :
    IsSetLikeWellOrder (membershipRelationOn ordinals) ordinals := by
  intro a ha
  rw [initialSegment_membershipOn_ordinals_eq ha]
  exact (mem_ordinals_iff' a).mp ha |>.1

theorem ordinals_isStrictOrderingOn :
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
    have hyX := mem_right_of_pair_mem_membershipOn_ordinals hx hy hxy
    have hzX := mem_right_of_pair_mem_membershipOn_ordinals hy hz hyz
    have hzOrd := (mem_ordinals_iff' z).mp hzX
    have hxz : x ∈ z := hzOrd.2.1 y hyz' x hxy'
    exact (mem_membershipRelationOn_iff' ordinals hxX hzX).mpr hxz

theorem ordinals_isWellFoundedOn :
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

noncomputable def transfiniteRecUnion (G : Class) : Class :=
  wellOrderRecUnion (membershipRelationOn ordinals) ordinals G

theorem transfiniteRecursion (G : Class) (hG : IsFunctionFromInto G universeClass universeClass) :
    IsFunctionFrom (transfiniteRecUnion G) ordinals universeClass ∧
      relationDomain (transfiniteRecUnion G) = ordinals ∧
    (∀ α (_hα : α ∈ ordinals),
      ∃ y, ∃ (hy : y ∈ universeClass),
        ∃ (hRel : IsElement (relRestrict (transfiniteRecUnion G)
            (initialSegment (membershipRelationOn ordinals) ordinals α))),
          memRelPair G (relRestrict (transfiniteRecUnion G)
              (initialSegment (membershipRelationOn ordinals) ordinals α)) y hRel
            (mem_implies_isElement y universeClass hy) ∧
          memRelPair (transfiniteRecUnion G) α y (mem_implies_isElement α ordinals _hα)
            (mem_implies_isElement y universeClass hy)) ∧
    (∀ f, IsFunctionFrom f ordinals universeClass → relationDomain f = ordinals →
      (∀ α (_hα : α ∈ ordinals),
        ∃ y, ∃ (hy : y ∈ universeClass),
          ∃ (hRel : IsElement (relRestrict f
              (initialSegment (membershipRelationOn ordinals) ordinals α))),
            memRelPair G (relRestrict f
                (initialSegment (membershipRelationOn ordinals) ordinals α)) y hRel
              (mem_implies_isElement y universeClass hy) ∧
            memRelPair f α y (mem_implies_isElement α ordinals _hα)
              (mem_implies_isElement y universeClass hy)) →
        f = transfiniteRecUnion G) := by
  simp only [transfiniteRecUnion]
  exact @wellOrderRecursion (membershipRelationOn ordinals) ordinals G
    ordinals_isSetLikeWellOrder ordinals_isStrictOrderingOn ordinals_isWellFoundedOn hG

end MkLib
