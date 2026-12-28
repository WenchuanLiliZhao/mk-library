/-
  mklib:link node=wiki-nodes/set-theory/relation-induced-by-a-strict-ordering-is-an-ordering.md
-/

import MkLib.SetTheory.Definitions.RelationProperties.Antisymmetric
import MkLib.SetTheory.Definitions.RelationProperties.Reflexive
import MkLib.SetTheory.Definitions.RelationProperties.Transitive
import MkLib.SetTheory.Definitions.PairsAndProducts.CartesianProduct
import MkLib.SetTheory.Definitions.Orderings.Ordering
import MkLib.SetTheory.Definitions.Orderings.RelationInduced
import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Definitions.Relations.RelationFrom
import MkLib.SetTheory.Definitions.Orderings.StrictOrdering
import MkLib.SetTheory.Theorems.OrderedPairCharacterization

namespace MkLib

private theorem mem_left_of_pair_in {R X : Class} (hfrom : IsRelationFrom R X X) {x y : Class}
    (hx : IsElement x) (hy : IsElement y) (hxy : orderedPair x y hx hy ∈ R) : x ∈ X := by
  obtain ⟨x', y', hx', hy', heq, hxX, _⟩ := (mem_cartesianProduct_iff' X X _).mp (hfrom hxy)
  obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hx hy hx' hy').mp heq
  exact hxX

private theorem mem_right_of_pair_in {R X : Class} (hfrom : IsRelationFrom R X X) {x y : Class}
    (hx : IsElement x) (hy : IsElement y) (hxy : orderedPair x y hx hy ∈ R) : y ∈ X := by
  obtain ⟨x', y', hx', hy', heq, _, hyX⟩ := (mem_cartesianProduct_iff' X X _).mp (hfrom hxy)
  obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hx hy hx' hy').mp heq
  exact hyX

theorem isRelationFrom_relationInducedBy (prec X : Class) :
    IsRelationFrom (relationInducedBy prec X) X X := by
  intro p hp
  rcases (mem_relationInducedBy_iff prec X p).mp hp with ⟨hform, _⟩
  rcases hform with ⟨_, _, _, _, rfl, hxX, hyX, _⟩
  exact (mem_cartesianProduct_iff' X X _).mpr ⟨_, _, _, _, rfl, hxX, hyX⟩

private theorem isReflexiveOn_relationInducedBy (prec X : Class) :
    IsReflexiveOn (relationInducedBy prec X) X := by
  refine ⟨isRelationFrom_relationInducedBy prec X, ?_⟩
  intro x hxX
  exact (mem_relationInducedBy_iff' prec X hxX hxX).mpr (Or.inr rfl)

private theorem isTransitive_relationInducedBy {prec X : Class}
    (hstrict : IsStrictOrderingOn prec X) :
    IsTransitive (relationInducedBy prec X) X := by
  refine ⟨isRelationFrom_relationInducedBy prec X, ?_⟩
  intro x y z hx hy hz hxy hyz
  have hxX : x ∈ X :=
    mem_left_of_pair_in (isRelationFrom_relationInducedBy prec X) hx hy hxy
  have hyX : y ∈ X :=
    mem_right_of_pair_in (isRelationFrom_relationInducedBy prec X) hx hy hxy
  have hzX : z ∈ X :=
    mem_right_of_pair_in (isRelationFrom_relationInducedBy prec X) hy hz hyz
  rcases (mem_relationInducedBy_iff' prec X hxX hyX).mp hxy with hxyPrec | hxyEq
  · rcases (mem_relationInducedBy_iff' prec X hyX hzX).mp hyz with hyzPrec | hyzEq
    · have hxzPrec : orderedPair x z hx hz ∈ prec :=
        hstrict.2.2.2 hx hy hz hxyPrec hyzPrec
      exact (mem_relationInducedBy_iff' prec X hxX hzX).mpr (Or.inl hxzPrec)
    · subst hyzEq
      exact (mem_relationInducedBy_iff' prec X hxX hyX).mpr (Or.inl hxyPrec)
  · rcases (mem_relationInducedBy_iff' prec X hyX hzX).mp hyz with hyzPrec | hyzEq
    · subst hxyEq
      exact (mem_relationInducedBy_iff' prec X hyX hzX).mpr (Or.inl hyzPrec)
    · subst hxyEq hyzEq
      exact (mem_relationInducedBy_iff' prec X hxX hxX).mpr (Or.inr rfl)

private theorem isAntisymmetricOn_relationInducedBy {prec X : Class}
    (hstrict : IsStrictOrderingOn prec X) :
    IsAntisymmetricOn (relationInducedBy prec X) X := by
  refine ⟨isRelationFrom_relationInducedBy prec X, ?_⟩
  intro x y hxX hyX hx hy hxy hyx
  rcases (mem_relationInducedBy_iff' prec X hxX hyX).mp hxy with hxyPrec | heq
  · rcases (mem_relationInducedBy_iff' prec X hyX hxX).mp hyx with hyxPrec | heq'
    · exact (hstrict.2.1.2 hxX hyX hxyPrec hyxPrec).elim
    · exact heq'.symm
  · exact heq

theorem isOrderingOn_relationInducedBy {prec X : Class} (hstrict : IsStrictOrderingOn prec X) :
    IsOrderingOn (relationInducedBy prec X) X :=
  ⟨⟨isRelationFrom_relationInducedBy prec X, isReflexiveOn_relationInducedBy prec X,
      isTransitive_relationInducedBy hstrict⟩,
    isAntisymmetricOn_relationInducedBy hstrict⟩

end MkLib
