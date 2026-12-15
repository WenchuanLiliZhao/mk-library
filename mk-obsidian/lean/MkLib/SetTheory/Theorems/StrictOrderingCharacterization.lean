/-
  mklib:link node=wiki-nodes/set-theory/strict-ordering-characterization.md
-/

import MkLib.SetTheory.Definitions.Orderings.RelationInduced
import MkLib.SetTheory.Definitions.Orderings.OrderingInduced
import MkLib.SetTheory.Definitions.Orderings.StrictOrdering
import MkLib.SetTheory.Definitions.RelationProperties.Antireflexive
import MkLib.SetTheory.Definitions.Relations.RelationFrom
import MkLib.SetTheory.Definitions.PairsAndProducts.CartesianProduct
import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Theorems.OrderedPairCharacterization
import MkLib.SetTheory.Theorems.StrictOrderingAntireflexive
import MkLib.SetTheory.Theorems.OrderingCharacterization
import MkLib.MemImpliesIsElement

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

private theorem isRelationFrom_relationInducedBy (prec X : Class) :
    IsRelationFrom (relationInducedBy prec X) X X := by
  intro p hp
  rcases (mem_relationInducedBy_iff prec X p).mp hp with ⟨hform, _⟩
  rcases hform with ⟨_, _, _, _, rfl, hxX, hyX, _⟩
  exact (mem_cartesianProduct_iff' X X _).mpr ⟨_, _, _, _, rfl, hxX, hyX⟩

private theorem isOrderingInducedBy_relationInducedBy {prec X : Class}
    (hprec : IsRelationFrom prec X X) :
    IsOrderingInducedBy (relationInducedBy prec X) X prec := by
  refine ⟨isRelationFrom_relationInducedBy prec X, hprec, ?_⟩
  intro x y hxX hyX
  exact mem_relationInducedBy_iff' prec X hxX hyX

theorem strictOrdering_iff_relationInducedBy {prec X : Class} :
    IsStrictOrderingOn prec X ↔
      IsRelationFrom prec X X ∧ IsAntireflexiveOn prec X ∧
        IsOrderingOn (relationInducedBy prec X) X := by
  constructor
  · intro hstrict
    have hrel : IsRelationFrom prec X X := hstrict.1
    have hanti : IsAntireflexiveOn prec X :=
      (strictOrdering_iff_antireflexive_transitive (R := prec) (X := X)).mp hstrict |>.2.1
    have hind := isOrderingInducedBy_relationInducedBy hrel
    exact ⟨hrel, hanti, isOrderingOn_of_induced hstrict hind⟩
  · rintro ⟨hrel, hanti, hord⟩
    have hind := isOrderingInducedBy_relationInducedBy hrel
    refine ⟨hrel, ⟨hrel, ?_⟩, ⟨hrel, ?_⟩⟩
    · intro x y hxX hyX hx hy hxy hyx
      have hxyR := (hind.2.2 hxX hyX).mpr (Or.inl hxy)
      have hyxR := (hind.2.2 hyX hxX).mpr (Or.inl hyx)
      have heq : x = y := hord.2.2 hxX hyX hxyR hyxR
      subst heq
      exact (hanti.2 hxX) hxy
    · intro x y z hx hy hz hxy hyz
      have hxX := mem_left_of_pair_in hrel hx hy hxy
      have hyX := mem_right_of_pair_in hrel hx hy hxy
      have hzX := mem_right_of_pair_in hrel hy hz hyz
      have hxyR := (hind.2.2 hxX hyX).mpr (Or.inl hxy)
      have hyzR := (hind.2.2 hyX hzX).mpr (Or.inl hyz)
      have hxzR := hord.1.2.2.2 hx hy hz hxyR hyzR
      have hne : x ≠ z := by
        intro heq
        subst heq
        have hxyEq : x = y := hord.2.2 hxX hyX hxyR hyzR
        subst hxyEq
        exact (hanti.2 hxX) hxy
      rcases (hind.2.2 hxX hzX).mp hxzR with hxz | heq
      · exact hxz
      · exact (hne heq).elim

end MkLib
