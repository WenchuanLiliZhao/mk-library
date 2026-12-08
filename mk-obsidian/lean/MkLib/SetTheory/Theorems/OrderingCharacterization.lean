/-
  mklib:link node=wiki-nodes/set-theory/ordering-characterization.md
-/

import MkLib.SetTheory.Definitions.RelationProperties.Asymmetric
import MkLib.SetTheory.Definitions.PairsAndProducts.CartesianProduct
import MkLib.SetTheory.Definitions.Orderings.Ordering
import MkLib.SetTheory.Definitions.Orderings.OrderingInduced
import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Definitions.Relations.RelationFrom
import MkLib.SetTheory.Definitions.Orderings.StrictOrdering
import MkLib.SetTheory.Theorems.StrictOrderingAntireflexive
import MkLib.SetTheory.Theorems.OrderedPairCharacterization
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

theorem isRelationFrom_orderingStrictPart {R X : Class} (_hR : IsRelationFrom R X X) :
    IsRelationFrom (orderingStrictPart R X) X X := by
  intro p hp
  rcases (mem_orderingStrictPart_iff R X p).mp hp with ⟨hform, _⟩
  rcases hform with ⟨_, _, _, _, rfl, hxX, hyX, _, _⟩
  exact (mem_cartesianProduct_iff' X X _).mpr ⟨_, _, _, _, rfl, hxX, hyX⟩

theorem isAntireflexiveOn_orderingStrictPart {R X : Class} :
    IsAntireflexiveOn (orderingStrictPart R X) X := by
  refine ⟨?_, ?_⟩
  · intro p hp
    rcases (mem_orderingStrictPart_iff R X p).mp hp with ⟨hform, _⟩
    rcases hform with ⟨_, _, _, _, rfl, hxX, hyX, _, _⟩
    exact (mem_cartesianProduct_iff' X X _).mpr ⟨_, _, _, _, rfl, hxX, hyX⟩
  intro x hxX hx hxx
  rcases (mem_orderingStrictPart_iff' R X hxX hxX).mp hxx with ⟨_, hne⟩
  exact hne rfl

theorem isAsymmetricOn_orderingStrictPart {R X : Class} (hord : IsOrderingOn R X) :
    IsAsymmetricOn (orderingStrictPart R X) X := by
  refine ⟨isRelationFrom_orderingStrictPart hord.1.1, ?_⟩
  intro x y hxX hyX hx hy hxy hyx
  rcases (mem_orderingStrictPart_iff' R X hxX hyX).mp hxy with ⟨hxyR, hne⟩
  rcases (mem_orderingStrictPart_iff' R X hyX hxX).mp hyx with ⟨hyxR, _⟩
  exact hne (hord.2.2 hxX hyX hxyR hyxR)

theorem isTransitive_orderingStrictPart {R X : Class} (hord : IsOrderingOn R X) :
    IsTransitive (orderingStrictPart R X) X := by
  refine ⟨isRelationFrom_orderingStrictPart hord.1.1, ?_⟩
  intro x y z hx hy hz hxy hyz
  obtain ⟨⟨x1, y1, hx1, hy1, heq1, hxX, _, hxyne, hxyR⟩, _⟩ :=
    (mem_orderingStrictPart_iff R X _).mp hxy
  obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hx hy hx1 hy1).mp heq1
  obtain ⟨⟨x2, y2, hx2, hy2, heq2, hyX, hzX, _, hyzR⟩, _⟩ :=
    (mem_orderingStrictPart_iff R X _).mp hyz
  obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hy hz hx2 hy2).mp heq2
  have hxzR : orderedPair x z hx hz ∈ R := hord.1.2.2.2 hx hy hz hxyR hyzR
  refine (mem_orderingStrictPart_iff' R X hxX hzX).mpr ⟨hxzR, ?_⟩
  intro heq
  subst heq
  exact hxyne (hord.2.2 hxX hyX hxyR hyzR)

theorem isStrictOrderingOn_orderingStrictPart {R X : Class} (hord : IsOrderingOn R X) :
    IsStrictOrderingOn (orderingStrictPart R X) X :=
  ⟨isRelationFrom_orderingStrictPart hord.1.1, isAsymmetricOn_orderingStrictPart hord,
    isTransitive_orderingStrictPart hord⟩

theorem isOrderingInducedBy_orderingStrictPart {R X : Class} (hord : IsOrderingOn R X) :
    IsOrderingInducedBy R X (orderingStrictPart R X) := by
  refine ⟨hord.1.1, isRelationFrom_orderingStrictPart hord.1.1, ?_⟩
  intro x y hxX hyX
  let hx := mem_implies_isElement x X hxX
  let hy := mem_implies_isElement y X hyX
  constructor
  · intro hR
    by_cases heq : x = y
    · exact Or.inr heq
    · exact Or.inl ((mem_orderingStrictPart_iff' R X hxX hyX).mpr ⟨hR, heq⟩)
  · intro hor
    rcases hor with hxy | heq
    · exact (mem_orderingStrictPart_iff' R X hxX hyX).mp hxy |>.1
    · subst heq
      exact hord.1.2.1.2 hxX

private theorem induced_reflexive {R X prec : Class} (hind : IsOrderingInducedBy R X prec) :
    IsReflexiveOn R X := by
  refine ⟨hind.1, ?_⟩
  intro x hxX
  exact hind.2.2 hxX hxX |>.mpr (Or.inr rfl)

private theorem induced_transitive {R X prec : Class} (hstrict : IsStrictOrderingOn prec X)
    (hind : IsOrderingInducedBy R X prec) : IsTransitive R X := by
  refine ⟨hind.1, ?_⟩
  intro x y z hx hy hz hxy hyz
  have hxX := mem_left_of_pair_in hind.1 hx hy hxy
  have hyX := mem_right_of_pair_in hind.1 hx hy hxy
  have hzX := mem_right_of_pair_in hind.1 hy hz hyz
  rcases hind.2.2 hxX hyX |>.mp hxy with hxy_s | hxy_eq
  · rcases hind.2.2 hyX hzX |>.mp hyz with hyz_s | hyz_eq
    · exact (hind.2.2 hxX hzX |>.mpr (Or.inl (hstrict.2.2.2 hx hy hz hxy_s hyz_s)))
    · subst hyz_eq
      exact hind.2.2 hxX hyX |>.mpr (Or.inl hxy_s)
  · rcases hind.2.2 hyX hzX |>.mp hyz with hyz_s | hyz_eq
    · subst hxy_eq
      exact hind.2.2 hxX hzX |>.mpr (Or.inl hyz_s)
    · subst hxy_eq hyz_eq
      exact hind.2.2 hxX hxX |>.mpr (Or.inr rfl)

private theorem induced_antisymmetric {R X prec : Class} (hstrict : IsStrictOrderingOn prec X)
    (hind : IsOrderingInducedBy R X prec) : IsAntisymmetricOn R X := by
  refine ⟨hind.1, ?_⟩
  intro x y hxX hyX hx hy hxy hyx
  rcases hind.2.2 hxX hyX |>.mp hxy with hxy_s | heq
  · rcases hind.2.2 hyX hxX |>.mp hyx with hyx_s | heq'
    · have hnot := hstrict.2.1.2 hxX hyX hxy_s
      exact (hnot hyx_s).elim
    · exact heq'.symm
  · exact heq

theorem isOrderingOn_of_induced {R X prec : Class} (hstrict : IsStrictOrderingOn prec X)
    (hind : IsOrderingInducedBy R X prec) : IsOrderingOn R X :=
  ⟨⟨hind.1, induced_reflexive hind, induced_transitive hstrict hind⟩, induced_antisymmetric hstrict hind⟩

theorem ordering_iff_induced {R X : Class} :
    IsOrderingOn R X ↔
      ∃ prec, IsStrictOrderingOn prec X ∧ IsOrderingInducedBy R X prec := by
  constructor
  · intro hord
    refine ⟨orderingStrictPart R X, isStrictOrderingOn_orderingStrictPart hord,
      isOrderingInducedBy_orderingStrictPart hord⟩
  · rintro ⟨prec, hstrict, hind⟩
    exact isOrderingOn_of_induced hstrict hind

end MkLib
