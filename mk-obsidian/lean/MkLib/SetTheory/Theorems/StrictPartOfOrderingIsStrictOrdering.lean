/-
  mklib:link node=wiki-nodes/set-theory/strict-part-of-an-ordering-is-a-strict-ordering.md
-/

import MkLib.SetTheory.Definitions.RelationProperties.Asymmetric
import MkLib.SetTheory.Definitions.RelationProperties.Transitive
import MkLib.SetTheory.Definitions.PairsAndProducts.CartesianProduct
import MkLib.SetTheory.Definitions.Orderings.Ordering
import MkLib.SetTheory.Definitions.Orderings.OrderingStrictPart
import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Definitions.Relations.RelationFrom
import MkLib.SetTheory.Definitions.Orderings.StrictOrdering
import MkLib.SetTheory.Theorems.OrderedPairCharacterization

namespace MkLib

private theorem isRelationFrom_orderingStrictPart {R X : Class} (_hR : IsRelationFrom R X X) :
    IsRelationFrom (orderingStrictPart R X) X X := by
  intro p hp
  rcases (mem_orderingStrictPart_iff R X p).mp hp with ⟨hform, _⟩
  rcases hform with ⟨_, _, _, _, rfl, hxX, hyX, _, _⟩
  exact (mem_cartesianProduct_iff' X X _).mpr ⟨_, _, _, _, rfl, hxX, hyX⟩

private theorem isAsymmetricOn_orderingStrictPart {R X : Class} (hord : IsOrderingOn R X) :
    IsAsymmetricOn (orderingStrictPart R X) X := by
  refine ⟨isRelationFrom_orderingStrictPart hord.1.1, ?_⟩
  intro x y hxX hyX hx hy hxy hyx
  rcases (mem_orderingStrictPart_iff' R X hxX hyX).mp hxy with ⟨hxyR, hne⟩
  rcases (mem_orderingStrictPart_iff' R X hyX hxX).mp hyx with ⟨hyxR, _⟩
  exact hne (hord.2.2 hxX hyX hxyR hyxR)

private theorem isTransitive_orderingStrictPart {R X : Class} (hord : IsOrderingOn R X) :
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

end MkLib
