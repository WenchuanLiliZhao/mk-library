/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/ALcsyULbOOzGHa2w80eOS

  Coverage failed. The statement asserts that a strict ordering inducing the ordering exists.
  strictOrdering_unique_inducing concludes only that two strict orderings inducing the same
  class are equal. The statement assumes the relation is an ordering on X. The theorem’s
  hypotheses are that two strict orderings on X both induce an arbitrary class. The coverage
  review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.CartesianProduct
import MkLib.SetTheory.Definitions.Orderings.OrderingInduced
import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Definitions.Relations.RelationFrom
import MkLib.SetTheory.Definitions.Orderings.StrictOrdering
import MkLib.SetTheory.Axioms.Extensionality
import MkLib.SetTheory.Theorems.StrictOrderingAntireflexive
import MkLib.MemImpliesIsElement

namespace MkLib

theorem mem_relationOn_pair {R X p : Class} (hfrom : IsRelationFrom R X X) (hp : p ∈ R) :
    ∃ x y, ∃ (hxX : x ∈ X) (hyX : y ∈ X),
      p = orderedPair x y (mem_implies_isElement x X hxX) (mem_implies_isElement y X hyX) := by
  rcases (mem_cartesianProduct_iff' X X p).mp (hfrom hp) with ⟨x, y, hx, hy, rfl, hxX, hyX⟩
  exact ⟨x, y, hxX, hyX, rfl⟩

theorem mem_strict_pair_ne {prec X x y : Class} (hanti : IsAntireflexiveOn prec X)
    (hxX : x ∈ X) (hyX : y ∈ X)
    (hxy : orderedPair x y (mem_implies_isElement x X hxX) (mem_implies_isElement y X hyX) ∈ prec) :
    x ≠ y := by
  intro heq
  subst heq
  exact (hanti hxX) hxy

theorem pair_mem_strict_iff_of_orderingInduced {R X prec x y : Class} (hanti : IsAntireflexiveOn prec X)
    (hxX : x ∈ X) (hyX : y ∈ X) (hind : IsOrderingInducedBy R X prec) :
    orderedPair x y (mem_implies_isElement x X hxX) (mem_implies_isElement y X hyX) ∈ prec ↔
      orderedPair x y (mem_implies_isElement x X hxX) (mem_implies_isElement y X hyX) ∈ R ∧ x ≠ y := by
  constructor
  · intro hxy
    refine ⟨hind.2.2 hxX hyX |>.mpr (Or.inl hxy), mem_strict_pair_ne hanti hxX hyX hxy⟩
  · rintro ⟨hR, hne⟩
    rcases hind.2.2 hxX hyX |>.mp hR with hxy | heq
    · exact hxy
    · exact (hne heq).elim

theorem strictOrdering_unique_inducing {R X prec₁ prec₂ : Class}
    (hstrict₁ : IsStrictOrderingOn prec₁ X) (hstrict₂ : IsStrictOrderingOn prec₂ X)
    (hind₁ : IsOrderingInducedBy R X prec₁) (hind₂ : IsOrderingInducedBy R X prec₂) :
    prec₁ = prec₂ := by
  have hanti₁ := (strictOrdering_iff_antireflexive_transitive (R := prec₁) (X := X)).mp hstrict₁ |>.2.1
  have hanti₂ := (strictOrdering_iff_antireflexive_transitive (R := prec₂) (X := X)).mp hstrict₂ |>.2.1
  apply extensionality
  intro p
  constructor
  · intro hp
    obtain ⟨x, y, hxX, hyX, rfl⟩ := mem_relationOn_pair hstrict₁.1 hp
    have h := (pair_mem_strict_iff_of_orderingInduced hanti₁ hxX hyX hind₁).mp hp
    exact (pair_mem_strict_iff_of_orderingInduced hanti₂ hxX hyX hind₂).mpr h
  · intro hp
    obtain ⟨x, y, hxX, hyX, rfl⟩ := mem_relationOn_pair hstrict₂.1 hp
    have h := (pair_mem_strict_iff_of_orderingInduced hanti₂ hxX hyX hind₂).mp hp
    exact (pair_mem_strict_iff_of_orderingInduced hanti₁ hxX hyX hind₁).mpr h

end MkLib
