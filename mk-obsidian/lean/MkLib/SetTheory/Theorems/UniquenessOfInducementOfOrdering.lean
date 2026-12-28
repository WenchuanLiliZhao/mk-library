/-
  mklib:link node=wiki-nodes/set-theory/uniqueness-of-an-induced-ordering.md
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.CartesianProduct
import MkLib.SetTheory.Definitions.Orderings.RelationInduced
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
  exact (hanti.2 hxX) hxy

theorem pair_mem_strict_iff_relationInduced {prec X x y : Class}
    (hanti : IsAntireflexiveOn prec X) (hxX : x ∈ X) (hyX : y ∈ X) :
    orderedPair x y (mem_implies_isElement x X hxX) (mem_implies_isElement y X hyX) ∈ prec ↔
      orderedPair x y (mem_implies_isElement x X hxX) (mem_implies_isElement y X hyX) ∈
        relationInducedBy prec X ∧ x ≠ y := by
  constructor
  · intro hxy
    refine ⟨(mem_relationInducedBy_iff' prec X hxX hyX).mpr (Or.inl hxy),
      mem_strict_pair_ne hanti hxX hyX hxy⟩
  · rintro ⟨hR, hne⟩
    rcases (mem_relationInducedBy_iff' prec X hxX hyX).mp hR with hxy | heq
    · exact hxy
    · exact (hne heq).elim

theorem strictOrdering_unique_inducing {X prec₁ prec₂ : Class}
    (hstrict₁ : IsStrictOrderingOn prec₁ X) (hstrict₂ : IsStrictOrderingOn prec₂ X)
    (heq : relationInducedBy prec₁ X = relationInducedBy prec₂ X) :
    prec₁ = prec₂ := by
  have hanti₁ :=
    (strictOrdering_iff_antireflexive_transitive (R := prec₁) (X := X)).mp hstrict₁ |>.2.1
  have hanti₂ :=
    (strictOrdering_iff_antireflexive_transitive (R := prec₂) (X := X)).mp hstrict₂ |>.2.1
  apply extensionality
  intro p
  constructor
  · intro hp
    obtain ⟨x, y, hxX, hyX, rfl⟩ := mem_relationOn_pair hstrict₁.1 hp
    have h := (pair_mem_strict_iff_relationInduced hanti₁ hxX hyX).mp hp
    have hmem := h.1
    rw [heq] at hmem
    exact (pair_mem_strict_iff_relationInduced hanti₂ hxX hyX).mpr ⟨hmem, h.2⟩
  · intro hp
    obtain ⟨x, y, hxX, hyX, rfl⟩ := mem_relationOn_pair hstrict₂.1 hp
    have h := (pair_mem_strict_iff_relationInduced hanti₂ hxX hyX).mp hp
    have hmem := h.1
    rw [← heq] at hmem
    exact (pair_mem_strict_iff_relationInduced hanti₁ hxX hyX).mpr ⟨hmem, h.2⟩

end MkLib
