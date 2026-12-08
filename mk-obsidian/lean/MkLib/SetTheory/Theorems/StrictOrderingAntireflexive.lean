/-
  mklib:link node=wiki-nodes/set-theory/strict-ordering-is-antireflexive-and-transitive.md
-/

import MkLib.SetTheory.Definitions.RelationProperties.Antireflexive
import MkLib.SetTheory.Definitions.RelationProperties.Asymmetric
import MkLib.SetTheory.Definitions.Relations.RelationFrom
import MkLib.SetTheory.Definitions.Orderings.StrictOrdering
import MkLib.SetTheory.Definitions.RelationProperties.Transitive
import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.MemImpliesIsElement

namespace MkLib

theorem strictOrdering_iff_antireflexive_transitive {R X : Class} :
    IsStrictOrderingOn R X ↔
      IsRelationFrom R X X ∧ IsAntireflexiveOn R X ∧ IsTransitive R X := by
  constructor
  · intro h
    refine ⟨h.1, ⟨h.1, ?_⟩, h.2.2⟩
    intro x hxX hx hxx
    exact h.2.1.2 hxX hxX hxx hxx
  · intro h
    refine ⟨h.1, ⟨h.1, ?_⟩, h.2.2⟩
    intro x y hxX hyX hx hy hxy hyx
    have hxx : orderedPair x x hx hx ∈ R := h.2.2.2 hx hy hx hxy hyx
    exact h.2.1.2 hxX hxx

end MkLib
