/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/W0rIh9tgX2FPypMdMiAmC

  The coverage review is stale: the statement changed since the review.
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
      IsRelationFrom R X X ∧ IsAntireflexiveOn R X ∧ IsTransitive R := by
  constructor
  · intro h
    refine ⟨h.1, ?_, h.2.2⟩
    intro x hxX hx hxx
    exact h.2.1 hxX hxX hxx hxx
  · intro h
    refine ⟨h.1, ?_, h.2.2⟩
    intro x y hxX hyX hx hy hxy hyx
    have hxx : orderedPair x x hx hx ∈ R := h.2.2 hx hy hx hxy hyx
    exact h.2.1 hxX hxx

end MkLib
