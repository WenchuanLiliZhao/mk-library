/-
  mklib:link node=wiki-nodes/set-theory/ordering-characterization.md
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.CartesianProduct
import MkLib.SetTheory.Definitions.Orderings.Ordering
import MkLib.SetTheory.Definitions.Orderings.OrderingStrictPart
import MkLib.SetTheory.Definitions.Orderings.RelationInduced
import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Definitions.Relations.RelationFrom
import MkLib.SetTheory.Definitions.Orderings.StrictOrdering
import MkLib.SetTheory.Axioms.Extensionality
import MkLib.SetTheory.Theorems.StrictPartOfOrderingIsStrictOrdering
import MkLib.SetTheory.Theorems.RelationInducedByStrictOrderingIsOrdering
import MkLib.MemImpliesIsElement

namespace MkLib

private theorem mem_relationOn_pair {R X p : Class} (hfrom : IsRelationFrom R X X) (hp : p ∈ R) :
    ∃ x y, ∃ (hxX : x ∈ X) (hyX : y ∈ X),
      p = orderedPair x y (mem_implies_isElement x X hxX) (mem_implies_isElement y X hyX) := by
  rcases (mem_cartesianProduct_iff' X X p).mp (hfrom hp) with ⟨x, y, hx, hy, rfl, hxX, hyX⟩
  exact ⟨x, y, hxX, hyX, rfl⟩

private theorem eq_relationInducedBy_orderingStrictPart {R X : Class} (hord : IsOrderingOn R X) :
    R = relationInducedBy (orderingStrictPart R X) X := by
  apply extensionality
  intro p
  constructor
  · intro hp
    obtain ⟨x, y, hxX, hyX, rfl⟩ := mem_relationOn_pair hord.1.1 hp
    by_cases heq : x = y
    · exact (mem_relationInducedBy_iff' (orderingStrictPart R X) X hxX hyX).mpr (Or.inr heq)
    · have hpart :
        orderedPair x y (mem_implies_isElement x X hxX) (mem_implies_isElement y X hyX) ∈
          orderingStrictPart R X :=
        (mem_orderingStrictPart_iff' R X hxX hyX).mpr ⟨hp, heq⟩
      exact (mem_relationInducedBy_iff' (orderingStrictPart R X) X hxX hyX).mpr (Or.inl hpart)
  · intro hp
    have hfrom : IsRelationFrom (relationInducedBy (orderingStrictPart R X) X) X X :=
      isRelationFrom_relationInducedBy (orderingStrictPart R X) X
    obtain ⟨x, y, hxX, hyX, rfl⟩ := mem_relationOn_pair hfrom hp
    rcases (mem_relationInducedBy_iff' (orderingStrictPart R X) X hxX hyX).mp hp with hpart | heq
    · exact (mem_orderingStrictPart_iff' R X hxX hyX).mp hpart |>.1
    · subst heq
      exact hord.1.2.1.2 hxX

theorem ordering_iff_induced {R X : Class} :
    IsOrderingOn R X ↔
      ∃ prec, IsStrictOrderingOn prec X ∧ R = relationInducedBy prec X := by
  constructor
  · intro hord
    have hstrict : IsStrictOrderingOn (orderingStrictPart R X) X :=
      isStrictOrderingOn_orderingStrictPart hord
    have heq : R = relationInducedBy (orderingStrictPart R X) X :=
      eq_relationInducedBy_orderingStrictPart hord
    exact ⟨orderingStrictPart R X, hstrict, heq⟩
  · rintro ⟨prec, hstrict, rfl⟩
    exact isOrderingOn_relationInducedBy hstrict

end MkLib
