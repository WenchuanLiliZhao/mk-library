/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/ftw0TZ2tvKUuPTGVIVo-7

  Coverage failed. The prose puts the relation hypothesis outside the biconditional.
  IsWellFoundedOn is the conjunction of being a relation on X and the least-element condition.
  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Definitions.Relations.RelationFrom
import MkLib.MemImpliesIsElement

namespace MkLib

def IsWellFoundedOn (R X : Class) : Prop :=
  IsRelationFrom R X X ∧
  ∀ ⦃Y⦄ (hYX : Y ⊆ X), (∃ y, y ∈ Y) →
    ∃ x, ∃ hxY : x ∈ Y, ∀ ⦃y⦄ (hyY : y ∈ Y),
      let hxX := hYX x hxY
      let hyX := hYX y hyY
      orderedPair x y (mem_implies_isElement x X hxX) (mem_implies_isElement y X hyX) ∈ R ∨ x = y

end MkLib
