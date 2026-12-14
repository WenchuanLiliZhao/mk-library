/-
  mklib:link node=wiki-nodes/set-theory/reflexive.md
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Definitions.Relations.RelationFrom
import MkLib.MemImpliesIsElement

namespace MkLib

/--
  A relation `R` on `X` is reflexive on `X` iff every `x ∈ X` is related to itself.
-/
def IsReflexiveOn (R X : Class) : Prop :=
  IsRelationFrom R X X ∧
    ∀ ⦃x⦄ (hxX : x ∈ X), orderedPair x x (mem_implies_isElement x X hxX) (mem_implies_isElement x X hxX) ∈ R

end MkLib
