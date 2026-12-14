/-
  mklib:link node=wiki-nodes/set-theory/antisymmetric-asymmetric-and-antireflexive.md
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Definitions.Relations.RelationFrom
import MkLib.MemImpliesIsElement

namespace MkLib

def IsAntireflexiveOn (R X : Class) : Prop :=
  IsRelationFrom R X X ∧
    ∀ ⦃x⦄ (hxX : x ∈ X),
    let hx := mem_implies_isElement x X hxX
    orderedPair x x hx hx ∉ R

end MkLib

