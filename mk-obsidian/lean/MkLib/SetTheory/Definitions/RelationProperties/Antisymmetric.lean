/-
  mklib:link node=wiki-nodes/set-theory/antisymmetric-asymmetric-and-antireflexive.md
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Definitions.Relations.RelationFrom
import MkLib.MemImpliesIsElement

namespace MkLib

def IsAntisymmetricOn (R X : Class) : Prop :=
  IsRelationFrom R X X ∧
    ∀ ⦃x y⦄ (hxX : x ∈ X) (hyX : y ∈ X),
    let hx := mem_implies_isElement x X hxX
    let hy := mem_implies_isElement y X hyX
    orderedPair x y hx hy ∈ R → orderedPair y x hy hx ∈ R → x = y

end MkLib

