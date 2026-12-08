/-
  mklib:link node=wiki-nodes/set-theory/symmetric.md
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Definitions.Relations.RelationFrom

namespace MkLib

/--
  A relation `R` on `X` is symmetric iff `⟨x,y⟩ ∈ R` implies `⟨y,x⟩ ∈ R`.
-/
def IsSymmetric (R X : Class) : Prop :=
  IsRelationFrom R X X ∧
    ∀ ⦃x y⦄ (hx : IsElement x) (hy : IsElement y),
      orderedPair x y hx hy ∈ R → orderedPair y x hy hx ∈ R

end MkLib
