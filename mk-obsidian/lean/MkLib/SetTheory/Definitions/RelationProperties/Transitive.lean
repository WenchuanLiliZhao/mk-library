/-
  mklib:link node=wiki-nodes/set-theory/transitive.md
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Definitions.Relations.RelationFrom

namespace MkLib

/--
  A relation `R` on `X` is transitive iff `⟨x,y⟩ ∈ R` and `⟨y,z⟩ ∈ R` imply `⟨x,z⟩ ∈ R`.
-/
def IsTransitive (R X : Class) : Prop :=
  IsRelationFrom R X X ∧
    ∀ ⦃x y z⦄ (hx : IsElement x) (hy : IsElement y) (hz : IsElement z),
      orderedPair x y hx hy ∈ R → orderedPair y z hy hz ∈ R → orderedPair x z hx hz ∈ R

end MkLib
