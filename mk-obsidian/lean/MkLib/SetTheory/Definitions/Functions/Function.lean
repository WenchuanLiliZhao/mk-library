/-
  mklib:link node=wiki-nodes/set-theory/function.md
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Definitions.Relations.RelationFrom

namespace MkLib

/--
  A relation `f` is a function iff no two ordered pairs in `f` share the same first
  component with distinct second components.
-/
def IsFunction (f : Class) : Prop :=
  (∃ X Y, IsRelationFrom f X Y) ∧
    ∀ {x y y' : Class} (hx : IsElement x) (hy : IsElement y) (hy' : IsElement y'),
      orderedPair x y hx hy ∈ f → orderedPair x y' hx hy' ∈ f → y = y'

end MkLib
