/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/xb7TC0zg412LM4xFAO0pa
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair

namespace MkLib

/--
  A class `f` is a (partial) function iff no two ordered pairs in `f` share the same first
  component with distinct second components.

  Matches clause (i) of Definition ``function and function from classes'' in `the theory-node`.
-/
def IsFunction (f : Class) : Prop :=
  ∀ {x y y' : Class} (hx : IsElement x) (hy : IsElement y) (hy' : IsElement y'),
    orderedPair x y hx hy ∈ f → orderedPair x y' hx hy' ∈ f → y = y'

end MkLib
