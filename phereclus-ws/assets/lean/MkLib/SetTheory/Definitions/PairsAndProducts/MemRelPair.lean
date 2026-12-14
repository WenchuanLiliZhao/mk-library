/-
  mklib:companion of=assets/lean/MkLib/SetTheory/Definitions/PairsAndProducts/OrderedPair.lean
  Membership of an ordered pair in a relation-class (helper; no TeX node).
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.MemImpliesIsElement

namespace MkLib

abbrev memRelPair (R x y : Class) (hx : IsElement x) (hy : IsElement y) : Prop :=
  orderedPair x y hx hy ∈ R

theorem memRelPair_of_y_eq {R x y y' : Class} {hx : IsElement x} {hy : IsElement y} {hy' : IsElement y'}
    (h : y = y') (H : memRelPair R x y hx hy) : memRelPair R x y' hx hy' := by
  subst h
  exact H

end MkLib
