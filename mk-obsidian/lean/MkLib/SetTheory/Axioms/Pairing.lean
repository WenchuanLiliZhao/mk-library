/-
  mklib:link node=wiki-nodes/set-theory/axiom-of-pairing.md
-/

import MkLib.MemImpliesIsElement

namespace MkLib

/--
  Pairing: if `x` and `y` are elements, every class whose members are exactly
  the elements equal to `x` or to `y` is an element.

  Matches the axiom of pairing in its wiki-node.
-/
axiom pairing (x y : Class) (hx : IsElement x) (hy : IsElement y) :
    ∀ X, (∀ w, w ∈ X ↔ (w = x ∨ w = y) ∧ IsElement w) → IsElement X

end MkLib
