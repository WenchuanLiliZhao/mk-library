/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/p-1guJW9nfu6_rfCliCO2

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.PairClass

namespace MkLib

/--
  Pairing: if `x` and `y` are elements, every class with the same members as `{x, y}` is an element.

  Matches $\isElement(x) \land \isElement(y) \implies \forall X\,(\forall w\,(w \in X \iff w \in \class{x,y}) \implies \isElement(X))$
  in its theory-node.
-/
axiom pairing (x y : Class) (hx : IsElement x) (hy : IsElement y) :
    ∀ X, (∀ w, w ∈ X ↔ w ∈ pairClass x y) → IsElement X

/-- Corollary of `pairing`: the comprehension class `{x, y}` is an element when `x` and `y` are. -/
theorem isElement_pairClass (x y : Class) (hx : IsElement x) (hy : IsElement y) :
    IsElement (pairClass x y) :=
  pairing x y hx hy (pairClass x y) fun _ => Iff.rfl

end MkLib
