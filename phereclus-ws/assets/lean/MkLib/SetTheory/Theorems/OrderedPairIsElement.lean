/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/uA2wtxdxfA0HupiukXP70

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Axioms.Pairing

namespace MkLib

/-- If `x` and `y` are elements, then `⟨x, y⟩` is an element.

  Matches: if $\isElement(x) \land \isElement(y)$ then $\isElement(\tuple{x,y})$
  in `the theory-node`. Uses `isElement_pairClass` for the inner classes `{x}` and `{x, y}`. -/
theorem isElement_orderedPair (x y : Class) (hx : IsElement x) (hy : IsElement y) :
    IsElement (orderedPair x y hx hy) :=
  isElement_pairClass (pairClass x x) (pairClass x y)
    (isElement_pairClass x x hx hx) (isElement_pairClass x y hx hy)

end MkLib
