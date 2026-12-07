/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/l3EfrU3qTrpkF723s0JRm

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.MemImpliesIsElement

namespace MkLib

def IsAntisymmetricOn (R X : Class) : Prop :=
  ∀ ⦃x y⦄ (hxX : x ∈ X) (hyX : y ∈ X),
    let hx := mem_implies_isElement x X hxX
    let hy := mem_implies_isElement y X hyX
    orderedPair x y hx hy ∈ R → orderedPair y x hy hx ∈ R → x = y

end MkLib

