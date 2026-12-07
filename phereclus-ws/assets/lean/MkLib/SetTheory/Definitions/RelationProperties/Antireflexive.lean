/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/l3EfrU3qTrpkF723s0JRm

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.MemImpliesIsElement

namespace MkLib

def IsAntireflexiveOn (R X : Class) : Prop :=
  ∀ ⦃x⦄ (hxX : x ∈ X),
    let hx := mem_implies_isElement x X hxX
    orderedPair x x hx hx ∉ R

end MkLib

