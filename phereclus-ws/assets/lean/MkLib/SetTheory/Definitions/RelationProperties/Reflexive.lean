/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/bdKnvkf1u-3JXsSYUC7Cr

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.MemImpliesIsElement

namespace MkLib

/--
  A class `R` is reflexive on `X` iff every `x ∈ X` is related to itself.

  Matches: $R$ is reflexive on $X$ iff $\forall x\,(x \in X \implies \tuple{x,x} \in R)$
  in `the theory-node`.
-/
def IsReflexiveOn (R X : Class) : Prop :=
  ∀ ⦃x⦄ (hxX : x ∈ X), orderedPair x x (mem_implies_isElement x X hxX) (mem_implies_isElement x X hxX) ∈ R

end MkLib
