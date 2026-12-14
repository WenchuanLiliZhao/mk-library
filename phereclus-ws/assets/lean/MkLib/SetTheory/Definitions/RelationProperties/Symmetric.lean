/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/bdKnvkf1u-3JXsSYUC7Cr

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair

namespace MkLib

/--
  A class `R` is symmetric iff `⟨x,y⟩ ∈ R` implies `⟨y,x⟩ ∈ R`.

  Matches: $R$ is symmetric iff $\forall x \forall y\,(\tuple{x,y} \in R \implies \tuple{y,x} \in R)$
  in `the theory-node`.
-/
def IsSymmetric (R : Class) : Prop :=
  ∀ ⦃x y⦄ (hx : IsElement x) (hy : IsElement y),
    orderedPair x y hx hy ∈ R → orderedPair y x hy hx ∈ R

end MkLib
