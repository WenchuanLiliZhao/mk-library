/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/bdKnvkf1u-3JXsSYUC7Cr

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair

namespace MkLib

/--
  A class `R` is transitive iff `⟨x,y⟩ ∈ R` and `⟨y,z⟩ ∈ R` imply `⟨x,z⟩ ∈ R`.

  Matches: $R$ is transitive iff
  $\forall x \forall y \forall z\,(\tuple{x,y} \in R \land \tuple{y,z} \in R \implies \tuple{x,z} \in R)$
  in `the theory-node`.
-/
def IsTransitive (R : Class) : Prop :=
  ∀ ⦃x y z⦄ (hx : IsElement x) (hy : IsElement y) (hz : IsElement z),
    orderedPair x y hx hy ∈ R → orderedPair y z hy hz ∈ R → orderedPair x z hx hz ∈ R

end MkLib
