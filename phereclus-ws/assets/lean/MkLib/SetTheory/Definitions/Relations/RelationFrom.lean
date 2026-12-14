/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/UznC42IVS3ACdSpsO2euB

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.CartesianProduct

namespace MkLib

/--
  `R` is a relation from `X` to `Y` iff `R ⊆ X × Y`.

  Matches: $R$ is a relation from $X$ to $Y$ iff $R \subseteq X \times Y$.
-/
def IsRelationFrom (R X Y : Class) : Prop :=
  ∀ ⦃p⦄, p ∈ R → p ∈ X × Y

end MkLib
