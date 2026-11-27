/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/i8hB8mchp-lYxeumWmOY-
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.MemImpliesIsElement

namespace MkLib

/--
  $b \in P$ is an upper bound of $C$ (with respect to $R$) iff
  $\forall x \in C,\ \tuple{x,b} \in R$.
-/
def IsUpperBoundOf (R P C b : Class) : Prop :=
  ∃ (hbP : b ∈ P),
    ∀ ⦃x⦄ (hxC : x ∈ C),
      orderedPair x b (mem_implies_isElement x C hxC)
        (mem_implies_isElement b P hbP) ∈ R

end MkLib
