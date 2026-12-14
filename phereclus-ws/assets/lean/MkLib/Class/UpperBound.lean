/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/i8hB8mchp-lYxeumWmOY-

  Coverage failed. The opening states that R is an ordering on P. The three predicates are
  stated for arbitrary classes. Clause (ii) states that the bounded class is a subclass of P.
  IsUpperBoundOf states that the bound lies in P and is related to every member of the class.
  The coverage review is stale: the statement changed since the review.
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
