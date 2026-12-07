/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/i8hB8mchp-lYxeumWmOY-

  Coverage failed. The opening states that R is an ordering on P. The three predicates are
  stated for arbitrary classes. Clause (ii) states that the bounded class is a subclass of P.
  IsUpperBoundOf states that the bound lies in P and is related to every member of the class.
  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Orderings.OrderingInduced
import MkLib.MemImpliesIsElement

namespace MkLib

/--
  $m \in P$ is maximal in $\tuple{P,R}$ iff there is no $x \in P$ with
  $\tuple{m,x}$ in the strict part of $R$ on $P$.
-/
def IsMaximalIn (R P m : Class) : Prop :=
  ∃ (hmP : m ∈ P),
    ∀ ⦃x⦄ (hxP : x ∈ P),
      orderedPair m x (mem_implies_isElement m P hmP)
        (mem_implies_isElement x P hxP) ∉ orderingStrictPart R P

end MkLib
