/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/i8hB8mchp-lYxeumWmOY-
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
