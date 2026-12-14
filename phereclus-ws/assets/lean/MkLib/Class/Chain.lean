/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/i8hB8mchp-lYxeumWmOY-

  Coverage failed. The opening states that R is an ordering on P. The three predicates are
  stated for arbitrary classes. Clause (ii) states that the bounded class is a subclass of P.
  IsUpperBoundOf states that the bound lies in P and is related to every member of the class.
  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Orderings.TotalOrdering
import MkLib.SetTheory.Definitions.Relations.RelationRestrictionToSubclass

namespace MkLib

/--
  $C$ is a chain in the ordered class $\tuple{P,R}$ iff $C \subseteq P$ and
  $R \cap (C \times C)$ is a total ordering on $C$.
-/
def IsChainIn (R P C : Class) : Prop :=
  C ⊆ P ∧ IsTotalOrderingOn (relCapSquare R C) C

end MkLib
