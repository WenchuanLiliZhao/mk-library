/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/i8hB8mchp-lYxeumWmOY-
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
