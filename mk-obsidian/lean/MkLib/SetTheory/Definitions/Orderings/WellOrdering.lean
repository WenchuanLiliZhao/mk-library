/-
  mklib:link node=wiki-nodes/set-theory/well-ordering.md
-/

import MkLib.SetTheory.Definitions.Orderings.TotalOrdering
import MkLib.SetTheory.Definitions.Orderings.WellFounded

namespace MkLib

def IsWellOrderingOn (R X : Class) : Prop :=
  IsTotalOrderingOn R X ∧ IsWellFoundedOn R X

end MkLib

