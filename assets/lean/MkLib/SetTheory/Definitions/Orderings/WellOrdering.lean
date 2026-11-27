/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/8wXcY-co0M6mzP6kVR6IT
-/

import MkLib.SetTheory.Definitions.Orderings.TotalOrdering
import MkLib.SetTheory.Definitions.Orderings.WellFounded

namespace MkLib

def IsWellOrderingOn (R X : Class) : Prop :=
  IsTotalOrderingOn R X ∧ IsWellFoundedOn R X

end MkLib

