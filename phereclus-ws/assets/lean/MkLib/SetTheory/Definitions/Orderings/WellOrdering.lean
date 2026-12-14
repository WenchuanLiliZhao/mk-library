/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/8wXcY-co0M6mzP6kVR6IT

  Coverage failed. The sentence that each nonempty subclass has a minimum under the relation is
  not what IsWellOrderingOn states. IsWellFoundedOn requires an element that precedes every
  member of the subclass. The sentence that the pair is a well-ordered set when X is a set is
  not stated by IsWellOrderingOn. The coverage review is stale: the statement changed since the
  review.
-/

import MkLib.SetTheory.Definitions.Orderings.TotalOrdering
import MkLib.SetTheory.Definitions.Orderings.WellFounded

namespace MkLib

def IsWellOrderingOn (R X : Class) : Prop :=
  IsTotalOrderingOn R X ∧ IsWellFoundedOn R X

end MkLib

