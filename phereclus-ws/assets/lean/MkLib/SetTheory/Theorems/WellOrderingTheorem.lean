/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/_mx3mvVy9-8tYONFq6ijh

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Classes.UniversalClass
import MkLib.SetTheory.Definitions.Classes.UniversalClassSuperclass
import MkLib.SetTheory.Definitions.Orderings.WellOrdering
import MkLib.SetTheory.Definitions.Relations.RelationRestrictionToSubclass
import MkLib.SetTheory.Theorems.SubclassInheritsWellOrdering

namespace MkLib

def UniverseWellOrdered : Prop :=
  ∃ R, IsWellOrderingOn R universeClass

theorem well_ordering_theorem {Y : Class} (hU : UniverseWellOrdered) :
    ∃ R, IsWellOrderingOn R Y := by
  rcases hU with ⟨R, hRU⟩
  refine ⟨relCapSquare R Y, ?_⟩
  exact isWellOrderingOn_relCapSquare (subset_universeClass Y) hRU

end MkLib
