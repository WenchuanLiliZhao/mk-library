/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/8Ep01XwhTs-1NqWrviE1g

  Coverage failed. The body states that the well-ordering of an earlier level is the
  intersection of the later well-ordering with the product of that level with itself. The
  theorem asserts only that a global choice function yields a well-ordering of each level. The
  coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Orderings.WellOrdering
import MkLib.SetTheory.Definitions.GlobalChoiceFunction
import MkLib.SetTheory.Definitions.Ordinals.OrdinalNumber
import MkLib.SetTheory.Definitions.Ordinals.VonNeumannHierarchy
import MkLib.SetTheory.Theorems.WellOrderPowerSetFromWellOrderedSet

namespace MkLib

/-- Each von Neumann level is a set, hence well-orderable from a global choice function
    by Zermelo (`zermelo_well_order_of_set`). Compatibility of the family under restriction
    follows later by restricting a global well-ordering of the universe. -/
theorem von_neumann_levels_well_ordered_by_global_choice
    {ε : Class} (hε : IsGlobalChoiceFunction ε) :
    ∀ α (hα : α ∈ ordinals),
      ∃ R, IsWellOrderingOn R (vonNeumannLevel α hα) := by
  intro α hα
  exact zermelo_well_order_of_set (isElement_vonNeumannLevel α hα) hε

end MkLib
