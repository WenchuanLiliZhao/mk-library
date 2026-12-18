/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/2t2ymcg1eyLZuC1zw5auZ

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Classes.UniversalClass
import MkLib.MemImpliesIsElement
import MkLib.SetTheory.Theorems.UniverseIsWellOrderable

namespace MkLib

/--
  Global choice (least-element form): every nonempty subclass of $\universe$ has a
  ${\prec}$-least element under `universeWellOrder`.
-/
theorem global_choice_from_well_ordering {Y : Class}
    (hY : Y ⊆ universeClass) (hne : ∃ y, y ∈ Y) :
    ∃ x, ∃ hxY : x ∈ Y, ∀ ⦃y⦄ (hyY : y ∈ Y),
      let hxU := hY x hxY
      let hyU := hY y hyY
      orderedPair x y (mem_implies_isElement x universeClass hxU)
          (mem_implies_isElement y universeClass hyU) ∈ universeWellOrder ∨
        x = y :=
  isWellFoundedOn_universeWellOrder.2 hY hne

end MkLib
