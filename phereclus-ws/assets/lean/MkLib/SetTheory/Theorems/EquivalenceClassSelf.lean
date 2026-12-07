/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/TXMZOiEoxIFvs2XKG97xm

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.RelationProperties.EquivalenceRelation
import MkLib.SetTheory.Definitions.RelationProperties.EquivalenceClass

namespace MkLib

/-- If `R` is an equivalence relation on `X` and `x ∈ X`, then `x` belongs to its own
    equivalence class `[x]_R`. -/
theorem mem_equivClass_self {R X x : Class} (hR : IsEquivalenceOn R X) (hx : x ∈ X) :
    x ∈ equivClass R x := by
  obtain ⟨_, hrefl, _, _⟩ := hR
  exact (mem_equivClass_iff' R x x).mpr
    ⟨mem_implies_isElement x X hx, mem_implies_isElement x X hx, hrefl hx⟩

end MkLib
