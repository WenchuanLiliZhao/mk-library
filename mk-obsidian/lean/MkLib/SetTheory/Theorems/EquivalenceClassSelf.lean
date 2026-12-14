/-
  mklib:link node=wiki-nodes/set-theory/equivalence-class-contains-its-representative.md
-/

import MkLib.SetTheory.Definitions.RelationProperties.EquivalenceRelation
import MkLib.SetTheory.Definitions.RelationProperties.EquivalenceClass

namespace MkLib

/-- If `R` is an equivalence relation on `X` and `x ∈ X`, then `x` belongs to its own
    equivalence class `[x]_R`. -/
theorem mem_equivClass_self {R X x : Class} (hR : IsEquivalenceOn R X) (hx : x ∈ X) :
    x ∈ equivClass R X hR x :=
  (mem_equivClass_iff' R X hR x x).mpr
    ⟨mem_implies_isElement x X hx, mem_implies_isElement x X hx, hR.2.1.2 hx⟩

end MkLib
