/-
  mklib:link node=wiki-nodes/set-theory/equivalence-class-contains-its-representative.md
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Definitions.Relations.RelationImage
import MkLib.SetTheory.Definitions.RelationProperties.EquivalenceRelation

namespace MkLib

/-- If `R` is an equivalence relation on `X` and `x ∈ X`, then `x` belongs to the
    image of `{x}` under `R`, which the note calls the equivalence class `[x]_R`. -/
theorem mem_singletonImage_self {R X x : Class} (hR : IsEquivalenceOn R X) (hx : x ∈ X) :
    x ∈ relationImage R X X hR.1 (pairClass x x) :=
  have hxe : IsElement x := mem_implies_isElement x X hx
  (mem_relationImage_iff' R X X hR.1 (pairClass x x) x).mpr
    ⟨x, hxe, hxe, mem_pairClass_left x x hxe, hR.2.1.2 hx⟩

end MkLib
