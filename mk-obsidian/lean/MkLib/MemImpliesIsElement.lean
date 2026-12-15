/-
  mklib:link node=wiki-nodes/opening.md
-/

import MkLib.IsElement

namespace MkLib

/-- If `x ∈ Y`, then `IsElement x`, by taking `Y` as the witness. -/
theorem mem_implies_isElement (x Y : Class) : x ∈ Y → IsElement x :=
  fun h => ⟨Y, h⟩

end MkLib
