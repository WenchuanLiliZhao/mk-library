/-
  mklib:link workspace
-/

import MkLib.IsElement

namespace MkLib

/-- If `x ∈ y` then `IsElement x` (logical foundations, not an MK axiom). -/
axiom mem_implies_isElement (x Y : Class) : x ∈ Y → IsElement x

end MkLib
