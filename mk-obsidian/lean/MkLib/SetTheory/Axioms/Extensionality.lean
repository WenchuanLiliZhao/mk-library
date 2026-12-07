/-
  mklib:link node=wiki-nodes/set-theory/axiom-of-extensionality.md
-/

import MkLib.MemImpliesIsElement

namespace MkLib

/-- Extensionality: classes with the same members are equal. -/
axiom extensionality {X Y : Class} : (∀ z, z ∈ X ↔ z ∈ Y) → X = Y

end MkLib
