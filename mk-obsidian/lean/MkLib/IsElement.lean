/-
  mklib:link node=wiki-nodes/opening.md
-/

import MkLib.Primitives

namespace MkLib

/-- `IsElement x` (𝔐): `x` is an element — i.e. a member of some class. -/
abbrev IsElement (x : Class) : Prop :=
  ∃ Y : Class, x ∈ Y

end MkLib
