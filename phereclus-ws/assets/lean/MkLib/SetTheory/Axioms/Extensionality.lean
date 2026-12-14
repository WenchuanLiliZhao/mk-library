/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/r6EE4cfKP7k44hdw8BAdY

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.MemImpliesIsElement

namespace MkLib

/-- Extensionality: classes with the same members are equal. -/
axiom extensionality {X Y : Class} : (∀ z, z ∈ X ↔ z ∈ Y) → X = Y

end MkLib
