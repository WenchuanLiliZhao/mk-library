/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/vJ4jBto9LMb1xSuiKPhEY

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Classes.UniversalClass
import MkLib.MemImpliesIsElement

namespace MkLib

/-- The universal class is a superclass of every class. -/
theorem subset_universeClass (X : Class) : X ⊆ universeClass :=
  fun x hx => (mem_universeClass_iff_isElement x).mpr (mem_implies_isElement x X hx)

end MkLib
