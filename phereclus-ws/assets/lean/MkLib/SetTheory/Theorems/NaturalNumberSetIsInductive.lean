/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/vYDRyXzcWMGhkCZ6_4tDH

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Classes.InductiveClass
import MkLib.SetTheory.Definitions.Numbers.NaturalNumber

namespace MkLib

theorem isInductiveClass_naturalNumbers : IsInductiveClass naturalNumbers := by
  constructor
  · exact emptyClass_mem_naturalNumbers
  · intro x hx
    exact succMk_mem_naturalNumbers hx

end MkLib
