/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/fqJiSOnkHSSZdwi4CBxKp

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Numbers.NaturalNumber
import MkLib.SetTheory.Definitions.Recursion.SuccessorFunction
import MkLib.SetTheory.Theorems.MathematicalInduction
import MkLib.SetTheory.Theorems.OrdinalMembershipHelpers

namespace MkLib

theorem each_naturalNumber_is_ordinal (n : Class) (hn : n ∈ naturalNumbers) : IsOrdinal n :=
  mathematical_induction (P := IsOrdinal)
    emptyClass_isOrdinal
    (fun _ _ hmOrd => succMk_isOrdinal_of_isOrdinal hmOrd)
    n hn

end MkLib
