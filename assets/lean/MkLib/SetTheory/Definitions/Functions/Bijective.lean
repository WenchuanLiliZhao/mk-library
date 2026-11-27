/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/9_V_gvid_BKWY3Fx9GYBH
-/

import MkLib.SetTheory.Definitions.Functions.FunctionFrom
import MkLib.SetTheory.Definitions.Functions.Injective
import MkLib.SetTheory.Definitions.Functions.Surjective

namespace MkLib

/--
  `f` is a bijection from `X` to `Y` iff `f` is a function from `X` to `Y`,
  `f` is injective, and `f` is surjective onto `Y`.

  Matches clause (iii) of Definition ``injective, surjective, and bijective functions''
  in `the theory-node`.
-/
def IsBijectiveFrom (f X Y : Class) : Prop :=
  IsFunctionFrom f X Y ∧ IsInjective f ∧ IsSurjectiveOnto f Y

end MkLib
