/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/9_V_gvid_BKWY3Fx9GYBH

  The coverage review is stale: the statement, the linked module changed since the review.
-/

import MkLib.SetTheory.Definitions.Functions.FunctionFrom
import MkLib.SetTheory.Definitions.Functions.Injective
import MkLib.SetTheory.Definitions.Functions.Surjective

namespace MkLib

/--
  `f` is a bijection from `X` to `Y` iff `f` is a function from `X` to `Y`,
  `f` is injective, and `f` is surjective onto `Y`.

  Matches the condition that `f` is bijective from `X` to `Y`
  in `the theory-node`.
-/
def IsBijectiveFrom (f X Y : Class) : Prop :=
  IsFunctionFrom f X Y ∧ IsInjective f ∧ IsSurjectiveOnto f Y

end MkLib
