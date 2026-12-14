/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/nQBTHK5779vKNviZRm45t

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Functions.FunctionFrom
import MkLib.SetTheory.Definitions.Functions.Injective

namespace MkLib

/--
  `X` embeds into `Y` iff there is an injective function from `X` to `Y`.

  Matches Definition ``embedding'' in `the theory-node`.
-/
def embedsInto (X Y : Class) : Prop :=
  ∃ (f : Class), IsFunctionFrom f X Y ∧ IsInjective f

end MkLib
