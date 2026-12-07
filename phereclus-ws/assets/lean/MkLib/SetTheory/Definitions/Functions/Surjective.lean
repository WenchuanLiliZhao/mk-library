/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/9_V_gvid_BKWY3Fx9GYBH

  The coverage review is stale: the statement, the linked module changed since the review.
-/

import MkLib.SetTheory.Definitions.Relations.RelationRange

namespace MkLib

/--
  `f` is surjective onto `Y` iff the range of `f` is exactly `Y`.

  Matches: $f$ is surjective onto $Y$ iff $\ran(f) = Y$ in `the theory-node`.
-/
def IsSurjectiveOnto (f Y : Class) : Prop :=
  relationRange f = Y

end MkLib
