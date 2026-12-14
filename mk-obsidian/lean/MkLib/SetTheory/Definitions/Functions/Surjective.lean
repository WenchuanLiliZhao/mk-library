/-
  mklib:link node=wiki-nodes/set-theory/surjective.md
-/

import MkLib.SetTheory.Definitions.Functions.Function
import MkLib.SetTheory.Definitions.Relations.RelationRange

namespace MkLib

/-- A function `f` is surjective onto `Y` iff the range of `f` is `Y`. -/
def IsSurjectiveOnto (f Y : Class) : Prop :=
  ∃ hf : IsFunction f, relationRange f hf.1 = Y

end MkLib
