/-
  mklib:link node=wiki-nodes/set-theory/bijective.md

  In the note, classes `X` and `Y` are equipotent, written `X ∼ₑ Y`,
  when there is a bijection between `X` and `Y`.
  The word is not defined here. It is read as
  `∃ f, IsBijectiveFrom f X Y`.
-/

import MkLib.SetTheory.Definitions.Functions.FunctionFrom
import MkLib.SetTheory.Definitions.Functions.Injective
import MkLib.SetTheory.Definitions.Functions.Surjective

namespace MkLib

/--
  A function `f` is a bijection between `X` and `Y` iff `f` is a function between `X` and `Y`
  whose domain is `X`, `f` is injective, and `f` is surjective onto `Y`.
-/
def IsBijectiveFrom (f X Y : Class) : Prop :=
  IsFunctionFrom f X Y ∧ IsInjective f ∧ IsSurjectiveOnto f Y

end MkLib
