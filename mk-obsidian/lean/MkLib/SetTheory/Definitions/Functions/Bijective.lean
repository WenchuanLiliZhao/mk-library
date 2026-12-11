/-
  mklib:link node=wiki-nodes/set-theory/bijective.md

  In the note, classes `X` and `Y` are equipotent, written `X ≈ Y`,
  when there is a bijection from `X` to `Y`.
  The word is not defined here. It is read as
  `∃ f, IsBijectiveFrom f X Y`.
-/

import MkLib.SetTheory.Definitions.Functions.FunctionFrom
import MkLib.SetTheory.Definitions.Functions.Injective
import MkLib.SetTheory.Definitions.Functions.Surjective

namespace MkLib

/--
  A function `f` is bijective from `X` to `Y` iff `f` is a function from `X` to `Y`,
  `f` is injective, and `f` is surjective onto `Y`.
-/
def IsBijectiveFrom (f X Y : Class) : Prop :=
  IsFunctionFrom f X Y ∧ IsInjective f ∧ IsSurjectiveOnto f Y

end MkLib
