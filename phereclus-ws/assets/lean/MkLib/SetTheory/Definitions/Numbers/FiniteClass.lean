/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/dvkNAzm2I8fARhiVzKk_K

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Functions.EmbedsInto
import MkLib.SetTheory.Definitions.Numbers.NaturalNumber

namespace MkLib

/-- `A` is finite iff it embeds into some `n ∈ ℕ`. -/
abbrev IsFinite (A : Class) : Prop :=
  ∃ n, n ∈ naturalNumbers ∧ embedsInto A n

/-- `A` is infinite iff it is not finite. -/
abbrev IsInfinite (A : Class) : Prop :=
  ¬IsFinite A

end MkLib
