/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/fzEABqrRSkqLeGUh7Wopj
-/

import MkLib.SetTheory.Definitions.Numbers.NaturalNumber
import MkLib.SetTheory.Definitions.Ordinals.FiniteOrdinal
import MkLib.SetTheory.Definitions.Ordinals.OrdinalNumber
import MkLib.SetTheory.Theorems.HartogsSet
import MkLib.SetTheory.Theorems.OmegaEqualsNaturalNumbers

namespace MkLib

/-- The least uncountable ordinal, \(\omega_1 = \mathrm{Hartogs}(\omega)\). -/
noncomputable def omegaOne : Class :=
  hartogs omega

theorem isElement_omega : IsElement omega := by
  rw [omega_equals_naturalNumbers]
  exact isElement_naturalNumbers

theorem omegaOne_isOrdinal : IsOrdinal omegaOne :=
  hartogs_isOrdinal isElement_omega

theorem omegaOne_mem_ordinals : omegaOne ∈ ordinals :=
  (mem_ordinals_iff' omegaOne).mpr omegaOne_isOrdinal

theorem mem_omegaOne_iff' (α : Class) :
    α ∈ omegaOne ↔ α ∈ ordinals ∧ embedsInto α omega :=
  mem_hartogs_iff' omega α

end MkLib
