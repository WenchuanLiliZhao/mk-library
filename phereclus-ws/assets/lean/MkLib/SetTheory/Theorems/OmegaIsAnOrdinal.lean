/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/x5aer4lh6tAk06G3VX45C

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Ordinals.FiniteOrdinal
import MkLib.SetTheory.Definitions.Numbers.NaturalNumber
import MkLib.SetTheory.Definitions.Ordinals.OrdinalNumber
import MkLib.SetTheory.Theorems.NaturalNumberClassIsTransitive
import MkLib.SetTheory.Theorems.NaturalNumbersAreWellOrdered
import MkLib.SetTheory.Theorems.OmegaEqualsNaturalNumbers

namespace MkLib

theorem omega_is_an_ordinal : IsOrdinal naturalNumbers :=
  ⟨isElement_naturalNumbers,
    fun _ hn _ hx => naturalNumberClass_isTransitive hn hx,
    naturalNumbers_are_wellOrderedByMembership⟩

theorem naturalNumbers_mem_ordinals : naturalNumbers ∈ ordinals :=
  (mem_ordinals_iff' naturalNumbers).mpr omega_is_an_ordinal

theorem omega_mem_ordinals : omega ∈ ordinals :=
  omega_equals_naturalNumbers ▸ naturalNumbers_mem_ordinals

end MkLib
