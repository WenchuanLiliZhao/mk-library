/-
  mklib:companion of=assets/lean/MkLib/SetTheory/Definitions/Numbers/NaturalNumber.lean
  The natural number `1 := successor(0)`.
  Helper for exponentiation; no TeX node.
-/

import MkLib.SetTheory.Definitions.Numbers.NaturalNumber

namespace MkLib

noncomputable def oneNat : Class :=
  succMk emptyClass (isElement_of_mem_naturalNumbers emptyClass_mem_naturalNumbers)

abbrev oneNat_mem_naturalNumbers : oneNat ∈ naturalNumbers :=
  succMk_mem_naturalNumbers emptyClass_mem_naturalNumbers

end MkLib
