/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/D4L86qE-_MTL3RTW5T0un
-/

import MkLib.SetTheory.Definitions.Ordinals.OrdinalMultiplication

namespace MkLib

theorem ordinalProduct_isOrdinal (α β : Class) (hα : α ∈ ordinals) (hβ : β ∈ ordinals) :
    ordinalMul α β hα hβ ∈ ordinals :=
  (mem_ordinals_iff' _).mpr (ordinalMul_isOrdinal hα hβ)

end MkLib
