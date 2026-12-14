/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/nakv1D7u35O3AmhA14J9L
-/

import MkLib.SetTheory.Definitions.Ordinals.OrdinalExponentiation

namespace MkLib

theorem ordinalPower_isOrdinal (α β : Class) (hα : α ∈ ordinals) (hβ : β ∈ ordinals) :
    ordinalExp α β hα hβ ∈ ordinals ∧
      ordinalExp α (succMk β (mem_implies_isElement β ordinals hβ)) hα
          ((mem_ordinals_iff' _).mpr
            (succMk_isOrdinal_of_isOrdinal ((mem_ordinals_iff' β).mp hβ))) =
        ordinalMul (ordinalExp α β hα hβ) α
          ((mem_ordinals_iff' _).mpr (ordinalExp_isOrdinal hα hβ)) hα :=
  ⟨(mem_ordinals_iff' _).mpr (ordinalExp_isOrdinal hα hβ), ordinalExp_succ α β hα hβ⟩

end MkLib
