/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/czVnbS8Raxlo3aC8Iu9HJ
-/

import MkLib.SetTheory.Definitions.Ordinals.OrdinalAddition

namespace MkLib

theorem ordinalSum_isOrdinal (α β : Class) (hα : α ∈ ordinals) (hβ : β ∈ ordinals) :
    ordinalAdd α β ((mem_ordinals_iff' α).mp hα).1 hβ ∈ ordinals :=
  (mem_ordinals_iff' _).mpr (ordinalAdd_isOrdinal hα hβ)

end MkLib
