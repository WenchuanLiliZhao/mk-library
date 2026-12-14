/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/S7WiOM7dymEyCNiwctMxt

  Coverage failed. The clause m to the successor of n equals m to the n times m states right
  multiplication. expNat_succ concludes mulNat m (expNat m n), that is m times m to the n. The
  coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Numbers.Exponentiation
import MkLib.SetTheory.Definitions.Numbers.Multiplication
import MkLib.SetTheory.Definitions.Numbers.OneNat
import MkLib.SetTheory.Definitions.Recursion.RecIterFromPrimRec

namespace MkLib

theorem expNat_zero (m : Class) (hm : m ∈ naturalNumbers) :
    expNat m emptyClass hm emptyClass_mem_naturalNumbers = oneNat := by
  dsimp [expNat]
  rw [recIterAt_zero]

theorem expNat_succ (m n : Class) (hm : m ∈ naturalNumbers) (hn : n ∈ naturalNumbers) :
    expNat m (succMk n (isElement_of_mem_naturalNumbers hn)) hm (succMk_mem_naturalNumbers hn) =
      mulNat m (expNat m n hm hn) hm (expNat_mem m n hm hn) := by
  dsimp [expNat]
  have hz := expNat_mem m n hm hn
  have hstep :=
    recIterAt_succ naturalNumbers oneNat (mulLeftMGraph m hm) isElement_naturalNumbers
      oneNat_mem_naturalNumbers (isFunctionFromInto_mulLeftMGraph m hm) n hn
      (mulNat m (expNat m n hm hn) hm hz)
      (mulNat_mem m (expNat m n hm hn) hm hz)
      (memRelPair_mulLeftMGraph m hm (expNat m n hm hn) hz)
  calc
    recIterAt naturalNumbers oneNat (mulLeftMGraph m hm) isElement_naturalNumbers oneNat_mem_naturalNumbers
        (isFunctionFromInto_mulLeftMGraph m hm) (succMk n (isElement_of_mem_naturalNumbers hn))
        (succMk_mem_naturalNumbers hn)
        = mulNat m (expNat m n hm hn) hm hz := hstep
    _ = mulNat m (recIterAt naturalNumbers oneNat (mulLeftMGraph m hm) isElement_naturalNumbers
          oneNat_mem_naturalNumbers (isFunctionFromInto_mulLeftMGraph m hm) n hn) hm
        (recIterAt_mem naturalNumbers oneNat (mulLeftMGraph m hm) isElement_naturalNumbers
          oneNat_mem_naturalNumbers (isFunctionFromInto_mulLeftMGraph m hm) n hn) := rfl

end MkLib
