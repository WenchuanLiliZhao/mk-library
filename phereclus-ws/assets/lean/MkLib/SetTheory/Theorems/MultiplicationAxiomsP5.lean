/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/NRurqJzxxC6yTfZp69IKi

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Numbers.Multiplication

namespace MkLib

theorem mulNat_right_zero (m : Class) (hm : m ∈ naturalNumbers) :
    mulNat m emptyClass hm emptyClass_mem_naturalNumbers = emptyClass :=
  mulNat_zero m hm

theorem mulNat_right_succ (m k : Class) (hm : m ∈ naturalNumbers) (hk : k ∈ naturalNumbers) :
    mulNat m (succMk k (isElement_of_mem_naturalNumbers hk)) hm (succMk_mem_naturalNumbers hk) =
      addNat (mulNat m k hm hk) m (mulNat_mem m k hm hk) hm :=
  mulNat_succ m k hm hk

end MkLib
