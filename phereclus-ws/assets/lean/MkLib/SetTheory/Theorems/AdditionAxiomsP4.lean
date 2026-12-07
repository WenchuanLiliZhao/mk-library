/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/mN_-gPQYtIGiAJNYvZHil

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Numbers.Addition

namespace MkLib

theorem addNat_right_zero (m : Class) (hm : m ∈ naturalNumbers) :
    addNat m emptyClass hm emptyClass_mem_naturalNumbers = m :=
  addNat_zero m hm

theorem addNat_right_succ (m k : Class) (hm : m ∈ naturalNumbers) (hk : k ∈ naturalNumbers) :
    addNat m (succMk k (isElement_of_mem_naturalNumbers hk)) hm (succMk_mem_naturalNumbers hk) =
      succMk (addNat m k hm hk) (isElement_of_mem_naturalNumbers (addNat_mem m k hm hk)) :=
  addNat_succ m k hm hk

end MkLib
