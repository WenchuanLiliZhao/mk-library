/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/UliaAPVw5fj5zp8OtqQdK

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Numbers.NaturalNumber
import MkLib.SetTheory.Definitions.Recursion.SuccessorFunction
import MkLib.SetTheory.Theorems.RegularityOfMembershipOnNaturalNumbers
import MkLib.SetTheory.Theorems.ZeroIsNotASuccessor

namespace MkLib

theorem succMk_injective_on_naturalNumbers {m n : Class} (hm : m ∈ naturalNumbers) (hn : n ∈ naturalNumbers)
    (h : succMk m (isElement_of_mem_naturalNumbers hm) = succMk n (isElement_of_mem_naturalNumbers hn)) :
    m = n := by
  refine Classical.byContradiction fun hne => ?_
  have hm' : m ∈ succMk n (isElement_of_mem_naturalNumbers hn) := by
    rw [← h]
    exact x_mem_succMk m (isElement_of_mem_naturalNumbers hm)
  rw [mem_succMk_iff n m (isElement_of_mem_naturalNumbers hn)] at hm'
  cases hm' with
  | inl hmn =>
    have hn' : n ∈ succMk m (isElement_of_mem_naturalNumbers hm) := by
      rw [h]
      exact x_mem_succMk n (isElement_of_mem_naturalNumbers hn)
    rw [mem_succMk_iff m n (isElement_of_mem_naturalNumbers hm)] at hn'
    cases hn' with
    | inl hnm => exact absurd ⟨hmn, hnm⟩ (not_mem_mutual_of_mem_naturalNumbers hm hn)
    | inr he => exact hne (Eq.symm he)
  | inr he => exact hne he

end MkLib
