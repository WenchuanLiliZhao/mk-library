/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/M4kJ5pIGwZst2MuxPP_Yz

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Classes.EmptyClass
import MkLib.SetTheory.Definitions.Numbers.NaturalNumber
import MkLib.SetTheory.Theorems.MathematicalInduction

namespace MkLib

theorem emptyClass_in_or_eq_mem_naturalNumbers (n : Class) (hn : n ∈ naturalNumbers) :
    ∅ ∈ n ∨ n = ∅ := by
  refine mathematical_induction (P := fun k => ∅ ∈ k ∨ k = ∅) ?_ ?_ n hn
  · right; rfl
  · intro m hm ih
    cases ih with
    | inl hem =>
      left
      exact (mem_succMk_iff m _ (isElement_of_mem_naturalNumbers hm)).mpr (Or.inl hem)
    | inr heq =>
      subst heq
      left
      exact (mem_succMk_iff ∅ ∅ isElement_emptyClass).mpr (Or.inr rfl)

end MkLib
