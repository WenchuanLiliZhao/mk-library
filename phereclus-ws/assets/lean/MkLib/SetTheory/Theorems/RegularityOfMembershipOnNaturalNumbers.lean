/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/Hc8m73YH9gQ3NOGm3P-XR

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Classes.EmptyClass
import MkLib.SetTheory.Axioms.Extensionality
import MkLib.SetTheory.Definitions.Numbers.NaturalNumber
import MkLib.SetTheory.Definitions.Recursion.SuccessorFunction
import MkLib.SetTheory.Theorems.MathematicalInduction
import MkLib.SetTheory.Theorems.NaturalNumbersAreTransitive

namespace MkLib

theorem not_mem_self_of_mem_naturalNumbers {n : Class} (hn : n ∈ naturalNumbers) : n ∉ n := by
  refine mathematical_induction (P := fun k => k ∉ k) ?_ ?_ n hn
  · exact not_mem_emptyClass ∅
  · intro m hm hmih hmem
    rw [mem_succMk_iff m _ (isElement_of_mem_naturalNumbers hm)] at hmem
    cases hmem with
    | inl hsucc_in_m =>
      have hmTr := naturalNumbers_are_transitive m hm
      have h_succ_sub_m : succMk m (isElement_of_mem_naturalNumbers hm) ⊆ m :=
        fun y hy => hmTr (succMk m (isElement_of_mem_naturalNumbers hm)) hsucc_in_m y hy
      have hMemSucc : m ∈ succMk m (isElement_of_mem_naturalNumbers hm) :=
        (mem_succMk_iff m m (isElement_of_mem_naturalNumbers hm)).mpr (Or.inr rfl)
      exact hmih (h_succ_sub_m m hMemSucc)
    | inr heq =>
      have hMemSucc : m ∈ succMk m (isElement_of_mem_naturalNumbers hm) :=
        (mem_succMk_iff m m (isElement_of_mem_naturalNumbers hm)).mpr (Or.inr rfl)
      rw [heq] at hMemSucc
      exact hmih hMemSucc

theorem not_mem_mutual_of_mem_naturalNumbers {m n : Class}
    (hm : m ∈ naturalNumbers) (hn : n ∈ naturalNumbers) : ¬(m ∈ n ∧ n ∈ m) := by
  rintro ⟨hmn, hnm⟩
  have htrN := naturalNumbers_are_transitive n hn
  have htrM := naturalNumbers_are_transitive m hm
  have hsub1 : m ⊆ n := fun x hx => htrN m hmn x hx
  have hsub2 : n ⊆ m := fun x hx => htrM n hnm x hx
  have heq : m = n :=
    extensionality fun x => Iff.intro (fun h => hsub1 x h) (fun h => hsub2 x h)
  rw [heq] at hmn
  exact not_mem_self_of_mem_naturalNumbers hn hmn

end MkLib
