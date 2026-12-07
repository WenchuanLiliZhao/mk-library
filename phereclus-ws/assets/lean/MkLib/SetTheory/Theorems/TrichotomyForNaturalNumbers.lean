/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/0KPUkVAI7zRY-mfSVix3J

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Classes.EmptyClass
import MkLib.SetTheory.Definitions.Numbers.NaturalNumber
import MkLib.SetTheory.Definitions.Recursion.SuccessorFunction
import MkLib.SetTheory.Theorems.MathematicalInduction
import MkLib.SetTheory.Theorems.NaturalNumberClassIsTransitive
import MkLib.SetTheory.Theorems.RegularityOfMembershipOnNaturalNumbers
import MkLib.SetTheory.Theorems.ZeroIsMinimalInNaturalNumbers

namespace MkLib

private theorem succMk_mem_of_mem_naturalNumbers {n k : Class}
    (hn : n ∈ naturalNumbers) (hk : k ∈ n)
    (hne : n ≠ succMk k (isElement_of_mem_naturalNumbers (naturalNumberClass_isTransitive hn hk))) :
    succMk k (isElement_of_mem_naturalNumbers (naturalNumberClass_isTransitive hn hk)) ∈ n := by
  have h :=
    natural_induction
      (P := fun n =>
        ∀ (hn : n ∈ naturalNumbers) (k : Class) (hk : k ∈ n)
            (hne : n ≠ succMk k (isElement_of_mem_naturalNumbers (naturalNumberClass_isTransitive hn hk))),
          succMk k (isElement_of_mem_naturalNumbers (naturalNumberClass_isTransitive hn hk)) ∈ n)
      (by intro _ k hk hne; exact absurd hk (not_mem_emptyClass k))
      (by
        intro m hm ih
        intro hn k hk hne
        rw [mem_succMk_iff m k (isElement_of_mem_naturalNumbers hm)] at hk
        cases hk with
        | inl hk_m =>
          have hmel_k :=
            isElement_of_mem_naturalNumbers (naturalNumberClass_isTransitive hm hk_m)
          have hmel := isElement_of_mem_naturalNumbers hm
          by_cases heq' : m = succMk k hmel_k
          · rw [← heq']
            exact (mem_succMk_iff m m hmel).mpr (Or.inr rfl)
          · exact (mem_succMk_iff m (succMk k hmel_k) hmel).mpr (Or.inl (ih hm k hk_m heq'))
        | inr heq =>
          subst heq
          exact absurd rfl hne)
  exact (h n hn hn) k hk hne

private theorem mem_or_eq_or_mem_naturalNumbers {m n : Class}
    (hm : m ∈ naturalNumbers) (hn : n ∈ naturalNumbers) :
    m ∈ n ∨ m = n ∨ n ∈ m := by
  exact natural_induction
    (P := fun n => ∀ m (hm : m ∈ naturalNumbers), m ∈ n ∨ m = n ∨ n ∈ m)
    (by
      intro m hm
      rcases emptyClass_in_or_eq_mem_naturalNumbers m hm with hm0 | heqm
      · exact Or.inr (Or.inr hm0)
      · exact Or.inr (Or.inl heqm))
    (by
      intro k hk ih m hm
      rcases ih m hm with hkm | heqk | hmk
      · exact Or.inl ((mem_succMk_iff k m (isElement_of_mem_naturalNumbers hk)).mpr (Or.inl hkm))
      · exact Or.inl ((mem_succMk_iff k m (isElement_of_mem_naturalNumbers hk)).mpr (Or.inr heqk))
      · by_cases heq : m = succMk k (isElement_of_mem_naturalNumbers hk)
        · exact Or.inr (Or.inl heq)
        · exact Or.inr (Or.inr (succMk_mem_of_mem_naturalNumbers hm hmk heq)))
    n hn m hm

theorem trichotomy_for_naturalNumbers {m n : Class}
    (hm : m ∈ naturalNumbers) (hn : n ∈ naturalNumbers) :
    (m ∈ n ∨ m = n ∨ n ∈ m) ∧
    (m ∈ n → m ≠ n) ∧
    (m ∈ n → n ∉ m) ∧
    (m = n → n ∉ m) := by
  have hex := mem_or_eq_or_mem_naturalNumbers hm hn
  constructor
  · rcases hex with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  constructor
  · intro hmn heq
    subst heq
    exact not_mem_self_of_mem_naturalNumbers hn hmn
  constructor
  · intro hmn hnm
    exact not_mem_mutual_of_mem_naturalNumbers hm hn ⟨hmn, hnm⟩
  · intro heq hnm
    subst heq
    exact not_mem_self_of_mem_naturalNumbers hm hnm

end MkLib
