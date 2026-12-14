/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/8qlaq-6pTrtbLTjWZIpBe

  Coverage failed. The statement quantifies for all n and x in the natural numbers, so
  membership of x is a hypothesis. naturalNumberClass_isTransitive assumes only that n is a
  natural number and x belongs to n, and concludes that x is a natural number. The coverage
  review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Classes.EmptyClass
import MkLib.SetTheory.Definitions.Numbers.NaturalNumber
import MkLib.SetTheory.Definitions.Recursion.SuccessorFunction
import MkLib.SetTheory.Theorems.MathematicalInduction

namespace MkLib

private theorem mem_inductive_of_mem_naturalNumbers {n x : Class}
    (hn : n ∈ naturalNumbers) (hx : x ∈ n) :
    ∀ I, IsInductiveClass I → x ∈ I := by
  have hmel := isElement_of_mem_naturalNumbers hn
  refine mathematical_induction
    (P := fun k => ∀ x, x ∈ k → ∀ I, IsInductiveClass I → x ∈ I) ?_ ?_ n hn x hx
  · intro x hx I _
    exact absurd hx (not_mem_emptyClass x)
  · intro m hm ih x hx I hI
    rw [mem_succMk_iff m x (isElement_of_mem_naturalNumbers hm)] at hx
    cases hx with
    | inl hxm => exact ih x hxm I hI
    | inr heq => exact heq ▸ (mem_naturalNumbers_iff m).mp hm |>.1 I hI

theorem naturalNumberClass_isTransitive {n x : Class}
    (hn : n ∈ naturalNumbers) (hx : x ∈ n) : x ∈ naturalNumbers := by
  rw [mem_naturalNumbers_iff]
  refine ⟨fun I hI => mem_inductive_of_mem_naturalNumbers hn hx I hI, ?_⟩
  exact mem_implies_isElement x n hx

end MkLib
