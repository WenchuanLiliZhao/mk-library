/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/RgiUJu-uoSHo2Cz0VDRTM

  Coverage failed. The body claims that equal tuples of ordinals of positive finite lengths have
  equal length and equal components. The main declaration states that successor Cartesian powers
  of the ordinals are disjoint for distinct natural-number exponents. The coverage review is
  stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Ordinals.OrdinalNumber
import MkLib.SetTheory.Definitions.PairsAndProducts.CartesianProduct
import MkLib.SetTheory.Definitions.Recursion.IterationOfCartesianProduct
import MkLib.SetTheory.Theorems.MathematicalInduction
import MkLib.SetTheory.Theorems.NoOrdinalIsAnOrderedPair
import MkLib.SetTheory.Theorems.OrderedPairCharacterization
import MkLib.SetTheory.Theorems.RecursiveFunctionFromInjectionIsInjective
import MkLib.SetTheory.Theorems.SuccessorInjectiveOnNaturalNumbers

namespace MkLib

/--
  `ordinals^{m⁺}` and `ordinals^{n⁺}` are disjoint when `m ≠ n`.
  Here `cartesianPower ordinals k _` is `ordinals^{k⁺}`.
-/
private theorem cartesianPower_proof_irrel {X k : Class} (hk hk' : k ∈ naturalNumbers) :
    cartesianPower X k hk = cartesianPower X k hk' :=
  cartPowerRel_unique (succMk_mem_naturalNumbers hk)
    (cartPowerRel_cartesianPower X k hk)
    (cartPowerRel_cartesianPower X k hk')

theorem cartesianPower_ordinals_disjoint {m n : Class}
    (hm : m ∈ naturalNumbers) (hn : n ∈ naturalNumbers) (hne : m ≠ n) {z : Class}
    (hz : z ∈ cartesianPower ordinals m hm) :
    z ∉ cartesianPower ordinals n hn := by
  have h := mathematical_induction
    (P := fun m => ∀ (hm : m ∈ naturalNumbers) (n : Class) (hn : n ∈ naturalNumbers),
      m ≠ n → ∀ {z : Class}, z ∈ cartesianPower ordinals m hm → z ∉ cartesianPower ordinals n hn)
    (by
      intro hm n hn hne z hz hz'
      rcases nat_eq_empty_or_succ n hn with rfl | ⟨k, hk, rfl⟩
      · exact hne rfl
      · have hzCanon : z ∈ cartesianPower ordinals emptyClass emptyClass_mem_naturalNumbers := by
          rw [← cartesianPower_proof_irrel hm emptyClass_mem_naturalNumbers]
          exact hz
        have hz0 : z ∈ ordinals := by
          rw [cartesianPower_one] at hzCanon
          exact hzCanon
        have hIs : IsOrdinal z := (mem_ordinals_iff' z).mp hz0
        have hzCanon' : z ∈
            cartesianPower ordinals (succMk k (isElement_of_mem_naturalNumbers hk))
              (succMk_mem_naturalNumbers hk) := by
          rw [← cartesianPower_proof_irrel hn (succMk_mem_naturalNumbers hk)]
          exact hz'
        have hzPair : z ∈ cartesianProduct (cartesianPower ordinals k hk) ordinals := by
          rw [cartesianPower_succ] at hzCanon'
          exact hzCanon'
        rw [mem_cartesianProduct_iff'] at hzPair
        obtain ⟨x, α, hx, hα, rfl, _, _⟩ := hzPair
        exact not_orderedPair_of_isOrdinal hIs hx hα rfl)
    (by
      intro m hm ih hmSucc n hn hne z hz hz'
      rcases nat_eq_empty_or_succ n hn with rfl | ⟨k, hk, rfl⟩
      · have hzCanon : z ∈ cartesianPower ordinals emptyClass emptyClass_mem_naturalNumbers := by
          rw [← cartesianPower_proof_irrel hn emptyClass_mem_naturalNumbers]
          exact hz'
        have hz0 : z ∈ ordinals := by
          rw [cartesianPower_one] at hzCanon
          exact hzCanon
        have hIs : IsOrdinal z := (mem_ordinals_iff' z).mp hz0
        have hzCanon' : z ∈
            cartesianPower ordinals (succMk m (isElement_of_mem_naturalNumbers hm))
              (succMk_mem_naturalNumbers hm) := by
          rw [← cartesianPower_proof_irrel hmSucc (succMk_mem_naturalNumbers hm)]
          exact hz
        have hzPair : z ∈ cartesianProduct (cartesianPower ordinals m hm) ordinals := by
          rw [cartesianPower_succ] at hzCanon'
          exact hzCanon'
        rw [mem_cartesianProduct_iff'] at hzPair
        obtain ⟨x, α, hx, hα, rfl, _, _⟩ := hzPair
        exact not_orderedPair_of_isOrdinal hIs hx hα rfl
      · have hmk : m ≠ k := by
          intro heq
          apply hne
          subst heq
          rfl
        have hzCanon : z ∈
            cartesianPower ordinals (succMk m (isElement_of_mem_naturalNumbers hm))
              (succMk_mem_naturalNumbers hm) := by
          rw [← cartesianPower_proof_irrel hmSucc (succMk_mem_naturalNumbers hm)]
          exact hz
        have hzPair : z ∈ cartesianProduct (cartesianPower ordinals m hm) ordinals := by
          rw [cartesianPower_succ] at hzCanon
          exact hzCanon
        have hzCanon' : z ∈
            cartesianPower ordinals (succMk k (isElement_of_mem_naturalNumbers hk))
              (succMk_mem_naturalNumbers hk) := by
          rw [← cartesianPower_proof_irrel hn (succMk_mem_naturalNumbers hk)]
          exact hz'
        have hzPair' : z ∈ cartesianProduct (cartesianPower ordinals k hk) ordinals := by
          rw [cartesianPower_succ] at hzCanon'
          exact hzCanon'
        rw [mem_cartesianProduct_iff'] at hzPair hzPair'
        obtain ⟨x, α, hx, hα, rfl, hxpow, _⟩ := hzPair
        obtain ⟨y, β, hy, hβ, hxy, hypow, _⟩ := hzPair'
        have ⟨hxeq, _⟩ := (orderedPair_eq_iff hx hα hy hβ).mp hxy
        subst hxeq
        exact (ih hm k hk hmk hxpow) hypow)
    m hm
  exact h hm n hn hne hz

theorem cartesianPower_ordinals_pos_disjoint {k ℓ : Class}
    (_hk : k ∈ naturalNumbers) (_hℓ : ℓ ∈ naturalNumbers)
    (_hk0 : k ≠ emptyClass) (_hℓ0 : ℓ ≠ emptyClass) (hne : k ≠ ℓ)
    {m n : Class} (hm : m ∈ naturalNumbers) (hn : n ∈ naturalNumbers)
    (hk_succ : k = succMk m (isElement_of_mem_naturalNumbers hm))
    (hℓ_succ : ℓ = succMk n (isElement_of_mem_naturalNumbers hn))
    {z : Class} (hz : z ∈ cartesianPower ordinals m hm) :
    z ∉ cartesianPower ordinals n hn := by
  have hmn : m ≠ n := by
    intro heq
    apply hne
    subst heq
    rw [hk_succ, hℓ_succ]
  exact cartesianPower_ordinals_disjoint hm hn hmn hz

theorem cartesianPower_ordinals_succ_components {k : Class} (_hk : k ∈ naturalNumbers)
    {x α y β : Class} (hx : IsElement x) (hα : IsElement α) (hy : IsElement y) (hβ : IsElement β)
    (h : orderedPair x α hx hα = orderedPair y β hy hβ) :
    x = y ∧ α = β :=
  (orderedPair_eq_iff hx hα hy hβ).mp h

end MkLib
