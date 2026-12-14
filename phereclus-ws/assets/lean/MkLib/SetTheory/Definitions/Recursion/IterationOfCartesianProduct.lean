/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/xliqbX6u5CoDsRcEWREdH

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.CartesianProduct
import MkLib.SetTheory.Definitions.Numbers.NaturalNumber
import MkLib.SetTheory.Theorems.MathematicalInduction
import MkLib.SetTheory.Theorems.SuccessorInjectiveOnNaturalNumbers
import MkLib.SetTheory.Theorems.ZeroIsNotASuccessor

namespace MkLib

/--
  Inductive specification of Cartesian powers for `n ≥ 1`: `CartPowerRel X n P` means `P = X^n`.
-/
inductive CartPowerRel (X : Class) : Class → Class → Prop
| one : CartPowerRel X (succMk emptyClass (isElement_of_mem_naturalNumbers emptyClass_mem_naturalNumbers)) X
| succ {k Pk} (hk : k ∈ naturalNumbers) (_ : True)
    (h : CartPowerRel X (succMk k (isElement_of_mem_naturalNumbers hk)) Pk) :
    CartPowerRel X
      (succMk (succMk k (isElement_of_mem_naturalNumbers hk))
        (isElement_of_mem_naturalNumbers (succMk_mem_naturalNumbers hk)))
      (cartesianProduct Pk X)

theorem cartPowerRel_cases_succ {X : Class} {n P : Class} (h : CartPowerRel X n P) :
    n = succMk emptyClass (isElement_of_mem_naturalNumbers emptyClass_mem_naturalNumbers) ∨
      ∃ (k : Class) (hk : k ∈ naturalNumbers) (Pk : Class),
        CartPowerRel X (succMk k (isElement_of_mem_naturalNumbers hk)) Pk ∧
          n = succMk (succMk k (isElement_of_mem_naturalNumbers hk))
              (isElement_of_mem_naturalNumbers (succMk_mem_naturalNumbers hk)) ∧
            P = cartesianProduct Pk X := by
  cases h with
  | one => left; rfl
  | succ hk _ sub =>
    right
    exact ⟨_, hk, _, sub, rfl, rfl⟩

theorem cartPowerRel_result_one {X P : Class}
    (h : CartPowerRel X (succMk emptyClass (isElement_of_mem_naturalNumbers emptyClass_mem_naturalNumbers)) P) :
    P = X :=
  CartPowerRel.rec (motive := fun n P _ =>
      n = succMk emptyClass (isElement_of_mem_naturalNumbers emptyClass_mem_naturalNumbers) → P = X)
    (fun _ => rfl)
    (fun {k _} hk _ _ _ hn =>
      have hsucc := succMk_injective_on_naturalNumbers (succMk_mem_naturalNumbers hk) emptyClass_mem_naturalNumbers hn
      False.elim (emptyClass_ne_succMk k (isElement_of_mem_naturalNumbers hk) hsucc))
    h rfl

theorem cartPowerRel_unique {X : Class} {n P Q : Class} (hn : n ∈ naturalNumbers)
    (hP : CartPowerRel X n P) (hQ : CartPowerRel X n Q) : P = Q := by
  revert Q hQ
  induction hP with
  | one =>
    intro Q hQ
    exact (cartPowerRel_result_one hQ).symm
  | succ hkMem _ sub ih =>
    intro Q hQ
    rcases cartPowerRel_cases_succ hQ with h1 | ⟨k', hk', Qk, sub', hnRel, hQ_eq⟩
    · have hsucc := succMk_injective_on_naturalNumbers (succMk_mem_naturalNumbers hkMem) emptyClass_mem_naturalNumbers h1
      exact False.elim (emptyClass_ne_succMk _ (isElement_of_mem_naturalNumbers hkMem) hsucc)
    · have hsucc_eq := succMk_injective_on_naturalNumbers (succMk_mem_naturalNumbers hkMem) (succMk_mem_naturalNumbers hk') hnRel
      have hk_eq := succMk_injective_on_naturalNumbers hkMem hk' hsucc_eq
      subst hk_eq
      have hPk_eq := ih (succMk_mem_naturalNumbers hkMem) sub'
      rw [hQ_eq, hPk_eq]

theorem cartPowerRel_exists_succ (X : Class) (k : Class) (hk : k ∈ naturalNumbers) :
    ∃ P, CartPowerRel X (succMk k (isElement_of_mem_naturalNumbers hk)) P := by
  have h := mathematical_induction
    (P := fun m => ∀ (hm : m ∈ naturalNumbers), ∃ P, CartPowerRel X (succMk m (isElement_of_mem_naturalNumbers hm)) P)
    (by intro hm; exact ⟨X, CartPowerRel.one⟩)
    (by intro m hm ih _; rcases ih hm with ⟨Pk, hPk⟩; exact ⟨cartesianProduct Pk X, CartPowerRel.succ hm trivial hPk⟩)
    k hk
  exact h hk

/--
  For `k ∈ ℕ`, `cartesianPower X k hk` is `X^{k^+}`: `X^1 = X` and `X^{k^{++}} = X^{k^+} × X`.
-/
noncomputable def cartesianPower (X : Class) (k : Class) (hk : k ∈ naturalNumbers) : Class :=
  Classical.choose (cartPowerRel_exists_succ X k hk)

theorem cartPowerRel_cartesianPower (X : Class) (k : Class) (hk : k ∈ naturalNumbers) :
    CartPowerRel X (succMk k (isElement_of_mem_naturalNumbers hk)) (cartesianPower X k hk) :=
  Classical.choose_spec (cartPowerRel_exists_succ X k hk)

theorem cartesianPower_one (X : Class) :
    cartesianPower X emptyClass emptyClass_mem_naturalNumbers = X :=
  cartPowerRel_unique (succMk_mem_naturalNumbers emptyClass_mem_naturalNumbers)
    (cartPowerRel_cartesianPower X emptyClass emptyClass_mem_naturalNumbers) CartPowerRel.one

theorem cartesianPower_succ (X : Class) (k : Class) (hk : k ∈ naturalNumbers) :
    cartesianPower X (succMk k (isElement_of_mem_naturalNumbers hk)) (succMk_mem_naturalNumbers hk) =
      cartesianProduct (cartesianPower X k hk) X := by
  have rel := cartPowerRel_cartesianPower X (succMk k (isElement_of_mem_naturalNumbers hk)) (succMk_mem_naturalNumbers hk)
  rcases cartPowerRel_cases_succ rel with h1 | ⟨k', hk', Pk, sub, hnRel, hP_eq⟩
  · have hsucc := succMk_injective_on_naturalNumbers (succMk_mem_naturalNumbers hk) emptyClass_mem_naturalNumbers h1
    exact False.elim (emptyClass_ne_succMk k (isElement_of_mem_naturalNumbers hk) hsucc)
  · have hsucc_eq := succMk_injective_on_naturalNumbers (succMk_mem_naturalNumbers hk) (succMk_mem_naturalNumbers hk') hnRel
    have hk_eq := succMk_injective_on_naturalNumbers hk hk' hsucc_eq
    have hPk_eq : Pk = cartesianPower X k' hk' :=
      cartPowerRel_unique (succMk_mem_naturalNumbers hk') sub (cartPowerRel_cartesianPower X k' hk')
    have hpow_eq : cartesianPower X k' hk' = cartesianPower X k hk := by subst hk_eq; rfl
    calc
      cartesianPower X (succMk k (isElement_of_mem_naturalNumbers hk)) (succMk_mem_naturalNumbers hk)
          = cartesianProduct Pk X := hP_eq
      _ = cartesianProduct (cartesianPower X k' hk') X := congrArg (fun P => cartesianProduct P X) hPk_eq
      _ = cartesianProduct (cartesianPower X k hk) X := congrArg (fun P => cartesianProduct P X) hpow_eq

end MkLib
