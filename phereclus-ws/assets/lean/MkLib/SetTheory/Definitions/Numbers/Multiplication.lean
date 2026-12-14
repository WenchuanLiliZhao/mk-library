/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/wu3Ioei6CW7gjvf3uUNHp

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Numbers.Addition
import MkLib.SetTheory.Definitions.Numbers.NaturalNumber
import MkLib.SetTheory.Definitions.Recursion.SuccessorFunction
import MkLib.SetTheory.Theorems.MathematicalInduction
import MkLib.SetTheory.Theorems.SuccessorInjectiveOnNaturalNumbers
import MkLib.SetTheory.Theorems.ZeroIsNotASuccessor

namespace MkLib

inductive MulRel (m : Class) (hm : m ∈ naturalNumbers) : Class → Class → Prop
  | zero : MulRel m hm emptyClass emptyClass
  | succ {k y} (hk : k ∈ naturalNumbers) (hy : y ∈ naturalNumbers) (h : MulRel m hm k y) :
      MulRel m hm (succMk k (isElement_of_mem_naturalNumbers hk))
        (addNat y m hy hm)

theorem mulRel_result_empty {m y : Class} (hm : m ∈ naturalNumbers) (h : MulRel m hm emptyClass y) :
    y = emptyClass :=
  @MulRel.rec m hm (fun n y _ => n = emptyClass → y = emptyClass)
    (fun _ => rfl)
    (fun {k _} hk _ _ _ hn =>
      False.elim ((emptyClass_ne_succMk k (isElement_of_mem_naturalNumbers hk)) hn))
    emptyClass y h rfl

theorem mulRel_y_mem {m n y : Class} (hm : m ∈ naturalNumbers) (h : MulRel m hm n y) :
    y ∈ naturalNumbers := by
  induction h with
  | zero => exact emptyClass_mem_naturalNumbers
  | succ _ hy_mem _ _ => exact addNat_mem _ m hy_mem hm

theorem mulRel_cases_succ {m n y : Class} (hm : m ∈ naturalNumbers) (h : MulRel m hm n y) :
    n = emptyClass ∨
      ∃ (k : Class) (hk : k ∈ naturalNumbers) (y' : Class) (hy' : y' ∈ naturalNumbers),
        MulRel m hm k y' ∧
          n = succMk k (isElement_of_mem_naturalNumbers hk) ∧
            y = addNat y' m hy' hm := by
  cases h with
  | zero => left; rfl
  | succ hk hy' h' =>
    right
    exact ⟨_, hk, _, hy', h', rfl, rfl⟩

theorem mulRel_unique {m n y y' : Class} (hm : m ∈ naturalNumbers) (hn : n ∈ naturalNumbers)
    (hy : MulRel m hm n y) (hy' : MulRel m hm n y') : y = y' := by
  revert y' hy'
  induction hy with
  | zero =>
    intro y' hy'
    exact (mulRel_result_empty (m := m) (y := y') hm hy').symm
  | succ hkMem hyMem sub ih =>
    intro y' hy'
    rcases mulRel_cases_succ hm hy' with h0 | ⟨k', hk', _, _, sub', hn, heq⟩
    · exact False.elim ((emptyClass_ne_succMk _ (isElement_of_mem_naturalNumbers hkMem)) h0)
    · have hk_eq := succMk_injective_on_naturalNumbers hkMem hk' hn
      subst hk_eq
      rw [heq]
      congr 1
      exact ih hkMem sub'

theorem mulRel_exists (m n : Class) (hm : m ∈ naturalNumbers) (hn : n ∈ naturalNumbers) :
    ∃ y, MulRel m hm n y := by
  refine mathematical_induction (P := fun k => ∃ y, MulRel m hm k y) ?_ ?_ n hn
  · exact ⟨emptyClass, MulRel.zero⟩
  · intro k hk ⟨y, rel⟩
    have hy : y ∈ naturalNumbers := mulRel_y_mem hm rel
    exact ⟨addNat y m hy hm, MulRel.succ hk hy rel⟩

noncomputable def mulNat (m n : Class) (hm : m ∈ naturalNumbers) (hn : n ∈ naturalNumbers) : Class :=
  Classical.choose (mulRel_exists m n hm hn)

theorem mulNat_mem (m n : Class) (hm : m ∈ naturalNumbers) (hn : n ∈ naturalNumbers) :
    mulNat m n hm hn ∈ naturalNumbers :=
  mulRel_y_mem hm (Classical.choose_spec (mulRel_exists m n hm hn))

theorem mulRel_mulNat (m n : Class) (hm : m ∈ naturalNumbers) (hn : n ∈ naturalNumbers) :
    MulRel m hm n (mulNat m n hm hn) :=
  Classical.choose_spec (mulRel_exists m n hm hn)

theorem mulNat_zero (m : Class) (hm : m ∈ naturalNumbers) :
    mulNat m emptyClass hm emptyClass_mem_naturalNumbers = emptyClass :=
  mulRel_unique hm emptyClass_mem_naturalNumbers
    (mulRel_mulNat m emptyClass hm emptyClass_mem_naturalNumbers) MulRel.zero

theorem mulNat_succ (m k : Class) (hm : m ∈ naturalNumbers) (hk : k ∈ naturalNumbers) :
    mulNat m (succMk k (isElement_of_mem_naturalNumbers hk)) hm (succMk_mem_naturalNumbers hk) =
      addNat (mulNat m k hm hk) m (mulNat_mem m k hm hk) hm := by
  have rel := mulRel_mulNat m (succMk k (isElement_of_mem_naturalNumbers hk)) hm (succMk_mem_naturalNumbers hk)
  rcases mulRel_cases_succ hm rel with h0 | ⟨k', hk', z, hz, sub, hnRel, hy_eq⟩
  · exact False.elim ((emptyClass_ne_succMk k (isElement_of_mem_naturalNumbers hk)) h0)
  · have hk_eq : k = k' := succMk_injective_on_naturalNumbers hk hk' hnRel
    subst hk_eq
    have hy' := mulRel_unique hm hk sub (mulRel_mulNat m k hm hk)
    exact hy_eq.trans (by subst hy'; rfl)

end MkLib
