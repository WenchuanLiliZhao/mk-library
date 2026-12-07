/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/v6Hb9vlzONqWFP58JT25t

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Numbers.NaturalNumber
import MkLib.SetTheory.Definitions.Recursion.SuccessorFunction
import MkLib.SetTheory.Theorems.MathematicalInduction
import MkLib.SetTheory.Theorems.SuccessorInjectiveOnNaturalNumbers
import MkLib.SetTheory.Theorems.ZeroIsNotASuccessor

namespace MkLib

/--
  Inductive specification of addition: `AddRel m hm n y` means `y = m + n`.
-/
inductive AddRel (m : Class) (hm : m ∈ naturalNumbers) : Class → Class → Prop
  | zero : AddRel m hm emptyClass m
  | succ {k y} (hk : k ∈ naturalNumbers) (hy : y ∈ naturalNumbers) (h : AddRel m hm k y) :
      AddRel m hm (succMk k (isElement_of_mem_naturalNumbers hk))
        (succMk y (isElement_of_mem_naturalNumbers hy))

theorem addRel_result_empty {m y : Class} (hm : m ∈ naturalNumbers) (h : AddRel m hm emptyClass y) : y = m :=
  @AddRel.rec m hm (fun n y _ => n = emptyClass → y = m)
    (fun _ => rfl)
    (fun {k _} hk _ _ _ hn =>
      False.elim ((emptyClass_ne_succMk k (isElement_of_mem_naturalNumbers hk)) hn))
    emptyClass y h rfl

theorem addRel_y_mem {m n y : Class} (hm : m ∈ naturalNumbers) (h : AddRel m hm n y) :
    y ∈ naturalNumbers := by
  induction h with
  | zero => exact hm
  | succ _ hy_mem _ _ => exact succMk_mem_naturalNumbers hy_mem

theorem addRel_cases_succ {m n y : Class} (hm : m ∈ naturalNumbers) (h : AddRel m hm n y) :
    n = emptyClass ∨
      ∃ (k : Class) (hk : k ∈ naturalNumbers) (y' : Class) (hy' : y' ∈ naturalNumbers),
        AddRel m hm k y' ∧
          n = succMk k (isElement_of_mem_naturalNumbers hk) ∧
            y = succMk y' (isElement_of_mem_naturalNumbers hy') := by
  cases h with
  | zero => left; rfl
  | succ hk hy' h' =>
    right
    exact ⟨_, hk, _, hy', h', rfl, rfl⟩

theorem addRel_unique {m n y y' : Class} (hm : m ∈ naturalNumbers) (hn : n ∈ naturalNumbers)
    (hy : AddRel m hm n y) (hy' : AddRel m hm n y') : y = y' := by
  revert y' hy'
  induction hy with
  | zero =>
    intro y' hy'
    exact (addRel_result_empty (m := m) (y := y') hm hy').symm
  | succ hkMem hyMem sub ih =>
    intro y' hy'
    rcases addRel_cases_succ hm hy' with h0 | ⟨k', hk', _, _, sub', hn, heq⟩
    · exact False.elim ((emptyClass_ne_succMk _ (isElement_of_mem_naturalNumbers hkMem)) h0)
    · have hk_eq := succMk_injective_on_naturalNumbers hkMem hk' hn
      subst hk_eq
      rw [heq]
      congr 1
      exact ih hkMem sub'

theorem addRel_exists (m n : Class) (hm : m ∈ naturalNumbers) (hn : n ∈ naturalNumbers) :
    ∃ y, AddRel m hm n y := by
  refine mathematical_induction (P := fun k => ∃ y, AddRel m hm k y) ?_ ?_ n hn
  · exact ⟨m, AddRel.zero⟩
  · intro k hk ⟨y, rel⟩
    have hy : y ∈ naturalNumbers := addRel_y_mem hm rel
    exact ⟨succMk y (isElement_of_mem_naturalNumbers hy), AddRel.succ hk hy rel⟩

noncomputable def addNat (m n : Class) (hm : m ∈ naturalNumbers) (hn : n ∈ naturalNumbers) : Class :=
  Classical.choose (addRel_exists m n hm hn)

theorem addNat_mem (m n : Class) (hm : m ∈ naturalNumbers) (hn : n ∈ naturalNumbers) :
    addNat m n hm hn ∈ naturalNumbers :=
  addRel_y_mem hm (Classical.choose_spec (addRel_exists m n hm hn))

theorem addRel_addNat (m n : Class) (hm : m ∈ naturalNumbers) (hn : n ∈ naturalNumbers) :
    AddRel m hm n (addNat m n hm hn) :=
  Classical.choose_spec (addRel_exists m n hm hn)

theorem addNat_zero (m : Class) (hm : m ∈ naturalNumbers) :
    addNat m emptyClass hm emptyClass_mem_naturalNumbers = m :=
  addRel_unique hm emptyClass_mem_naturalNumbers
    (addRel_addNat m emptyClass hm emptyClass_mem_naturalNumbers) AddRel.zero

theorem addNat_succ (m k : Class) (hm : m ∈ naturalNumbers) (hk : k ∈ naturalNumbers) :
    addNat m (succMk k (isElement_of_mem_naturalNumbers hk)) hm (succMk_mem_naturalNumbers hk) =
      succMk (addNat m k hm hk) (isElement_of_mem_naturalNumbers (addNat_mem m k hm hk)) := by
  have rel := addRel_addNat m (succMk k (isElement_of_mem_naturalNumbers hk)) hm (succMk_mem_naturalNumbers hk)
  rcases addRel_cases_succ hm rel with h0 | ⟨k', hk', z, hz, sub, hnRel, hy_eq⟩
  · exact False.elim ((emptyClass_ne_succMk k (isElement_of_mem_naturalNumbers hk)) h0)
  · have hk_eq : k = k' := succMk_injective_on_naturalNumbers hk hk' hnRel
    subst hk_eq
    have hy' := addRel_unique hm hk sub (addRel_addNat m k hm hk)
    exact hy_eq.trans (by subst hy'; rfl)

end MkLib
