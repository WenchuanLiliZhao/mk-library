/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/Vd91oBBe5nAmef8wuHdr4

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Relations.RelationCompose
import MkLib.SetTheory.Definitions.Relations.RelationFrom
import MkLib.SetTheory.Axioms.Extensionality
import MkLib.SetTheory.Definitions.Numbers.NaturalNumber
import MkLib.SetTheory.Theorems.MathematicalInduction
import MkLib.SetTheory.Theorems.OrderIsomorphismProperties
import MkLib.SetTheory.Theorems.RelationComposeIsFunction
import MkLib.SetTheory.Theorems.SuccessorInjectiveOnNaturalNumbers
import MkLib.SetTheory.Theorems.ZeroIsNotASuccessor

namespace MkLib

theorem isRelationFrom_identityRelation (X : Class) : IsRelationFrom (identityRelation X) X X := by
  intro p hp
  rcases (mem_identityRelation_iff' X p).mp hp with ⟨x, hxX, rfl⟩
  rw [mem_cartesianProduct_iff']
  refine ⟨x, x, mem_implies_isElement x X hxX, mem_implies_isElement x X hxX, rfl, hxX, hxX⟩

/-! ### Relation powers `R^n` -/

/--
  Inductive specification of relation iteration: `RelationPowerRel X R hR n P` means `P = R^n`.
-/
inductive RelationPowerRel (X R : Class) (hR : IsRelationFrom R X X) : Class → Class → Prop
| zero : RelationPowerRel X R hR emptyClass (identityRelation X)
| succ {k Pk} (hk : k ∈ naturalNumbers) (hPkRel : IsRelationFrom Pk X X)
    (h : RelationPowerRel X R hR k Pk) :
    RelationPowerRel X R hR (succMk k (isElement_of_mem_naturalNumbers hk)) (relationCompose Pk R)

theorem relationPowerRel_isRelationFrom {X R : Class} (hR : IsRelationFrom R X X) {n P : Class}
    (h : RelationPowerRel X R hR n P) : IsRelationFrom P X X := by
  induction h with
  | zero => exact isRelationFrom_identityRelation X
  | succ _ hPkRel _ _ => exact isRelationFrom_relationCompose hPkRel hR

theorem relationPowerRel_cases_succ {X R : Class} (hR : IsRelationFrom R X X) {n P : Class}
    (h : RelationPowerRel X R hR n P) :
    n = emptyClass ∨
      ∃ (k : Class) (hk : k ∈ naturalNumbers) (Pk : Class),
        RelationPowerRel X R hR k Pk ∧
          n = succMk k (isElement_of_mem_naturalNumbers hk) ∧
            P = relationCompose Pk R := by
  cases h with
  | zero => left; rfl
  | succ hk hPkRel sub =>
    right
    exact ⟨_, hk, _, sub, rfl, rfl⟩

theorem relationPowerRel_result_empty {X P : Class} (R : Class) (hR : IsRelationFrom R X X)
    (h : RelationPowerRel X R hR emptyClass P) : P = identityRelation X :=
  RelationPowerRel.rec (motive := fun n P _ => n = emptyClass → P = identityRelation X)
    (fun _ => rfl)
    (fun {k _} hk _ _ _ hn => False.elim ((emptyClass_ne_succMk k (isElement_of_mem_naturalNumbers hk)) hn))
    h rfl

theorem relationPowerRel_unique {X R : Class} (hR : IsRelationFrom R X X) {n P Q : Class}
    (hn : n ∈ naturalNumbers) (hP : RelationPowerRel X R hR n P) (hQ : RelationPowerRel X R hR n Q) : P = Q := by
  revert Q hQ
  induction hP with
  | zero =>
    intro Q hQ
    exact (relationPowerRel_result_empty (X := X) (R := R) hR hQ).symm
  | succ hkMem hPkRel sub ih =>
    intro Q hQ
    rcases relationPowerRel_cases_succ hR hQ with h0 | ⟨k', hk', Qk, sub', hnRel, hQ_eq⟩
    · exact False.elim ((emptyClass_ne_succMk _ (isElement_of_mem_naturalNumbers hkMem)) h0)
    · have hk_eq := succMk_injective_on_naturalNumbers hkMem hk' hnRel
      subst hk_eq
      have hPk_eq := ih hkMem sub'
      rw [hQ_eq, hPk_eq]

theorem relationPowerRel_exists (X R : Class) (hR : IsRelationFrom R X X) (n : Class) (hn : n ∈ naturalNumbers) :
    ∃ P, RelationPowerRel X R hR n P := by
  refine mathematical_induction (P := fun k => ∃ P, RelationPowerRel X R hR k P) ?_ ?_ n hn
  · exact ⟨identityRelation X, RelationPowerRel.zero⟩
  · intro k hk ⟨Pk, hPk⟩
    have hPkRel := relationPowerRel_isRelationFrom hR hPk
    exact ⟨relationCompose Pk R, RelationPowerRel.succ hk hPkRel hPk⟩

/--
  The `n`-th iterate `R^n` of a relation `R` on `X`: `R^0 = \mathrm{id}_X`, `R^{n^+} = R \circ R^n`.
-/
noncomputable def relationPower (X R : Class) (hR : IsRelationFrom R X X) (n : Class) (hn : n ∈ naturalNumbers) : Class :=
  Classical.choose (relationPowerRel_exists X R hR n hn)

theorem relationPowerRel_relationPower (X R : Class) (hR : IsRelationFrom R X X) (n : Class) (hn : n ∈ naturalNumbers) :
    RelationPowerRel X R hR n (relationPower X R hR n hn) :=
  Classical.choose_spec (relationPowerRel_exists X R hR n hn)

theorem isRelationFrom_relationPower (X R : Class) (hR : IsRelationFrom R X X) (n : Class) (hn : n ∈ naturalNumbers) :
    IsRelationFrom (relationPower X R hR n hn) X X :=
  relationPowerRel_isRelationFrom hR (relationPowerRel_relationPower X R hR n hn)

theorem relationPower_zero_eq_identity (X R : Class) (hR : IsRelationFrom R X X) :
    relationPower X R hR emptyClass emptyClass_mem_naturalNumbers = identityRelation X :=
  relationPowerRel_unique hR emptyClass_mem_naturalNumbers
    (relationPowerRel_relationPower X R hR emptyClass emptyClass_mem_naturalNumbers)
    RelationPowerRel.zero

theorem relationPower_succ_eq_compose (X R : Class) (hR : IsRelationFrom R X X) (k : Class) (hk : k ∈ naturalNumbers) :
    relationPower X R hR (succMk k (isElement_of_mem_naturalNumbers hk)) (succMk_mem_naturalNumbers hk) =
      relationCompose (relationPower X R hR k hk) R := by
  have rel := relationPowerRel_relationPower X R hR (succMk k (isElement_of_mem_naturalNumbers hk)) (succMk_mem_naturalNumbers hk)
  rcases relationPowerRel_cases_succ hR rel with h0 | ⟨k', hk', Pk, sub, hnRel, hP_eq⟩
  · exact False.elim ((emptyClass_ne_succMk k (isElement_of_mem_naturalNumbers hk)) h0)
  · have hk_eq : k' = k := succMk_injective_on_naturalNumbers hk' hk hnRel.symm
    have hPk_eq : Pk = relationPower X R hR k' hk' :=
      relationPowerRel_unique (X := X) (R := R) (hR := hR) (n := k') (P := Pk)
        hk' sub (relationPowerRel_relationPower X R hR k' hk')
    have hpow_eq : relationPower X R hR k' hk' = relationPower X R hR k hk := by subst hk_eq; rfl
    calc
      relationPower X R hR (succMk k (isElement_of_mem_naturalNumbers hk)) (succMk_mem_naturalNumbers hk)
          = relationCompose Pk R := hP_eq
      _ = relationCompose (relationPower X R hR k' hk') R := congrArg (fun Z => relationCompose Z R) hPk_eq
      _ = relationCompose (relationPower X R hR k hk) R := congrArg (fun Z => relationCompose Z R) hpow_eq

end MkLib
