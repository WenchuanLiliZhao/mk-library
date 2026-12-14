/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/TJ77Y0TfOiQkZZhS8dVVI
  Ordinal exponentiation iterates multiplication on the right, from 1:
  * step sends an ordinal x to x · α, and a non-ordinal to ∅
  * `ordinalExp α β := transfiniteIterate (ordinalMulLeftStep α) oneNat β`
-/

import MkLib.SetTheory.Definitions.Classes.ClassUnion
import MkLib.SetTheory.Definitions.Classes.EmptyClass
import MkLib.SetTheory.Definitions.Classes.UniversalClass
import MkLib.SetTheory.Definitions.Functions.Function
import MkLib.SetTheory.Definitions.Functions.FunctionFrom
import MkLib.SetTheory.Definitions.Functions.FunctionFromInto
import MkLib.SetTheory.Definitions.Functions.FunctionValue
import MkLib.SetTheory.Definitions.Numbers.NaturalNumber
import MkLib.SetTheory.Definitions.Numbers.OneNat
import MkLib.SetTheory.Definitions.Orderings.InitialSegment
import MkLib.SetTheory.Definitions.Ordinals.OrdinalAddition
import MkLib.SetTheory.Definitions.Ordinals.OrdinalMultiplication
import MkLib.SetTheory.Definitions.Ordinals.OrdinalNumber
import MkLib.SetTheory.Definitions.Ordinals.SuccessorAndLimitOrdinal
import MkLib.SetTheory.Definitions.PairsAndProducts.CartesianProduct
import MkLib.SetTheory.Definitions.PairsAndProducts.MemRelPair
import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Definitions.Recursion.SuccessorFunction
import MkLib.SetTheory.Definitions.Recursion.TransfiniteIterationOfClassFunction
import MkLib.SetTheory.Definitions.Relations.MembershipRelationOn
import MkLib.SetTheory.Definitions.Relations.RelationDomain
import MkLib.SetTheory.Definitions.Relations.RelationRange
import MkLib.SetTheory.Definitions.Relations.RelationRestrictionToSubclass
import MkLib.MemImpliesIsElement
import MkLib.SetTheory.Axioms.Extensionality
import MkLib.SetTheory.Axioms.SchemaOfClassComprehension
import MkLib.SetTheory.Theorems.DedekindInfiniteIffCountableEmbedding
import MkLib.SetTheory.Theorems.EachNaturalNumberIsOrdinal
import MkLib.SetTheory.Theorems.OrderedPairCharacterization
import MkLib.SetTheory.Theorems.OrderedPairIsElement
import MkLib.SetTheory.Theorems.OrdinalMembershipHelpers
import MkLib.SetTheory.Theorems.TransfiniteInduction
import MkLib.SetTheory.Theorems.TransfiniteRecursion
import MkLib.SetTheory.Theorems.UnionFormTransfiniteRecursion
import MkLib.SetTheory.Theorems.WellOrderRecursion

namespace MkLib

open Classical

theorem isElement_oneNat : IsElement oneNat :=
  isElement_of_mem_naturalNumbers oneNat_mem_naturalNumbers

theorem oneNat_mem_ordinals : oneNat ∈ ordinals :=
  (mem_ordinals_iff' oneNat).mpr
    (each_naturalNumber_is_ordinal oneNat oneNat_mem_naturalNumbers)

/-- Value of \(x \mapsto x \cdot \alpha\) on ordinals, and \(\emptyset\) elsewhere. -/
noncomputable def ordinalMulLeftValue (α x : Class) (hα : α ∈ ordinals) (_hx : IsElement x) :
    Class :=
  if hxOrd : x ∈ ordinals then ordinalMul x α hxOrd hα else ∅

theorem isElement_ordinalMulLeftValue (α x : Class) (hα : α ∈ ordinals) (hx : IsElement x) :
    IsElement (ordinalMulLeftValue α x hα hx) := by
  unfold ordinalMulLeftValue
  split
  · exact isElement_ordinalMul x α _ hα
  · exact isElement_emptyClass

def ordinalMulLeftStepFormula (α : Class) (hα : α ∈ ordinals) (v : Fin 1 → Class) : Prop :=
  ∃ x, ∃ (hx : IsElement x),
    ∃ (hs : IsElement (ordinalMulLeftValue α x hα hx)),
      v 0 = orderedPair x (ordinalMulLeftValue α x hα hx) hx hs

theorem ordinalMulLeftStepFormula_iff (α : Class) (hα : α ∈ ordinals) (q : Class) :
    ordinalMulLeftStepFormula α hα (Fin.cases q Fin.elim0) ↔
      ∃ x, ∃ (hx : IsElement x),
        ∃ (hs : IsElement (ordinalMulLeftValue α x hα hx)),
          q = orderedPair x (ordinalMulLeftValue α x hα hx) hx hs := by
  simp [ordinalMulLeftStepFormula]

noncomputable def ordinalMulLeftStep (α : Class) (hα : α ∈ ordinals) : Class :=
  Classical.choose
    (schemaOfClassComprehension (n := 0) (ordinalMulLeftStepFormula α hα) Fin.elim0)

theorem mem_ordinalMulLeftStep_iff (α : Class) (hα : α ∈ ordinals) (q : Class) :
    q ∈ ordinalMulLeftStep α hα ↔
      ordinalMulLeftStepFormula α hα (Fin.cases q Fin.elim0) ∧ IsElement q :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0) (ordinalMulLeftStepFormula α hα) Fin.elim0) q

theorem mem_ordinalMulLeftStep_iff' (α : Class) (hα : α ∈ ordinals) (q : Class) :
    q ∈ ordinalMulLeftStep α hα ↔
      ∃ x, ∃ (hx : IsElement x),
        ∃ (hs : IsElement (ordinalMulLeftValue α x hα hx)),
          q = orderedPair x (ordinalMulLeftValue α x hα hx) hx hs ∧ IsElement q := by
  rw [mem_ordinalMulLeftStep_iff, ordinalMulLeftStepFormula_iff]
  constructor
  · rintro ⟨⟨x, hx, hs, heq⟩, hq⟩
    exact ⟨x, hx, hs, heq, hq⟩
  · rintro ⟨x, hx, hs, heq, hq⟩
    exact ⟨⟨x, hx, hs, heq⟩, hq⟩

theorem isFunctionFrom_ordinalMulLeftStep (α : Class) (hα : α ∈ ordinals) :
    IsFunctionFrom (ordinalMulLeftStep α hα) universeClass universeClass := by
  constructor
  · intro q hq
    rcases (mem_ordinalMulLeftStep_iff' α hα q).mp hq with ⟨x, hx, hs, heq, _⟩
    subst heq
    rw [mem_cartesianProduct_iff']
    refine ⟨x, ordinalMulLeftValue α x hα hx, hx, hs, rfl, ?_, ?_⟩
    · exact (mem_universeClass_iff_isElement x).2 hx
    · exact (mem_universeClass_iff_isElement _).2 hs
  · intro x y y' hx hy hy' hxy hxy'
    rcases (mem_ordinalMulLeftStep_iff' α hα (orderedPair x y hx hy)).mp hxy with
      ⟨x₁, hx₁, hs₁, heqy, _⟩
    rcases (mem_ordinalMulLeftStep_iff' α hα (orderedPair x y' hx hy')).mp hxy' with
      ⟨x₂, hx₂, hs₂, heqy', _⟩
    have ⟨hxeq₁, ey⟩ := orderedPair_eq_components hx hy hx₁ hs₁ heqy
    have ⟨hxeq₂, ey'⟩ := orderedPair_eq_components hx hy' hx₂ hs₂ heqy'
    rw [ey, ey']
    have hx₁₂ : x₁ = x₂ := hxeq₁.symm.trans hxeq₂
    subst hx₁₂
    rfl
  · apply extensionality
    intro x
    constructor
    · intro hxdom
      rcases (mem_relationDomain_iff' (ordinalMulLeftStep α hα) x).mp hxdom with
        ⟨y, hx, hy, hxy⟩
      rcases (mem_ordinalMulLeftStep_iff' α hα (orderedPair x y hx hy)).mp hxy with
        ⟨x', hx', hs, heq, _⟩
      have ⟨rfl, _⟩ := (orderedPair_eq_iff hx hy hx' hs).mp heq
      exact (mem_universeClass_iff_isElement x).2 hx'
    · intro hxU
      have hx : IsElement x := (mem_universeClass_iff_isElement x).1 hxU
      have hs := isElement_ordinalMulLeftValue α x hα hx
      have hmem :
          orderedPair x (ordinalMulLeftValue α x hα hx) hx hs ∈ ordinalMulLeftStep α hα := by
        refine (mem_ordinalMulLeftStep_iff' α hα _).mpr
          ⟨x, hx, hs, rfl, isElement_orderedPair _ _ hx hs⟩
      exact (mem_relationDomain_iff' (ordinalMulLeftStep α hα) x).mpr
        ⟨ordinalMulLeftValue α x hα hx, hx, hs, hmem⟩

theorem isFunctionFromInto_ordinalMulLeftStep (α : Class) (hα : α ∈ ordinals) :
    IsFunctionFromInto (ordinalMulLeftStep α hα) universeClass universeClass :=
  isFunctionFromInto_of_isFunctionFrom (isFunctionFrom_ordinalMulLeftStep α hα)

theorem applyUniverseFn_ordinalMulLeftStep (α : Class) (hα : α ∈ ordinals)
    (x : Class) (hx : x ∈ universeClass) :
    applyUniverseFn (ordinalMulLeftStep α hα) x
        (isFunctionFromInto_ordinalMulLeftStep α hα) hx =
      ordinalMulLeftValue α x hα ((mem_universeClass_iff_isElement x).1 hx) := by
  have hxEl : IsElement x := (mem_universeClass_iff_isElement x).1 hx
  have hs := isElement_ordinalMulLeftValue α x hα hxEl
  have hyU : ordinalMulLeftValue α x hα hxEl ∈ universeClass :=
    (mem_universeClass_iff_isElement _).2 hs
  have hmem :
      memRelPair (ordinalMulLeftStep α hα) x (ordinalMulLeftValue α x hα hxEl) hxEl hs := by
    refine (mem_ordinalMulLeftStep_iff' α hα _).mpr
      ⟨x, hxEl, hs, rfl, isElement_orderedPair _ _ hxEl hs⟩
  exact applyUniverseFn_eq_of_mem _ x _ (isFunctionFromInto_ordinalMulLeftStep α hα) hx hyU hmem

noncomputable def ordinalExpFn (α : Class) (hα : α ∈ ordinals) : Class :=
  transfiniteIterateFn (ordinalMulLeftStep α hα) oneNat
    (isFunctionFromInto_ordinalMulLeftStep α hα) isElement_oneNat

theorem isFunction_ordinalExpFn (α : Class) (hα : α ∈ ordinals) : IsFunction (ordinalExpFn α hα) :=
  (transfiniteIterateFn_spec (ordinalMulLeftStep α hα) oneNat
    (isFunctionFromInto_ordinalMulLeftStep α hα) isElement_oneNat).1.2

theorem mem_domain_ordinalExpFn (α : Class) (hα : α ∈ ordinals) {β : Class} (hβ : β ∈ ordinals) :
    β ∈ relationDomain (ordinalExpFn α hα) :=
  (transfiniteIterateFn_spec (ordinalMulLeftStep α hα) oneNat
    (isFunctionFromInto_ordinalMulLeftStep α hα) isElement_oneNat).2.symm ▸ hβ

/-- \(\alpha^\beta\), for ordinals \(\alpha\) and \(\beta\). -/
noncomputable def ordinalExp (α β : Class) (hα : α ∈ ordinals) (hβ : β ∈ ordinals) : Class :=
  transfiniteIterate (ordinalMulLeftStep α hα) oneNat
    (isFunctionFromInto_ordinalMulLeftStep α hα) isElement_oneNat β hβ

theorem isElement_ordinalExp (α β : Class) (hα : α ∈ ordinals) (hβ : β ∈ ordinals) :
    IsElement (ordinalExp α β hα hβ) :=
  isElement_transfiniteIterate (ordinalMulLeftStep α hα) oneNat
    (isFunctionFromInto_ordinalMulLeftStep α hα) isElement_oneNat β hβ

theorem ordinalExp_zero (α : Class) (hα : α ∈ ordinals) :
    ordinalExp α (∅ : Class) hα ((mem_ordinals_iff' ∅).mpr emptyClass_isOrdinal) = oneNat :=
  transfiniteIterate_zero (ordinalMulLeftStep α hα) oneNat
    (isFunctionFromInto_ordinalMulLeftStep α hα) isElement_oneNat

theorem ordinalExp_succ_value (α β : Class) (hα : α ∈ ordinals) (hβ : β ∈ ordinals) :
    ordinalExp α (succMk β (mem_implies_isElement β ordinals hβ)) hα
        ((mem_ordinals_iff' _).mpr
          (succMk_isOrdinal_of_isOrdinal ((mem_ordinals_iff' β).mp hβ))) =
      ordinalMulLeftValue α (ordinalExp α β hα hβ) hα (isElement_ordinalExp α β hα hβ) := by
  have h :=
    transfiniteIterate_succ (ordinalMulLeftStep α hα) oneNat
      (isFunctionFromInto_ordinalMulLeftStep α hα) isElement_oneNat β hβ
  have hyU : ordinalExp α β hα hβ ∈ universeClass :=
    (mem_universeClass_iff_isElement _).mpr (isElement_ordinalExp α β hα hβ)
  exact h.trans (applyUniverseFn_ordinalMulLeftStep α hα _ hyU)

theorem ordinalExp_limit (α : Class) (hα : α ∈ ordinals) (ell : Class) (hLim : IsLimitOrdinal ell) :
    ordinalExp α ell hα hLim.1 =
      classUnion
        (relationRange
          (relRestrict (ordinalExpFn α hα)
            (initialSegment (membershipRelationOn ordinals) ordinals ell))) := by
  simpa [ordinalExp, ordinalExpFn] using
    transfiniteIterate_limit (ordinalMulLeftStep α hα) oneNat
      (isFunctionFromInto_ordinalMulLeftStep α hα) isElement_oneNat ell hLim

theorem mem_ordinalExp_limit_iff' (α : Class) (hα : α ∈ ordinals) (ell : Class)
    (hLim : IsLimitOrdinal ell) (y : Class) :
    y ∈ ordinalExp α ell hα hLim.1 ↔
      ∃ β, ∃ (hβ : β ∈ ordinals), β ∈ ell ∧ y ∈ ordinalExp α β hα hβ := by
  rw [ordinalExp_limit α hα ell hLim]
  constructor
  · intro hy
    rcases (mem_classUnion_iff _ y).mp hy with ⟨V, hVRan, hyV⟩
    rcases (mem_relationRange_iff' _ V).mp hVRan with ⟨β, hβEl, hVEl, hpair⟩
    have hseg :
        β ∈ initialSegment (membershipRelationOn ordinals) ordinals ell :=
      (mem_relRestrict_iff' (ordinalExpFn α hα)
          (initialSegment (membershipRelationOn ordinals) ordinals ell) _ _).mp hpair |>.2
    have hβOrd : β ∈ ordinals :=
      initialSegment_subset (membershipRelationOn ordinals) ordinals ell β hseg
    have hβell : β ∈ ell := by
      have hmemSeg :=
        (mem_initialSegment_iff' (membershipRelationOn ordinals) ordinals ell
          (hxX := hβOrd)).mp hseg
      rcases hmemSeg with ⟨_, _, hmemRel⟩
      exact (mem_membershipRelationOn_iff' ordinals hβOrd hLim.1).mp hmemRel
    have hVeq : V = ordinalExp α β hα hβOrd := by
      have hpair' :=
        (mem_relRestrict_iff' (ordinalExpFn α hα)
            (initialSegment (membershipRelationOn ordinals) ordinals ell) _ _).mp hpair |>.1
      exact (functionValue_eq_of_mem (ordinalExpFn α hα) β V
        (mem_implies_isElement β ordinals hβOrd) hVEl
        (isFunction_ordinalExpFn α hα) (mem_domain_ordinalExpFn α hα hβOrd) hpair').symm
    refine ⟨β, hβOrd, hβell, ?_⟩
    rw [← hVeq]
    exact hyV
  · rintro ⟨β, hβ, hβell, hyβ⟩
    have hβEl := mem_implies_isElement β ordinals hβ
    have hseg :
        β ∈ initialSegment (membershipRelationOn ordinals) ordinals ell :=
      (mem_initialSegment_iff' (membershipRelationOn ordinals) ordinals ell
        (hxX := hβ)).mpr
        ⟨hβEl, (mem_ordinals_iff' ell).mp hLim.1 |>.1,
          (mem_membershipRelationOn_iff' ordinals hβ hLim.1).mpr hβell⟩
    have hFβ :
        orderedPair β (ordinalExp α β hα hβ) (mem_implies_isElement β ordinals hβ)
          (isElement_ordinalExp α β hα hβ) ∈ ordinalExpFn α hα :=
      (mem_functionValue_iff (ordinalExpFn α hα) β (mem_implies_isElement β ordinals hβ)
        (isFunction_ordinalExpFn α hα) (mem_domain_ordinalExpFn α hα hβ)).2
    have hVRan :
        ordinalExp α β hα hβ ∈
          relationRange
            (relRestrict (ordinalExpFn α hα)
              (initialSegment (membershipRelationOn ordinals) ordinals ell)) := by
      refine (mem_relationRange_iff' _ _).mpr
        ⟨β, hβEl, isElement_ordinalExp α β hα hβ, ?_⟩
      exact (mem_relRestrict_iff' (ordinalExpFn α hα)
          (initialSegment (membershipRelationOn ordinals) ordinals ell) _ _).mpr
        ⟨hFβ, hseg⟩
    exact (mem_classUnion_iff _ _).mpr ⟨ordinalExp α β hα hβ, hVRan, hyβ⟩

theorem ordinalExp_isOrdinal {α β : Class} (hα : α ∈ ordinals) (hβ : β ∈ ordinals) :
    IsOrdinal (ordinalExp α β hα hβ) := by
  have hP :=
    transfinite_induction
      (P := fun γ => ∀ (hγ : γ ∈ ordinals), IsOrdinal (ordinalExp α γ hα hγ))
      (by
        intro h0
        have hirr := Subsingleton.elim h0 ((mem_ordinals_iff' ∅).mpr emptyClass_isOrdinal)
        rw [hirr, ordinalExp_zero]
        exact (mem_ordinals_iff' oneNat).mp oneNat_mem_ordinals)
      (by
        intro γ hγ ih hsucc
        have hcanon : succMk γ (mem_implies_isElement γ ordinals hγ) ∈ ordinals :=
          (mem_ordinals_iff' _).mpr
            (succMk_isOrdinal_of_isOrdinal ((mem_ordinals_iff' γ).mp hγ))
        have hirr := Subsingleton.elim hsucc hcanon
        rw [hirr, ordinalExp_succ_value]
        have hPrev : IsOrdinal (ordinalExp α γ hα hγ) := ih hγ
        have hPrevMem : ordinalExp α γ hα hγ ∈ ordinals := (mem_ordinals_iff' _).mpr hPrev
        have hEl : IsElement (ordinalExp α γ hα hγ) := isElement_ordinalExp α γ hα hγ
        have hVal :
            ordinalMulLeftValue α (ordinalExp α γ hα hγ) hα hEl =
              ordinalMul (ordinalExp α γ hα hγ) α hPrevMem hα := by
          by_cases hmem : ordinalExp α γ hα hγ ∈ ordinals
          · simp [ordinalMulLeftValue, hmem, Subsingleton.elim hmem hPrevMem]
          · exact absurd hPrevMem hmem
        rw [hVal]
        exact ordinalMul_isOrdinal hPrevMem hα)
      (by
        intro ell hLim ih hell
        have hsegEq := initialSegment_membershipOn_ordinals_eq hLim.1
        have hEllSub : ell ⊆ ordinals := ordinal_subset_ordinals hLim.1
        have hEllEl : IsElement ell := (mem_ordinals_iff' ell).mp hLim.1 |>.1
        have hFn :=
          transfiniteIterateFn_spec (ordinalMulLeftStep α hα) oneNat
            (isFunctionFromInto_ordinalMulLeftStep α hα) isElement_oneNat
        have hRestr : IsElement (relRestrict (ordinalExpFn α hα) ell) :=
          isElement_relRestrict_of_functionFrom hFn.1 hFn.2 hEllSub hEllEl
        have hRanEl := isElement_relationRange_of_isElement hRestr
        have hRanSub : relationRange (relRestrict (ordinalExpFn α hα) ell) ⊆ ordinals := by
          intro V hV
          rcases (mem_relationRange_iff' _ V).mp hV with ⟨β, hβEl, hVEl, hpair⟩
          rcases (mem_relRestrict_iff' (ordinalExpFn α hα) ell hβEl hVEl).mp hpair with ⟨hF, hβell⟩
          have hβOrd : β ∈ ordinals := hEllSub β hβell
          have hVeq : V = ordinalExp α β hα hβOrd :=
            (functionValue_eq_of_mem (ordinalExpFn α hα) β V hβEl hVEl
              (isFunction_ordinalExpFn α hα) (mem_domain_ordinalExpFn α hα hβOrd) hF).symm
          rw [hVeq]
          exact (mem_ordinals_iff' _).mpr (ih β hβell hβOrd)
        have hUnion := isOrdinal_classUnion_of_subset_ordinals hRanEl hRanSub
        have hirr := Subsingleton.elim hell hLim.1
        have hEq :
            ordinalExp α ell hα hell =
              classUnion (relationRange (relRestrict (ordinalExpFn α hα) ell)) := by
          rw [hirr]
          simpa [hsegEq] using ordinalExp_limit α hα ell hLim
        rw [hEq]
        exact hUnion)
  exact hP β hβ hβ

theorem ordinalExp_succ (α β : Class) (hα : α ∈ ordinals) (hβ : β ∈ ordinals) :
    ordinalExp α (succMk β (mem_implies_isElement β ordinals hβ)) hα
        ((mem_ordinals_iff' _).mpr
          (succMk_isOrdinal_of_isOrdinal ((mem_ordinals_iff' β).mp hβ))) =
      ordinalMul (ordinalExp α β hα hβ) α
        ((mem_ordinals_iff' _).mpr (ordinalExp_isOrdinal hα hβ)) hα := by
  rw [ordinalExp_succ_value]
  have hPrev : IsOrdinal (ordinalExp α β hα hβ) := ordinalExp_isOrdinal hα hβ
  have hPrevMem : ordinalExp α β hα hβ ∈ ordinals := (mem_ordinals_iff' _).mpr hPrev
  have hEl : IsElement (ordinalExp α β hα hβ) := isElement_ordinalExp α β hα hβ
  have hVal :
      ordinalMulLeftValue α (ordinalExp α β hα hβ) hα hEl =
        ordinalMul (ordinalExp α β hα hβ) α hPrevMem hα := by
    by_cases hmem : ordinalExp α β hα hβ ∈ ordinals
    · simp [ordinalMulLeftValue, hmem, Subsingleton.elim hmem hPrevMem]
    · exact absurd hPrevMem hmem
  exact hVal

end MkLib
