/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/twId2W8Ge9zfJifgkNiat
  Ordinal multiplication iterates addition on the right:
  * step `x ↦ x + α` as `ordinalAddRightStep α`
  * `ordinalMul α β := transfiniteIterate (ordinalAddRightStep α) ∅ β`
-/

import MkLib.SetTheory.Definitions.Classes.ClassUnion
import MkLib.SetTheory.Definitions.Classes.EmptyClass
import MkLib.SetTheory.Definitions.Classes.UniversalClass
import MkLib.SetTheory.Definitions.Numbers.NaturalNumber
import MkLib.SetTheory.Definitions.Functions.Function
import MkLib.SetTheory.Definitions.Functions.FunctionFrom
import MkLib.SetTheory.Definitions.Functions.FunctionFromInto
import MkLib.SetTheory.Definitions.Functions.FunctionValue
import MkLib.SetTheory.Definitions.Orderings.InitialSegment
import MkLib.SetTheory.Definitions.Ordinals.OrdinalAddition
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
import MkLib.SetTheory.Theorems.OrderedPairCharacterization
import MkLib.SetTheory.Theorems.OrderedPairIsElement
import MkLib.SetTheory.Theorems.OrdinalMembershipHelpers
import MkLib.SetTheory.Theorems.TransfiniteInduction
import MkLib.SetTheory.Theorems.TransfiniteRecursion
import MkLib.SetTheory.Theorems.UnionFormTransfiniteRecursion
import MkLib.SetTheory.Theorems.WellOrderRecursion

namespace MkLib

open Classical

/-! ### Right-addition step \(x \mapsto x + \alpha\) -/

def ordinalAddRightStepFormula (α : Class) (hα : α ∈ ordinals) (v : Fin 1 → Class) : Prop :=
  ∃ x, ∃ (hx : IsElement x),
    ∃ (hs : IsElement (ordinalAdd x α hx hα)),
      v 0 = orderedPair x (ordinalAdd x α hx hα) hx hs

theorem ordinalAddRightStepFormula_iff (α : Class) (hα : α ∈ ordinals) (q : Class) :
    ordinalAddRightStepFormula α hα (Fin.cases q Fin.elim0) ↔
      ∃ x, ∃ (hx : IsElement x),
        ∃ (hs : IsElement (ordinalAdd x α hx hα)),
          q = orderedPair x (ordinalAdd x α hx hα) hx hs := by
  simp [ordinalAddRightStepFormula]

noncomputable def ordinalAddRightStep (α : Class) (hα : α ∈ ordinals) : Class :=
  Classical.choose
    (schemaOfClassComprehension (n := 0) (ordinalAddRightStepFormula α hα) Fin.elim0)

theorem mem_ordinalAddRightStep_iff (α : Class) (hα : α ∈ ordinals) (q : Class) :
    q ∈ ordinalAddRightStep α hα ↔
      ordinalAddRightStepFormula α hα (Fin.cases q Fin.elim0) ∧ IsElement q :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0) (ordinalAddRightStepFormula α hα) Fin.elim0) q

theorem mem_ordinalAddRightStep_iff' (α : Class) (hα : α ∈ ordinals) (q : Class) :
    q ∈ ordinalAddRightStep α hα ↔
      ∃ x, ∃ (hx : IsElement x),
        ∃ (hs : IsElement (ordinalAdd x α hx hα)),
          q = orderedPair x (ordinalAdd x α hx hα) hx hs ∧ IsElement q := by
  rw [mem_ordinalAddRightStep_iff, ordinalAddRightStepFormula_iff]
  constructor
  · rintro ⟨⟨x, hx, hs, heq⟩, hq⟩
    exact ⟨x, hx, hs, heq, hq⟩
  · rintro ⟨x, hx, hs, heq, hq⟩
    exact ⟨⟨x, hx, hs, heq⟩, hq⟩

theorem isFunctionFrom_ordinalAddRightStep (α : Class) (hα : α ∈ ordinals) :
    IsFunctionFrom (ordinalAddRightStep α hα) universeClass universeClass := by
  constructor
  · intro q hq
    rcases (mem_ordinalAddRightStep_iff' α hα q).mp hq with ⟨x, hx, hs, heq, _⟩
    subst heq
    rw [mem_cartesianProduct_iff']
    refine ⟨x, ordinalAdd x α hx hα, hx, hs, rfl, ?_, ?_⟩
    · exact (mem_universeClass_iff_isElement x).2 hx
    · exact (mem_universeClass_iff_isElement (ordinalAdd x α hx hα)).2 hs
  · intro x y y' hx hy hy' hxy hxy'
    rcases (mem_ordinalAddRightStep_iff' α hα (orderedPair x y hx hy)).mp hxy with
      ⟨x₁, hx₁, hs₁, heqy, _⟩
    rcases (mem_ordinalAddRightStep_iff' α hα (orderedPair x y' hx hy')).mp hxy' with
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
      rcases (mem_relationDomain_iff' (ordinalAddRightStep α hα) x).mp hxdom with
        ⟨y, hx, hy, hxy⟩
      rcases (mem_ordinalAddRightStep_iff' α hα (orderedPair x y hx hy)).mp hxy with
        ⟨x', hx', hs, heq, _⟩
      have ⟨rfl, _⟩ := (orderedPair_eq_iff hx hy hx' hs).mp heq
      exact (mem_universeClass_iff_isElement x).2 hx'
    · intro hxU
      have hx : IsElement x := (mem_universeClass_iff_isElement x).1 hxU
      have hs := isElement_ordinalAdd x α hx hα
      have hmem :
          orderedPair x (ordinalAdd x α hx hα) hx hs ∈ ordinalAddRightStep α hα := by
        refine (mem_ordinalAddRightStep_iff' α hα _).mpr
          ⟨x, hx, hs, rfl, isElement_orderedPair x (ordinalAdd x α hx hα) hx hs⟩
      exact (mem_relationDomain_iff' (ordinalAddRightStep α hα) x).mpr
        ⟨ordinalAdd x α hx hα, hx, hs, hmem⟩

theorem isFunctionFromInto_ordinalAddRightStep (α : Class) (hα : α ∈ ordinals) :
    IsFunctionFromInto (ordinalAddRightStep α hα) universeClass universeClass :=
  isFunctionFromInto_of_isFunctionFrom (isFunctionFrom_ordinalAddRightStep α hα)

theorem applyUniverseFn_ordinalAddRightStep (α : Class) (hα : α ∈ ordinals)
    (x : Class) (hx : x ∈ universeClass) :
    applyUniverseFn (ordinalAddRightStep α hα) x
        (isFunctionFromInto_ordinalAddRightStep α hα) hx =
      ordinalAdd x α ((mem_universeClass_iff_isElement x).1 hx) hα := by
  have hxEl : IsElement x := (mem_universeClass_iff_isElement x).1 hx
  have hs := isElement_ordinalAdd x α hxEl hα
  have hyU : ordinalAdd x α hxEl hα ∈ universeClass :=
    (mem_universeClass_iff_isElement _).2 hs
  have hmem :
      memRelPair (ordinalAddRightStep α hα) x (ordinalAdd x α hxEl hα) hxEl hs := by
    refine (mem_ordinalAddRightStep_iff' α hα _).mpr
      ⟨x, hxEl, hs, rfl, isElement_orderedPair x (ordinalAdd x α hxEl hα) hxEl hs⟩
  exact applyUniverseFn_eq_of_mem (ordinalAddRightStep α hα) x (ordinalAdd x α hxEl hα)
    (isFunctionFromInto_ordinalAddRightStep α hα) hx hyU hmem

/-! ### The product -/

noncomputable def ordinalMulFn (α : Class) (hα : α ∈ ordinals) : Class :=
  transfiniteIterateFn (ordinalAddRightStep α hα) (∅ : Class)
    (isFunctionFromInto_ordinalAddRightStep α hα) isElement_emptyClass

theorem isFunction_ordinalMulFn (α : Class) (hα : α ∈ ordinals) :
    IsFunction (ordinalMulFn α hα) :=
  (transfiniteIterateFn_spec (ordinalAddRightStep α hα) (∅ : Class)
    (isFunctionFromInto_ordinalAddRightStep α hα) isElement_emptyClass).1.2

theorem mem_domain_ordinalMulFn (α : Class) (hα : α ∈ ordinals) {β : Class}
    (hβ : β ∈ ordinals) : β ∈ relationDomain (ordinalMulFn α hα) :=
  (transfiniteIterateFn_spec (ordinalAddRightStep α hα) (∅ : Class)
    (isFunctionFromInto_ordinalAddRightStep α hα) isElement_emptyClass).2.symm ▸ hβ

/-- \(\alpha \cdot \beta\), for ordinals \(\alpha\) and \(\beta\). -/
noncomputable def ordinalMul (α β : Class) (hα : α ∈ ordinals) (hβ : β ∈ ordinals) : Class :=
  transfiniteIterate (ordinalAddRightStep α hα) (∅ : Class)
    (isFunctionFromInto_ordinalAddRightStep α hα) isElement_emptyClass β hβ

theorem isElement_ordinalMul (α β : Class) (hα : α ∈ ordinals) (hβ : β ∈ ordinals) :
    IsElement (ordinalMul α β hα hβ) :=
  isElement_transfiniteIterate (ordinalAddRightStep α hα) (∅ : Class)
    (isFunctionFromInto_ordinalAddRightStep α hα) isElement_emptyClass β hβ

theorem mem_ordinalMulFn (α β : Class) (hα : α ∈ ordinals) (hβ : β ∈ ordinals) :
    orderedPair β (ordinalMul α β hα hβ) (mem_implies_isElement β ordinals hβ)
      (isElement_ordinalMul α β hα hβ) ∈ ordinalMulFn α hα :=
  (mem_functionValue_iff (ordinalMulFn α hα) β (mem_implies_isElement β ordinals hβ)
    (isFunction_ordinalMulFn α hα) (mem_domain_ordinalMulFn α hα hβ)).2

theorem ordinalMul_zero (α : Class) (hα : α ∈ ordinals) :
    ordinalMul α (∅ : Class) hα ((mem_ordinals_iff' ∅).mpr emptyClass_isOrdinal) =
      (∅ : Class) :=
  transfiniteIterate_zero (ordinalAddRightStep α hα) (∅ : Class)
    (isFunctionFromInto_ordinalAddRightStep α hα) isElement_emptyClass

theorem ordinalMul_succ (α β : Class) (hα : α ∈ ordinals) (hβ : β ∈ ordinals) :
    ordinalMul α (succMk β (mem_implies_isElement β ordinals hβ)) hα
        ((mem_ordinals_iff' _).mpr
          (succMk_isOrdinal_of_isOrdinal ((mem_ordinals_iff' β).mp hβ))) =
      ordinalAdd (ordinalMul α β hα hβ) α (isElement_ordinalMul α β hα hβ) hα := by
  have h :=
    transfiniteIterate_succ (ordinalAddRightStep α hα) (∅ : Class)
      (isFunctionFromInto_ordinalAddRightStep α hα) isElement_emptyClass β hβ
  have hyU : ordinalMul α β hα hβ ∈ universeClass :=
    (mem_universeClass_iff_isElement _).mpr (isElement_ordinalMul α β hα hβ)
  exact h.trans (applyUniverseFn_ordinalAddRightStep α hα _ hyU)

theorem ordinalMul_limit (α : Class) (hα : α ∈ ordinals) (ell : Class)
    (hLim : IsLimitOrdinal ell) :
    ordinalMul α ell hα hLim.1 =
      classUnion
        (relationRange
          (relRestrict (ordinalMulFn α hα)
            (initialSegment (membershipRelationOn ordinals) ordinals ell))) := by
  simpa [ordinalMul, ordinalMulFn] using
    transfiniteIterate_limit (ordinalAddRightStep α hα) (∅ : Class)
      (isFunctionFromInto_ordinalAddRightStep α hα) isElement_emptyClass ell hLim

theorem mem_ordinalMul_limit_iff' (α : Class) (hα : α ∈ ordinals) (ell : Class)
    (hLim : IsLimitOrdinal ell) (y : Class) :
    y ∈ ordinalMul α ell hα hLim.1 ↔
      ∃ β, ∃ (hβ : β ∈ ordinals), β ∈ ell ∧ y ∈ ordinalMul α β hα hβ := by
  rw [ordinalMul_limit α hα ell hLim]
  constructor
  · intro hy
    rcases (mem_classUnion_iff _ y).mp hy with ⟨V, hVRan, hyV⟩
    rcases (mem_relationRange_iff' _ V).mp hVRan with ⟨β, hβEl, hVEl, hpair⟩
    have hseg :
        β ∈ initialSegment (membershipRelationOn ordinals) ordinals ell :=
      (mem_relRestrict_iff' (ordinalMulFn α hα)
          (initialSegment (membershipRelationOn ordinals) ordinals ell) _ _).mp hpair |>.2
    have hβOrd : β ∈ ordinals :=
      initialSegment_subset (membershipRelationOn ordinals) ordinals ell β hseg
    have hβell : β ∈ ell := by
      have hmemSeg :=
        (mem_initialSegment_iff' (membershipRelationOn ordinals) ordinals ell
          (hxX := hβOrd)).mp hseg
      rcases hmemSeg with ⟨_, _, hmemRel⟩
      exact (mem_membershipRelationOn_iff' ordinals hβOrd hLim.1).mp hmemRel
    have hVeq : V = ordinalMul α β hα hβOrd := by
      have hpair' :=
        (mem_relRestrict_iff' (ordinalMulFn α hα)
            (initialSegment (membershipRelationOn ordinals) ordinals ell) _ _).mp hpair |>.1
      exact (functionValue_eq_of_mem (ordinalMulFn α hα) β V
        (mem_implies_isElement β ordinals hβOrd) hVEl
        (isFunction_ordinalMulFn α hα) (mem_domain_ordinalMulFn α hα hβOrd) hpair').symm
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
    have hFβ := mem_ordinalMulFn α β hα hβ
    have hVRan :
        ordinalMul α β hα hβ ∈
          relationRange
            (relRestrict (ordinalMulFn α hα)
              (initialSegment (membershipRelationOn ordinals) ordinals ell)) := by
      refine (mem_relationRange_iff' _ _).mpr
        ⟨β, hβEl, isElement_ordinalMul α β hα hβ, ?_⟩
      exact (mem_relRestrict_iff' (ordinalMulFn α hα)
          (initialSegment (membershipRelationOn ordinals) ordinals ell) _ _).mpr
        ⟨hFβ, hseg⟩
    exact (mem_classUnion_iff _ _).mpr ⟨ordinalMul α β hα hβ, hVRan, hyβ⟩

theorem ordinalMul_isOrdinal {α β : Class} (hα : α ∈ ordinals) (hβ : β ∈ ordinals) :
    IsOrdinal (ordinalMul α β hα hβ) := by
  have hαOrd : IsOrdinal α := (mem_ordinals_iff' α).mp hα
  have hαEl : IsElement α := hαOrd.1
  have hP :=
    transfinite_induction
      (P := fun γ => ∀ (hγ : γ ∈ ordinals), IsOrdinal (ordinalMul α γ hα hγ))
      (by
        intro h0
        have hirr := Subsingleton.elim h0 ((mem_ordinals_iff' ∅).mpr emptyClass_isOrdinal)
        rw [hirr, ordinalMul_zero]
        exact emptyClass_isOrdinal)
      (by
        intro γ hγ ih hsucc
        have hcanon : succMk γ (mem_implies_isElement γ ordinals hγ) ∈ ordinals :=
          (mem_ordinals_iff' _).mpr
            (succMk_isOrdinal_of_isOrdinal ((mem_ordinals_iff' γ).mp hγ))
        have hirr := Subsingleton.elim hsucc hcanon
        have hPrev : IsOrdinal (ordinalMul α γ hα hγ) := ih hγ
        rw [hirr, ordinalMul_succ]
        exact ordinalAdd_isOrdinal ((mem_ordinals_iff' _).mpr hPrev) hα)
      (by
        intro ell hLim ih hell
        have hsegEq := initialSegment_membershipOn_ordinals_eq hLim.1
        have hEllSub : ell ⊆ ordinals := ordinal_subset_ordinals hLim.1
        have hEllEl : IsElement ell := (mem_ordinals_iff' ell).mp hLim.1 |>.1
        have hFn :=
          transfiniteIterateFn_spec (ordinalAddRightStep α hα) (∅ : Class)
            (isFunctionFromInto_ordinalAddRightStep α hα) isElement_emptyClass
        have hRestr : IsElement (relRestrict (ordinalMulFn α hα) ell) :=
          isElement_relRestrict_of_functionFrom hFn.1 hFn.2 hEllSub hEllEl
        have hRanEl := isElement_relationRange_of_isElement hRestr
        have hRanSub : relationRange (relRestrict (ordinalMulFn α hα) ell) ⊆ ordinals := by
          intro V hV
          rcases (mem_relationRange_iff' _ V).mp hV with ⟨β, hβEl, hVEl, hpair⟩
          rcases (mem_relRestrict_iff' (ordinalMulFn α hα) ell hβEl hVEl).mp hpair with
            ⟨hF, hβell⟩
          have hβOrd : β ∈ ordinals := hEllSub β hβell
          have hVeq : V = ordinalMul α β hα hβOrd :=
            (functionValue_eq_of_mem (ordinalMulFn α hα) β V hβEl hVEl
              (isFunction_ordinalMulFn α hα) (mem_domain_ordinalMulFn α hα hβOrd) hF).symm
          rw [hVeq]
          exact (mem_ordinals_iff' _).mpr (ih β hβell hβOrd)
        have hUnion := isOrdinal_classUnion_of_subset_ordinals hRanEl hRanSub
        have hirr := Subsingleton.elim hell hLim.1
        have hEq :
            ordinalMul α ell hα hell =
              classUnion (relationRange (relRestrict (ordinalMulFn α hα) ell)) := by
          rw [hirr]
          simpa [hsegEq] using ordinalMul_limit α hα ell hLim
        rw [hEq]
        exact hUnion)
  exact hP β hβ hβ

end MkLib
