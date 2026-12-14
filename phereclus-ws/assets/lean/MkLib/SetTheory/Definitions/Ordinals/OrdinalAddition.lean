/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/hpCMeHW598McjHnglHCQT
  Ordinal addition is iteration of the successor function:
  * `ordinalAddFn α := transfiniteIterateFn successorFunction α`
  * `ordinalAdd α β := transfiniteIterate successorFunction α β`
  * clauses: zero, successor via `applyUniverseFn_successorFunction`, limit via the iterate
-/

import MkLib.SetTheory.Definitions.Classes.ClassUnion
import MkLib.SetTheory.Definitions.Classes.EmptyClass
import MkLib.SetTheory.Definitions.Classes.UniversalClass
import MkLib.SetTheory.Definitions.Functions.Function
import MkLib.SetTheory.Definitions.Functions.FunctionFrom
import MkLib.SetTheory.Definitions.Functions.FunctionValue
import MkLib.SetTheory.Definitions.Orderings.InitialSegment
import MkLib.SetTheory.Definitions.PairsAndProducts.MemRelPair
import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Definitions.Recursion.SuccessorFunction
import MkLib.SetTheory.Definitions.Recursion.TransfiniteIterationOfClassFunction
import MkLib.SetTheory.Definitions.Relations.MembershipRelationOn
import MkLib.SetTheory.Definitions.Relations.RelationRange
import MkLib.SetTheory.Definitions.Relations.RelationRestrictionToSubclass
import MkLib.MemImpliesIsElement
import MkLib.SetTheory.Definitions.Ordinals.OrdinalNumber
import MkLib.SetTheory.Definitions.Ordinals.SuccessorAndLimitOrdinal
import MkLib.SetTheory.Axioms.Union
import MkLib.SetTheory.Theorems.ClassOfOrdinalsIsTransitive
import MkLib.SetTheory.Theorems.DedekindInfiniteIffCountableEmbedding
import MkLib.SetTheory.Theorems.OrderedPairIsElement
import MkLib.SetTheory.Theorems.OrdinalMembershipHelpers
import MkLib.SetTheory.Theorems.OrdinalsAreComparable
import MkLib.SetTheory.Theorems.TransfiniteInduction
import MkLib.SetTheory.Theorems.TransfiniteRecursion
import MkLib.SetTheory.Theorems.UnionFormTransfiniteRecursion
import MkLib.SetTheory.Theorems.WellOrderRecursion

namespace MkLib

/-! ### Successor as a step of iteration -/

theorem applyUniverseFn_successorFunction (x : Class) (hx : x ∈ universeClass) :
    applyUniverseFn successorFunction x isFunctionFromInto_successorFunction hx =
      succMk x ((mem_universeClass_iff_isElement x).1 hx) := by
  have hxEl : IsElement x := (mem_universeClass_iff_isElement x).1 hx
  have hs := isElement_succMk x hxEl
  have hyU : succMk x hxEl ∈ universeClass :=
    (mem_universeClass_iff_isElement _).2 hs
  have hmem : memRelPair successorFunction x (succMk x hxEl) hxEl hs := by
    refine (mem_successorFunction_iff _).mpr
      ⟨⟨x, hxEl, hs, rfl⟩, isElement_orderedPair x (succMk x hxEl) hxEl hs⟩
  exact applyUniverseFn_eq_of_mem successorFunction x (succMk x hxEl)
    isFunctionFromInto_successorFunction hx hyU hmem

/-! ### The sum, as iteration of successor -/

noncomputable def ordinalAddFn (α : Class) (hα : IsElement α) : Class :=
  transfiniteIterateFn successorFunction α isFunctionFromInto_successorFunction hα

theorem ordinalAddFn_spec (α : Class) (hα : IsElement α) :
    IsFunctionFrom (ordinalAddFn α hα) ordinals universeClass ∧
      relationDomain (ordinalAddFn α hα) = ordinals :=
  transfiniteIterateFn_spec successorFunction α isFunctionFromInto_successorFunction hα

theorem isFunction_ordinalAddFn (α : Class) (hα : IsElement α) :
    IsFunction (ordinalAddFn α hα) :=
  (ordinalAddFn_spec α hα).1.2

theorem mem_domain_ordinalAddFn (α : Class) (hα : IsElement α) {β : Class}
    (hβ : β ∈ ordinals) : β ∈ relationDomain (ordinalAddFn α hα) :=
  (ordinalAddFn_spec α hα).2.symm ▸ hβ

/-- \(\alpha + \beta\), for a set \(\alpha\) and an ordinal \(\beta\). -/
noncomputable def ordinalAdd (α β : Class) (hα : IsElement α) (hβ : β ∈ ordinals) : Class :=
  transfiniteIterate successorFunction α isFunctionFromInto_successorFunction hα β hβ

theorem isElement_ordinalAdd (α β : Class) (hα : IsElement α) (hβ : β ∈ ordinals) :
    IsElement (ordinalAdd α β hα hβ) :=
  isElement_transfiniteIterate successorFunction α isFunctionFromInto_successorFunction hα β hβ

theorem mem_ordinalAddFn (α β : Class) (hα : IsElement α) (hβ : β ∈ ordinals) :
    orderedPair β (ordinalAdd α β hα hβ) (mem_implies_isElement β ordinals hβ)
      (isElement_ordinalAdd α β hα hβ) ∈ ordinalAddFn α hα :=
  (mem_functionValue_iff (ordinalAddFn α hα) β (mem_implies_isElement β ordinals hβ)
    (isFunction_ordinalAddFn α hα) (mem_domain_ordinalAddFn α hα hβ)).2

/-! ### The three clauses -/

theorem ordinalAdd_zero (α : Class) (hα : IsElement α) :
    ordinalAdd α (∅ : Class) hα ((mem_ordinals_iff' ∅).mpr emptyClass_isOrdinal) = α :=
  transfiniteIterate_zero successorFunction α isFunctionFromInto_successorFunction hα

theorem ordinalAdd_succ (α β : Class) (hα : IsElement α) (hβ : β ∈ ordinals) :
    ordinalAdd α (succMk β (mem_implies_isElement β ordinals hβ)) hα
        ((mem_ordinals_iff' _).mpr
          (succMk_isOrdinal_of_isOrdinal ((mem_ordinals_iff' β).mp hβ))) =
      succMk (ordinalAdd α β hα hβ) (isElement_ordinalAdd α β hα hβ) := by
  have h :=
    transfiniteIterate_succ successorFunction α isFunctionFromInto_successorFunction hα β hβ
  have hyU : ordinalAdd α β hα hβ ∈ universeClass :=
    (mem_universeClass_iff_isElement _).mpr (isElement_ordinalAdd α β hα hβ)
  exact h.trans (applyUniverseFn_successorFunction _ hyU)

theorem ordinalAdd_limit (α : Class) (hα : IsElement α) (ell : Class)
    (hLim : IsLimitOrdinal ell) :
    ordinalAdd α ell hα hLim.1 =
      classUnion
        (relationRange
          (relRestrict (ordinalAddFn α hα)
            (initialSegment (membershipRelationOn ordinals) ordinals ell))) := by
  simpa [ordinalAdd, ordinalAddFn] using
    transfiniteIterate_limit successorFunction α isFunctionFromInto_successorFunction hα ell hLim

/-- Membership in a limit sum is membership in an earlier sum. -/
theorem mem_ordinalAdd_limit_iff' (α : Class) (hα : IsElement α) (ell : Class)
    (hLim : IsLimitOrdinal ell) (y : Class) :
    y ∈ ordinalAdd α ell hα hLim.1 ↔
      ∃ β, ∃ (hβ : β ∈ ordinals), β ∈ ell ∧ y ∈ ordinalAdd α β hα hβ := by
  rw [ordinalAdd_limit α hα ell hLim]
  constructor
  · intro hy
    rcases (mem_classUnion_iff _ y).mp hy with ⟨V, hVRan, hyV⟩
    rcases (mem_relationRange_iff' _ V).mp hVRan with ⟨β, hβEl, hVEl, hpair⟩
    have hseg :
        β ∈ initialSegment (membershipRelationOn ordinals) ordinals ell :=
      (mem_relRestrict_iff' (ordinalAddFn α hα)
          (initialSegment (membershipRelationOn ordinals) ordinals ell) _ _).mp hpair |>.2
    have hβOrd : β ∈ ordinals :=
      initialSegment_subset (membershipRelationOn ordinals) ordinals ell β hseg
    have hβell : β ∈ ell := by
      have hmemSeg :=
        (mem_initialSegment_iff' (membershipRelationOn ordinals) ordinals ell
          (hxX := hβOrd)).mp hseg
      rcases hmemSeg with ⟨_, _, hmemRel⟩
      exact (mem_membershipRelationOn_iff' ordinals hβOrd hLim.1).mp hmemRel
    have hVeq : V = ordinalAdd α β hα hβOrd := by
      have hpair' :=
        (mem_relRestrict_iff' (ordinalAddFn α hα)
            (initialSegment (membershipRelationOn ordinals) ordinals ell) _ _).mp hpair |>.1
      exact (functionValue_eq_of_mem (ordinalAddFn α hα) β V
        (mem_implies_isElement β ordinals hβOrd) hVEl
        (isFunction_ordinalAddFn α hα) (mem_domain_ordinalAddFn α hα hβOrd) hpair').symm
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
    have hFβ := mem_ordinalAddFn α β hα hβ
    have hVRan :
        ordinalAdd α β hα hβ ∈
          relationRange
            (relRestrict (ordinalAddFn α hα)
              (initialSegment (membershipRelationOn ordinals) ordinals ell)) := by
      refine (mem_relationRange_iff' _ _).mpr
        ⟨β, hβEl, isElement_ordinalAdd α β hα hβ, ?_⟩
      exact (mem_relRestrict_iff' (ordinalAddFn α hα)
          (initialSegment (membershipRelationOn ordinals) ordinals ell) _ _).mpr
        ⟨hFβ, hseg⟩
    exact (mem_classUnion_iff _ _).mpr ⟨ordinalAdd α β hα hβ, hVRan, hyβ⟩

/-! ### The sum of ordinals is an ordinal -/

theorem ordinals_isStrictTotalOrderingOn_add :
    IsStrictTotalOrderingOn (membershipRelationOn ordinals) ordinals := by
  refine ⟨ordinals_isStrictOrderingOn, ?_⟩
  intro x y hx hy hne
  rcases ordinals_are_comparable x ((mem_ordinals_iff' x).mp hx)
      y ((mem_ordinals_iff' y).mp hy) with hxy | heq | hyx
  · exact Or.inl ((mem_membershipRelationOn_iff' ordinals hx hy).mpr hxy)
  · exact absurd heq hne
  · exact Or.inr ((mem_membershipRelationOn_iff' ordinals hy hx).mpr hyx)

theorem ordinals_isWellOrderedByMembershipOn_add :
    IsWellOrderedByMembershipOn ordinals :=
  ⟨ordinals_isStrictOrderingOn, ordinals_isStrictTotalOrderingOn_add, ordinals_isWellFoundedOn⟩

theorem isOrdinal_of_transitive_subset_ordinals {Y : Class}
    (hY : IsElement Y) (hYtr : IsTransitiveClass Y) (hYsub : Y ⊆ ordinals) :
    IsOrdinal Y :=
  ⟨hY, hYtr,
    isWellOrderedByMembershipOn_of_subset hYsub ordinals_isWellOrderedByMembershipOn_add⟩

theorem isOrdinal_classUnion_of_subset_ordinals {A : Class}
    (hA : IsElement A) (hAsub : A ⊆ ordinals) : IsOrdinal (classUnion A) := by
  have hEl := isElement_classUnion A hA
  have hSub : classUnion A ⊆ ordinals := by
    intro x hx
    rcases (mem_classUnion_iff A x).mp hx with ⟨α, hαA, hxα⟩
    exact ordinals_isTransitiveClass α (hAsub α hαA) x hxα
  have hTr : IsTransitiveClass (classUnion A) := by
    intro y hy z hz
    rcases (mem_classUnion_iff A y).mp hy with ⟨α, hαA, hyα⟩
    have hαOrd : IsOrdinal α := (mem_ordinals_iff' α).mp (hAsub α hαA)
    exact (mem_classUnion_iff A z).mpr ⟨α, hαA, hαOrd.2.1 y hyα z hz⟩
  exact isOrdinal_of_transitive_subset_ordinals hEl hTr hSub

theorem ordinalAdd_isOrdinal {α β : Class} (hα : α ∈ ordinals) (hβ : β ∈ ordinals) :
    IsOrdinal (ordinalAdd α β ((mem_ordinals_iff' α).mp hα).1 hβ) := by
  have hαEl : IsElement α := (mem_ordinals_iff' α).mp hα |>.1
  have hαOrd : IsOrdinal α := (mem_ordinals_iff' α).mp hα
  have hP :=
    transfinite_induction
      (P := fun γ => ∀ (hγ : γ ∈ ordinals), IsOrdinal (ordinalAdd α γ hαEl hγ))
      (by
        intro h0
        have hirr := Subsingleton.elim h0 ((mem_ordinals_iff' ∅).mpr emptyClass_isOrdinal)
        rw [hirr, ordinalAdd_zero]
        exact hαOrd)
      (by
        intro γ hγ ih hsucc
        have hcanon : succMk γ (mem_implies_isElement γ ordinals hγ) ∈ ordinals :=
          (mem_ordinals_iff' _).mpr
            (succMk_isOrdinal_of_isOrdinal ((mem_ordinals_iff' γ).mp hγ))
        have hirr := Subsingleton.elim hsucc hcanon
        rw [hirr, ordinalAdd_succ]
        exact succMk_isOrdinal_of_isOrdinal (ih hγ))
      (by
        intro ell hLim ih hell
        have hsegEq := initialSegment_membershipOn_ordinals_eq hLim.1
        have hEllSub : ell ⊆ ordinals := ordinal_subset_ordinals hLim.1
        have hEllEl : IsElement ell := (mem_ordinals_iff' ell).mp hLim.1 |>.1
        have hRestr : IsElement
            (relRestrict (ordinalAddFn α hαEl) ell) :=
          isElement_relRestrict_of_functionFrom (ordinalAddFn_spec α hαEl).1
            (ordinalAddFn_spec α hαEl).2 hEllSub hEllEl
        have hRanEl : IsElement (relationRange (relRestrict (ordinalAddFn α hαEl) ell)) :=
          isElement_relationRange_of_isElement hRestr
        have hRanSub : relationRange (relRestrict (ordinalAddFn α hαEl) ell) ⊆ ordinals := by
          intro V hV
          rcases (mem_relationRange_iff' _ V).mp hV with ⟨β, hβEl, hVEl, hpair⟩
          rcases (mem_relRestrict_iff' (ordinalAddFn α hαEl) ell hβEl hVEl).mp hpair with
            ⟨hF, hβell⟩
          have hβOrd : β ∈ ordinals := hEllSub β hβell
          have hVeq : V = ordinalAdd α β hαEl hβOrd :=
            (functionValue_eq_of_mem (ordinalAddFn α hαEl) β V hβEl hVEl
              (isFunction_ordinalAddFn α hαEl) (mem_domain_ordinalAddFn α hαEl hβOrd) hF).symm
          rw [hVeq]
          exact (mem_ordinals_iff' _).mpr (ih β hβell hβOrd)
        have hUnion := isOrdinal_classUnion_of_subset_ordinals hRanEl hRanSub
        have hirr := Subsingleton.elim hell hLim.1
        have hEq :
            ordinalAdd α ell hαEl hell =
              classUnion (relationRange (relRestrict (ordinalAddFn α hαEl) ell)) := by
          rw [hirr]
          simpa [hsegEq] using ordinalAdd_limit α hαEl ell hLim
        rw [hEq]
        exact hUnion)
  exact hP β hβ hβ

end MkLib
