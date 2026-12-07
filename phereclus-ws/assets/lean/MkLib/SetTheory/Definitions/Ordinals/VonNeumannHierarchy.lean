/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/cq-0H9f7y8o6gzWD8LAxr
  Via `definition: transfinite iteration of a class function`:
  * power step `g(x) := 𝒫(x)` as `powerStep : V → V`
  * `vonNeumannHierarchyFn := transfiniteIterateFn powerStep ∅ …`
  * `vonNeumannLevel α hα := transfiniteIterate powerStep ∅ … α hα`
  * notation: $\vonNeumann_\alpha := \power{}^\alpha(\emptyset)$

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Classes.ClassUnion
import MkLib.SetTheory.Definitions.Classes.EmptyClass
import MkLib.SetTheory.Definitions.Functions.Function
import MkLib.SetTheory.Definitions.Functions.FunctionFrom
import MkLib.SetTheory.Definitions.Functions.FunctionFromInto
import MkLib.SetTheory.Definitions.Functions.FunctionValue
import MkLib.SetTheory.Definitions.Orderings.InitialSegment
import MkLib.SetTheory.Definitions.PairsAndProducts.MemRelPair
import MkLib.SetTheory.Definitions.Relations.MembershipRelationOn
import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Definitions.Classes.PowerClass
import MkLib.SetTheory.Definitions.Relations.RelationDomain
import MkLib.SetTheory.Definitions.Relations.RelationRange
import MkLib.SetTheory.Definitions.Orderings.TransitiveClass
import MkLib.SetTheory.Definitions.Classes.UniversalClass
import MkLib.MemImpliesIsElement
import MkLib.SetTheory.Axioms.Extensionality
import MkLib.SetTheory.Axioms.PowerSet
import MkLib.SetTheory.Axioms.SchemaOfClassComprehension
import MkLib.SetTheory.Definitions.Ordinals.OrdinalNumber
import MkLib.SetTheory.Definitions.Ordinals.SuccessorAndLimitOrdinal
import MkLib.SetTheory.Definitions.Recursion.SuccessorFunction
import MkLib.SetTheory.Definitions.Recursion.TransfiniteIterationOfClassFunction
import MkLib.SetTheory.Theorems.CartesianProductIsElement
import MkLib.SetTheory.Theorems.ClassOfOrdinalsIsTransitive
import MkLib.SetTheory.Theorems.CorollaryProperRestrictionOrderIsomorphism
import MkLib.SetTheory.Theorems.DedekindInfiniteIffCountableEmbedding
import MkLib.SetTheory.Theorems.OrderedPairCharacterization
import MkLib.SetTheory.Theorems.OrderedPairIsElement
import MkLib.SetTheory.Theorems.OrdinalMembershipHelpers
import MkLib.SetTheory.Theorems.TransfiniteInduction
import MkLib.SetTheory.Theorems.UnionFormTransfiniteRecursion

namespace MkLib

open Classical

/-! ### Power-set step as a total class function `g : V → V` -/

def powerStepFormula (v : Fin 1 → Class) : Prop :=
  ∃ x, ∃ (hx : IsElement x),
    ∃ (hs : IsElement (powerClass x)),
      v 0 = orderedPair x (powerClass x) hx hs

theorem powerStepFormula_iff (q : Class) :
    powerStepFormula (Fin.cases q Fin.elim0) ↔
      ∃ x, ∃ (hx : IsElement x),
        ∃ (hs : IsElement (powerClass x)),
          q = orderedPair x (powerClass x) hx hs := by
  simp [powerStepFormula]

/-- Graph of $x \mapsto \power{x}$ on the universe. -/
noncomputable def powerStep : Class :=
  Classical.choose (schemaOfClassComprehension (n := 0) powerStepFormula Fin.elim0)

theorem mem_powerStep_iff (q : Class) :
    q ∈ powerStep ↔ powerStepFormula (Fin.cases q Fin.elim0) ∧ IsElement q :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0) powerStepFormula Fin.elim0) q

theorem mem_powerStep_iff' (q : Class) :
    q ∈ powerStep ↔
      ∃ x, ∃ (hx : IsElement x),
        ∃ (hs : IsElement (powerClass x)),
          q = orderedPair x (powerClass x) hx hs ∧ IsElement q := by
  rw [mem_powerStep_iff, powerStepFormula_iff]
  constructor
  · rintro ⟨⟨x, hx, hs, heq⟩, hq⟩
    exact ⟨x, hx, hs, heq, hq⟩
  · rintro ⟨x, hx, hs, heq, hq⟩
    exact ⟨⟨x, hx, hs, heq⟩, hq⟩

theorem isFunctionFrom_powerStep :
    IsFunctionFrom powerStep universeClass universeClass := by
  constructor
  · intro q hq
    rcases (mem_powerStep_iff' q).mp hq with ⟨x, hx, hs, heq, _⟩
    subst heq
    rw [mem_cartesianProduct_iff']
    refine ⟨x, powerClass x, hx, hs, rfl, ?_, ?_⟩
    · exact (mem_universeClass_iff_isElement x).2 hx
    · exact (mem_universeClass_iff_isElement (powerClass x)).2 hs
  · intro x y y' hx hy hy' hxy hxy'
    rcases (mem_powerStep_iff' (orderedPair x y hx hy)).mp hxy with
      ⟨x₁, hx₁, hs₁, heqy, _⟩
    rcases (mem_powerStep_iff' (orderedPair x y' hx hy')).mp hxy' with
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
      rcases (mem_relationDomain_iff' powerStep x).mp hxdom with ⟨y, hx, hy, hxy⟩
      rcases (mem_powerStep_iff' (orderedPair x y hx hy)).mp hxy with
        ⟨x', hx', hs, heq, _⟩
      have ⟨rfl, _⟩ := (orderedPair_eq_iff hx hy hx' hs).mp heq
      exact (mem_universeClass_iff_isElement x).2 hx'
    · intro hxU
      have hx : IsElement x := (mem_universeClass_iff_isElement x).1 hxU
      have hs := isElement_powerClass x hx
      have hmem :
          orderedPair x (powerClass x) hx hs ∈ powerStep := by
        refine (mem_powerStep_iff' _).mpr
          ⟨x, hx, hs, rfl, isElement_orderedPair x (powerClass x) hx hs⟩
      exact (mem_relationDomain_iff' powerStep x).mpr ⟨powerClass x, hx, hs, hmem⟩

theorem isFunctionFromInto_powerStep :
    IsFunctionFromInto powerStep universeClass universeClass :=
  isFunctionFromInto_of_isFunctionFrom isFunctionFrom_powerStep

theorem applyUniverseFn_powerStep (x : Class) (hx : x ∈ universeClass) :
    applyUniverseFn powerStep x isFunctionFromInto_powerStep hx = powerClass x := by
  have hxEl : IsElement x := (mem_universeClass_iff_isElement x).1 hx
  have hs := isElement_powerClass x hxEl
  have hyU : powerClass x ∈ universeClass :=
    (mem_universeClass_iff_isElement _).2 hs
  have hmem :
      memRelPair powerStep x (powerClass x) hxEl hs := by
    refine (mem_powerStep_iff' _).mpr
      ⟨x, hxEl, hs, rfl, isElement_orderedPair x (powerClass x) hxEl hs⟩
  exact applyUniverseFn_eq_of_mem powerStep x (powerClass x)
    isFunctionFromInto_powerStep hx hyU hmem

/-!
  Hierarchy via transfinite iteration of the power-set step
  (`definition: von neumann hierarchy`): $\vonNeumann_\alpha := \power{}^\alpha(\emptyset)$.
-/

/-- The hierarchy as a function $\ordinals \to \universe$. -/
noncomputable def vonNeumannHierarchyFn : Class :=
  transfiniteIterateFn powerStep (∅ : Class) isFunctionFromInto_powerStep isElement_emptyClass

theorem vonNeumannHierarchyFn_spec :
    IsFunctionFrom vonNeumannHierarchyFn ordinals universeClass ∧
      relationDomain vonNeumannHierarchyFn = ordinals :=
  transfiniteIterateFn_spec powerStep (∅ : Class) isFunctionFromInto_powerStep
    isElement_emptyClass

theorem isFunction_vonNeumannHierarchyFn : IsFunction vonNeumannHierarchyFn :=
  vonNeumannHierarchyFn_spec.1.2

theorem mem_domain_vonNeumannHierarchyFn {α : Class} (hα : α ∈ ordinals) :
    α ∈ relationDomain vonNeumannHierarchyFn :=
  vonNeumannHierarchyFn_spec.2.symm ▸ hα

/-- Level $\vonNeumann_\alpha := \power{}^\alpha(\emptyset)$ for $\alpha \in \ordinals$. -/
noncomputable def vonNeumannLevel (α : Class) (hα : α ∈ ordinals) : Class :=
  transfiniteIterate powerStep (∅ : Class) isFunctionFromInto_powerStep
    isElement_emptyClass α hα

theorem isElement_vonNeumannLevel (α : Class) (hα : α ∈ ordinals) :
    IsElement (vonNeumannLevel α hα) :=
  isElement_transfiniteIterate powerStep (∅ : Class) isFunctionFromInto_powerStep
    isElement_emptyClass α hα

theorem mem_vonNeumannHierarchyFn_level (α : Class) (hα : α ∈ ordinals) :
    orderedPair α (vonNeumannLevel α hα) (mem_implies_isElement α ordinals hα)
      (isElement_vonNeumannLevel α hα) ∈ vonNeumannHierarchyFn :=
  (mem_functionValue_iff vonNeumannHierarchyFn α (mem_implies_isElement α ordinals hα)
    isFunction_vonNeumannHierarchyFn (mem_domain_vonNeumannHierarchyFn hα)).2

/-! ### The three clauses -/

theorem vonNeumann_zero :
    vonNeumannLevel (∅ : Class) ((mem_ordinals_iff' ∅).mpr emptyClass_isOrdinal) =
      (∅ : Class) :=
  transfiniteIterate_zero powerStep (∅ : Class) isFunctionFromInto_powerStep
    isElement_emptyClass

theorem vonNeumann_succ (β : Class) (hβ : β ∈ ordinals) :
    vonNeumannLevel (succMk β (mem_implies_isElement β ordinals hβ))
        ((mem_ordinals_iff' _).mpr
          (succMk_isOrdinal_of_isOrdinal ((mem_ordinals_iff' β).mp hβ))) =
      powerClass (vonNeumannLevel β hβ) := by
  have h :=
    transfiniteIterate_succ powerStep (∅ : Class) isFunctionFromInto_powerStep
      isElement_emptyClass β hβ
  have hyU :
      transfiniteIterate powerStep (∅ : Class) isFunctionFromInto_powerStep
          isElement_emptyClass β hβ ∈ universeClass :=
    (mem_universeClass_iff_isElement _).mpr
      (isElement_transfiniteIterate powerStep (∅ : Class) isFunctionFromInto_powerStep
        isElement_emptyClass β hβ)
  exact h.trans (applyUniverseFn_powerStep _ hyU)

theorem vonNeumann_limit (ell : Class) (hLim : IsLimitOrdinal ell) :
    vonNeumannLevel ell hLim.1 =
      classUnion
        (relationRange
          (relRestrict vonNeumannHierarchyFn
            (initialSegment (membershipRelationOn ordinals) ordinals ell))) := by
  simpa [vonNeumannLevel, vonNeumannHierarchyFn] using
    transfiniteIterate_limit powerStep (∅ : Class) isFunctionFromInto_powerStep
      isElement_emptyClass ell hLim

theorem mem_vonNeumannLevel_limit_iff' (ell : Class) (hLim : IsLimitOrdinal ell)
    (y : Class) :
    y ∈ vonNeumannLevel ell hLim.1 ↔
      ∃ β, ∃ (hβ : β ∈ ordinals), β ∈ ell ∧ y ∈ vonNeumannLevel β hβ := by
  rw [vonNeumann_limit ell hLim]
  constructor
  · intro hy
    rcases (mem_classUnion_iff _ y).mp hy with ⟨V, hVRan, hyV⟩
    rcases (mem_relationRange_iff' _ V).mp hVRan with ⟨β, hβEl, hVEl, hpair⟩
    have hseg :
        β ∈ initialSegment (membershipRelationOn ordinals) ordinals ell :=
      (mem_relRestrict_iff' vonNeumannHierarchyFn
          (initialSegment (membershipRelationOn ordinals) ordinals ell) _ _).mp hpair |>.2
    have hβOrd : β ∈ ordinals :=
      initialSegment_subset (membershipRelationOn ordinals) ordinals ell β hseg
    have hβell : β ∈ ell := by
      have := (mem_initialSegment_iff' (membershipRelationOn ordinals) ordinals ell
        (hxX := hβOrd)).mp hseg
      rcases this with ⟨_, _, hmemRel⟩
      exact (mem_membershipRelationOn_iff' ordinals hβOrd hLim.1).mp hmemRel
    have hVeq : V = vonNeumannLevel β hβOrd := by
      have hpair' :=
        (mem_relRestrict_iff' vonNeumannHierarchyFn
            (initialSegment (membershipRelationOn ordinals) ordinals ell) _ _).mp hpair |>.1
      exact (functionValue_eq_of_mem vonNeumannHierarchyFn β V
        (mem_implies_isElement β ordinals hβOrd) hVEl
        isFunction_vonNeumannHierarchyFn (mem_domain_vonNeumannHierarchyFn hβOrd) hpair').symm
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
    have hFβ := mem_vonNeumannHierarchyFn_level β hβ
    have hVRan :
        vonNeumannLevel β hβ ∈
          relationRange
            (relRestrict vonNeumannHierarchyFn
              (initialSegment (membershipRelationOn ordinals) ordinals ell)) := by
      refine (mem_relationRange_iff' _ _).mpr
        ⟨β, hβEl, isElement_vonNeumannLevel β hβ, ?_⟩
      exact (mem_relRestrict_iff' vonNeumannHierarchyFn
          (initialSegment (membershipRelationOn ordinals) ordinals ell) _ _).mpr
        ⟨hFβ, hseg⟩
    exact (mem_classUnion_iff _ _).mpr ⟨vonNeumannLevel β hβ, hVRan, hyβ⟩

/-! ### Universe class -/

def vonNeumannUniverseFormula (v : Fin 1 → Class) : Prop :=
  ∃ α, ∃ (hα : α ∈ ordinals), v 0 ∈ vonNeumannLevel α hα

theorem vonNeumannUniverseFormula_iff (x : Class) :
    vonNeumannUniverseFormula (Fin.cases x Fin.elim0) ↔
      ∃ α, ∃ (hα : α ∈ ordinals), x ∈ vonNeumannLevel α hα := by
  simp [vonNeumannUniverseFormula]

/-- The von Neumann universe $\vonNeumann := \bigcup_{\alpha \in \ordinals} \vonNeumann_\alpha$. -/
noncomputable def vonNeumannUniverse : Class :=
  Classical.choose (schemaOfClassComprehension (n := 0) vonNeumannUniverseFormula Fin.elim0)

theorem mem_vonNeumannUniverse_iff (x : Class) :
    x ∈ vonNeumannUniverse ↔
      vonNeumannUniverseFormula (Fin.cases x Fin.elim0) ∧ IsElement x :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0) vonNeumannUniverseFormula Fin.elim0) x

theorem mem_vonNeumannUniverse_iff' (x : Class) :
    x ∈ vonNeumannUniverse ↔
      ∃ α, ∃ (hα : α ∈ ordinals), x ∈ vonNeumannLevel α hα := by
  rw [mem_vonNeumannUniverse_iff, vonNeumannUniverseFormula_iff]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ?_⟩
    rcases h with ⟨α, hα, hx⟩
    exact mem_implies_isElement x (vonNeumannLevel α hα) hx

theorem vonNeumannLevel_subset_universe (α : Class) (hα : α ∈ ordinals) :
    vonNeumannLevel α hα ⊆ universeClass := by
  intro x hx
  exact (mem_universeClass_iff_isElement x).2
    (mem_implies_isElement x (vonNeumannLevel α hα) hx)

theorem vonNeumannUniverse_subset_universe : vonNeumannUniverse ⊆ universeClass := by
  intro x hx
  rcases (mem_vonNeumannUniverse_iff' x).mp hx with ⟨α, hα, hxα⟩
  exact vonNeumannLevel_subset_universe α hα x hxα

/-! ### Transitivity and monotonicity -/

theorem vonNeumannLevel_isTransitive (α : Class) (hα : α ∈ ordinals) :
    IsTransitiveClass (vonNeumannLevel α hα) := by
  have h :=
    transfinite_induction
      (P := fun α =>
        ∀ (hα : α ∈ ordinals), IsTransitiveClass (vonNeumannLevel α hα))
      (by
        intro h0 x hx y _
        have : vonNeumannLevel (∅ : Class) h0 = (∅ : Class) := vonNeumann_zero
        rw [this] at hx
        exact absurd hx (not_mem_emptyClass x))
      (by
        intro β hβ ih _hsucc
        have hEq := vonNeumann_succ β hβ
        intro x hx y hyx
        rw [hEq] at hx
        rcases (mem_powerClass_iff' _ x).mp hx with ⟨_, hxSub⟩
        have hyβ : y ∈ vonNeumannLevel β hβ := hxSub y hyx
        have hyEl : IsElement y := mem_implies_isElement y (vonNeumannLevel β hβ) hyβ
        have hyP : y ∈ powerClass (vonNeumannLevel β hβ) :=
          (mem_powerClass_iff' _ _).mpr ⟨hyEl, fun z hz => (ih hβ) y hyβ z hz⟩
        rw [hEq]
        exact hyP)
      (by
        intro ell hLim ih hell
        intro x hx y hyx
        rcases (mem_vonNeumannLevel_limit_iff' ell hLim x).mp hx with ⟨β, hβ, hβell, hxβ⟩
        have hyβ : y ∈ vonNeumannLevel β hβ := (ih β hβell hβ) _ hxβ _ hyx
        exact (mem_vonNeumannLevel_limit_iff' ell hLim y).mpr ⟨β, hβ, hβell, hyβ⟩)
  exact h α hα hα

theorem vonNeumannLevel_mono {β α : Class} (hβ : β ∈ ordinals) (hα : α ∈ ordinals)
    (hβα : β ∈ α) : vonNeumannLevel β hβ ⊆ vonNeumannLevel α hα := by
  have h :=
    transfinite_induction
      (P := fun α =>
        ∀ (hα : α ∈ ordinals),
          ∀ β (hβ : β ∈ ordinals), β ∈ α →
            vonNeumannLevel β hβ ⊆ vonNeumannLevel α hα)
      (by
        intro _h0 β _hβ hβ0
        exact absurd hβ0 (not_mem_emptyClass β))
      (by
        intro γ hγ ih _hsucc β hβ hβsucc
        have hγEl := mem_implies_isElement γ ordinals hγ
        have hEq := vonNeumann_succ γ hγ
        have hmem := (mem_succMk_iff γ β hγEl).mp hβsucc
        intro x hx
        have hxγ : x ∈ vonNeumannLevel γ hγ := by
          rcases hmem with hβγ | hβeq
          · exact ih hγ β hβ hβγ x hx
          · have : β = γ := hβeq
            subst this
            exact hx
        have hxSub : x ⊆ vonNeumannLevel γ hγ :=
          vonNeumannLevel_isTransitive γ hγ x hxγ
        have hxEl : IsElement x := mem_implies_isElement x (vonNeumannLevel γ hγ) hxγ
        have hxP : x ∈ powerClass (vonNeumannLevel γ hγ) :=
          (mem_powerClass_iff' _ _).mpr ⟨hxEl, hxSub⟩
        rw [hEq]
        exact hxP)
      (by
        intro ell hLim _ih _hell β hβ hβell
        intro x hx
        exact (mem_vonNeumannLevel_limit_iff' ell hLim x).mpr ⟨β, hβ, hβell, hx⟩)
  exact h α hα hα β hβ hβα

/-- If $x \subseteq \vonNeumann_\beta$, then $x \in \vonNeumann_{\successor(\beta)}$. -/
theorem mem_vonNeumannLevel_succ_of_subset {β x : Class} (hβ : β ∈ ordinals)
    (hx : IsElement x) (hxSub : x ⊆ vonNeumannLevel β hβ) :
    x ∈ vonNeumannLevel (succMk β (mem_implies_isElement β ordinals hβ))
      ((mem_ordinals_iff' _).mpr
        (succMk_isOrdinal_of_isOrdinal ((mem_ordinals_iff' β).mp hβ))) := by
  have hEq := vonNeumann_succ β hβ
  have hxP : x ∈ powerClass (vonNeumannLevel β hβ) :=
    (mem_powerClass_iff' _ _).mpr ⟨hx, hxSub⟩
  rw [hEq]
  exact hxP

/-- If $y \in \vonNeumann_\beta$, then some $\alpha \in \beta$ has $y \subseteq \vonNeumann_\alpha$. -/
theorem exists_level_subset_of_mem_vonNeumannLevel {β y : Class} (hβ : β ∈ ordinals)
    (hy : y ∈ vonNeumannLevel β hβ) :
    ∃ α, ∃ (hα : α ∈ ordinals), α ∈ β ∧ y ⊆ vonNeumannLevel α hα := by
  have h :=
    transfinite_induction
      (P := fun β =>
        ∀ (hβ : β ∈ ordinals),
          ∀ y, y ∈ vonNeumannLevel β hβ →
            ∃ α, ∃ (hα : α ∈ ordinals), α ∈ β ∧ y ⊆ vonNeumannLevel α hα)
      (by
        intro h0 y hy
        have : vonNeumannLevel (∅ : Class) h0 = (∅ : Class) := vonNeumann_zero
        rw [this] at hy
        exact absurd hy (not_mem_emptyClass y))
      (by
        intro γ hγ _ih _hsucc y hy
        have hγEl := mem_implies_isElement γ ordinals hγ
        have hEq := vonNeumann_succ γ hγ
        rw [hEq] at hy
        rcases (mem_powerClass_iff' _ y).mp hy with ⟨_, hySub⟩
        refine ⟨γ, hγ, ?_, hySub⟩
        exact (mem_succMk_iff γ γ hγEl).mpr (Or.inr rfl))
      (by
        intro ell hLim ih hell y hy
        rcases (mem_vonNeumannLevel_limit_iff' ell hLim y).mp hy with ⟨γ, hγ, hγell, hyγ⟩
        rcases ih γ hγell hγ y hyγ with ⟨α, hα, hαγ, hySub⟩
        refine ⟨α, hα, ?_, hySub⟩
        exact ((mem_ordinals_iff' ell).mp hell).2.1 γ hγell α hαγ)
  exact h β hβ hβ y hy

end MkLib
