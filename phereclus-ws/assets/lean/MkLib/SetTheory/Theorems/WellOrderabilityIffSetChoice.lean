/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/Ufs02G-woFh2wv_ub9PTf

  Coverage failed. The statement claims the equivalence holds without Foundation. The theorem
  does not state that, and the choice-to-well-ordering proof depends on epsilon induction. The
  coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.CartesianProduct
import MkLib.SetTheory.Definitions.Classes.Complement
import MkLib.SetTheory.Definitions.Classes.EmptyClass
import MkLib.SetTheory.Definitions.Functions.EmbedsInto
import MkLib.SetTheory.Definitions.Functions.Function
import MkLib.SetTheory.Definitions.Functions.FunctionFrom
import MkLib.SetTheory.Definitions.Functions.FunctionFromInto
import MkLib.SetTheory.Definitions.Functions.FunctionValue
import MkLib.SetTheory.Definitions.Orderings.InitialSegment
import MkLib.SetTheory.Definitions.Functions.Injective
import MkLib.SetTheory.Definitions.PairsAndProducts.MemRelPair
import MkLib.SetTheory.Definitions.Relations.MembershipRelationOn
import MkLib.SetTheory.Definitions.Orderings.Minimum
import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Definitions.PairsAndProducts.PairClass
import MkLib.SetTheory.Definitions.Classes.PowerClass
import MkLib.SetTheory.Definitions.Relations.RelationDomain
import MkLib.SetTheory.Definitions.Relations.RelationRange
import MkLib.SetTheory.Definitions.Classes.UniversalClass
import MkLib.SetTheory.Definitions.Orderings.WellOrdering
import MkLib.MemImpliesIsElement
import MkLib.SetTheory.Axioms.Extensionality
import MkLib.SetTheory.Axioms.SchemaOfClassComprehension
import MkLib.SetTheory.Definitions.ChoiceFunctionOn
import MkLib.SetTheory.Definitions.GlobalChoiceFunction
import MkLib.SetTheory.Definitions.Numbers.NaturalNumber
import MkLib.SetTheory.Definitions.Ordinals.OrdinalNumber
import MkLib.SetTheory.Definitions.Relations.RelationRestrictionToSubclass
import MkLib.SetTheory.Theorems.HartogsSet
import MkLib.SetTheory.Theorems.OrderedPairCharacterization
import MkLib.SetTheory.Theorems.OrderedPairIsElement
import MkLib.SetTheory.Theorems.OrdinalsClassWellFounded
import MkLib.SetTheory.Theorems.SubsetOfElement
import MkLib.SetTheory.Theorems.TotalOrderingMinimalsUnique
import MkLib.SetTheory.Theorems.TransfiniteRecursion
import MkLib.SetTheory.Theorems.WellOrderPowerSetFromWellOrderedSet

namespace MkLib

/-! ### Well-ordering of a set ⇒ choice function on that set -/

theorem nonempty_of_mem_setChoiceDomain {X A : Class} (hA : A ∈ setChoiceDomain X) :
    ∃ y, y ∈ A := by
  rcases Classical.em (ClassHasNoMembers A) with hempty | hne
  · have hAEmpty : A = emptyClass := (eq_emptyClass_iff_classHasNoMembers).mpr hempty
    have hASing : emptyClass ∈ singletonEmptyClass :=
      (mem_pairClass_iff' emptyClass emptyClass emptyClass).mpr ⟨Or.inl rfl, isElement_emptyClass⟩
    exact absurd (hAEmpty ▸ hASing) (not_empty_of_mem_setChoiceDomain hA)
  · rcases Classical.not_forall.mp hne with ⟨y, hy⟩
    exact ⟨y, Classical.not_not.mp hy⟩

def setChoiceGraphFormula (X R : Class) (v : Fin 1 → Class) : Prop :=
  ∃ A y, ∃ (hAdom : A ∈ setChoiceDomain X) (hy : IsElement y),
    v 0 = orderedPair A y (isElement_of_mem_setChoiceDomain hAdom) hy ∧
      y ∈ minimumClass R A

theorem setChoiceGraphFormula_iff (X R p : Class) :
    setChoiceGraphFormula X R (Fin.cases p Fin.elim0) ↔
      ∃ A y, ∃ (hAdom : A ∈ setChoiceDomain X) (hy : IsElement y),
        p = orderedPair A y (isElement_of_mem_setChoiceDomain hAdom) hy ∧
          y ∈ minimumClass R A := by
  simp [setChoiceGraphFormula]

noncomputable def setChoiceGraph (X R : Class) : Class :=
  Classical.choose
    (schemaOfClassComprehension (n := 0) (setChoiceGraphFormula X R) Fin.elim0)

theorem mem_setChoiceGraph_iff (X R p : Class) :
    p ∈ setChoiceGraph X R ↔
      setChoiceGraphFormula X R (Fin.cases p Fin.elim0) ∧ IsElement p :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0) (setChoiceGraphFormula X R) Fin.elim0) p

private theorem exists_minimum_mem_setChoice {X R A : Class}
    (hRU : IsWellOrderingOn R X) (hAdom : A ∈ setChoiceDomain X) :
    ∃ y, y ∈ minimumClass R A := by
  have hAsub := subset_of_mem_setChoiceDomain hAdom
  rcases nonempty_of_mem_setChoiceDomain hAdom with ⟨z, hz⟩
  have hAfield : ∀ w, w ∈ A → w ∈ X := fun w hw => hAsub w hw
  rcases hRU.2.2 hAfield ⟨z, hz⟩ with ⟨m, hm, hmin⟩
  refine ⟨m, ?_⟩
  rw [mem_minimumClass_iff']
  refine ⟨hm, fun w hw hyw hxm hwmR => ?_⟩
  rcases hmin hw with hRmw | rfl
  · exact hRU.1.1.2 (hAfield w hw) (hAfield m hm) hwmR hRmw
  · rfl

theorem isFunction_setChoiceGraph {X R : Class} (hRU : IsWellOrderingOn R X) :
    IsFunction (setChoiceGraph X R) := by
  intro A y y' hA hy hy' hAy hAy'
  rcases (mem_setChoiceGraph_iff X R (orderedPair A y hA hy)).mp hAy with ⟨hform, _⟩
  rcases hform with ⟨A₁, y₁, hAdom, hy₁, heq, hyMin⟩
  obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hA hy
    (isElement_of_mem_setChoiceDomain hAdom) hy₁).mp heq
  rcases (mem_setChoiceGraph_iff X R (orderedPair A y' hA hy')).mp hAy' with ⟨hform', _⟩
  rcases hform' with ⟨A₂, y₂, hAdom', hy₂, heq', hy'Min⟩
  obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hA hy'
    (isElement_of_mem_setChoiceDomain hAdom') hy₂).mp heq'
  exact totalOrdering_minimum_unique
    (fun z hz => subset_of_mem_setChoiceDomain hAdom z hz)
    (nonempty_of_mem_setChoiceDomain hAdom) hRU.1 hyMin hy'Min

theorem isFunctionFrom_setChoiceGraph {X R : Class} (hRU : IsWellOrderingOn R X) :
    IsFunctionFrom (setChoiceGraph X R) (setChoiceDomain X) universeClass := by
  refine ⟨fun p hp => ?_, isFunction_setChoiceGraph hRU, ?_⟩
  · rcases (mem_setChoiceGraph_iff X R p).mp hp with ⟨hform, _⟩
    rcases hform with ⟨A, y, hAdom, hy, heq, hyMin⟩
    subst heq
    have hyA : y ∈ A := (mem_minimumClass_iff' R A y).mp hyMin |>.left
    exact (mem_cartesianProduct_iff' (setChoiceDomain X) universeClass _).mpr
      ⟨A, y, isElement_of_mem_setChoiceDomain hAdom, hy, rfl, hAdom,
        (mem_universeClass_iff_isElement y).mpr (mem_implies_isElement y A hyA)⟩
  · apply extensionality
    intro A
    constructor
    · intro hA
      rcases (mem_relationDomain_iff' (setChoiceGraph X R) A).mp hA with ⟨y, hAE, hy, hAy⟩
      rcases (mem_setChoiceGraph_iff X R (orderedPair A y hAE hy)).mp hAy with ⟨hform, _⟩
      rcases hform with ⟨A₁, y₁, hAdom, hy₁, heq, _⟩
      obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hAE hy
        (isElement_of_mem_setChoiceDomain hAdom) hy₁).mp heq
      exact hAdom
    · intro hAdom
      rcases exists_minimum_mem_setChoice hRU hAdom with ⟨y, hyMin⟩
      have hy : IsElement y :=
        mem_implies_isElement y A ((mem_minimumClass_iff' R A y).mp hyMin).left
      have hpair :
          orderedPair A y (isElement_of_mem_setChoiceDomain hAdom) hy ∈ setChoiceGraph X R := by
        rw [mem_setChoiceGraph_iff, setChoiceGraphFormula_iff]
        exact ⟨⟨A, y, hAdom, hy, rfl, hyMin⟩, isElement_orderedPair _ _ _ _⟩
      rw [mem_relationDomain_iff']
      exact ⟨y, isElement_of_mem_setChoiceDomain hAdom, hy, hpair⟩

theorem mem_setChoiceGraph_of_mem_minimum {X R A y : Class}
    (hAdom : A ∈ setChoiceDomain X) (hy : IsElement y) (hymin : y ∈ minimumClass R A) :
    orderedPair A y (isElement_of_mem_setChoiceDomain hAdom) hy ∈ setChoiceGraph X R := by
  rw [mem_setChoiceGraph_iff, setChoiceGraphFormula_iff]
  exact ⟨⟨A, y, hAdom, hy, rfl, hymin⟩, isElement_orderedPair _ _ _ _⟩

theorem well_orderability_implies_set_choice {X R : Class}
    (_hX : IsElement X) (hRU : IsWellOrderingOn R X) :
    ∃ f, IsChoiceFunctionOn X f := by
  refine ⟨setChoiceGraph X R, isFunctionFrom_setChoiceGraph hRU, ?_⟩
  intro A hAdom
  rcases exists_minimum_mem_setChoice hRU hAdom with ⟨y, hyMin⟩
  have hy : IsElement y :=
    mem_implies_isElement y A ((mem_minimumClass_iff' R A y).mp hyMin).left
  refine ⟨y, hy, mem_setChoiceGraph_of_mem_minimum hAdom hy hyMin,
    (mem_minimumClass_iff' R A y).mp hyMin |>.left⟩

/-! ### Set choice ⇒ well-orderability (Zermelo along Hartogs, no Foundation) -/

theorem setChoice_picks_from {X f T : Class}
    (_hX : IsElement X) (hf : IsChoiceFunctionOn X f)
    (hTne : ∃ x, x ∈ T) (hTsub : T ⊆ X) (hTset : IsElement T) :
    ∃ y, ∃ (hy : IsElement y),
      orderedPair T y hTset hy ∈ f ∧ y ∈ T := by
  have hTneU : T ≠ emptyClass := by
    intro heq
    rcases hTne with ⟨x, hx⟩
    exact not_mem_emptyClass x (heq ▸ hx)
  have hTpow : T ∈ powerClass X := (mem_powerClass_iff' X T).mpr ⟨hTset, hTsub⟩
  have hTdom : T ∈ setChoiceDomain X := by
    refine (mem_setChoiceDomain_iff X T).mpr ⟨hTpow, ?_⟩
    intro hsing
    have : T = emptyClass ∨ T = emptyClass :=
      (mem_pairClass_iff' emptyClass emptyClass T).mp hsing |>.1
    rcases this with rfl | rfl
    · exact hTneU rfl
    · exact hTneU rfl
  rcases hf.2 hTdom with ⟨y, hy, hpair, hyT⟩
  exact ⟨y, hy, hpair, hyT⟩

theorem zermeloRemaining_subset (S p : Class) : zermeloRemaining S p ⊆ S := by
  intro x hx
  exact (mem_zermeloRemaining_iff' S p x).mp hx |>.1

/-- Sentinel value: `S` itself (a set). Used when remaining is empty.
    Membership `S ∈ S` is irrelevant — we only need a defined output. -/
noncomputable def setZermeloStepValue (S f p : Class) (hf : IsChoiceFunctionOn S f)
    (hS : IsElement S) : Class :=
  @dite _ (∃ x, x ∈ zermeloRemaining S p) (Classical.propDecidable _)
    (fun h => Classical.choose
      (setChoice_picks_from hS hf h (zermeloRemaining_subset S p)
        (isElement_zermeloRemaining (S := S) (p := p) hS)))
    (fun _ => S)

theorem isElement_setZermeloStepValue (S f p : Class) (hf : IsChoiceFunctionOn S f)
    (hS : IsElement S) : IsElement (setZermeloStepValue S f p hf hS) := by
  dsimp [setZermeloStepValue]
  by_cases h : ∃ x, x ∈ zermeloRemaining S p
  · haveI := Classical.propDecidable (∃ x, x ∈ zermeloRemaining S p)
    rw [dif_pos h]
    exact (Classical.choose_spec
      (setChoice_picks_from hS hf h (zermeloRemaining_subset S p)
        (isElement_zermeloRemaining hS))).1
  · haveI := Classical.propDecidable (∃ x, x ∈ zermeloRemaining S p)
    rw [dif_neg h]
    exact hS

def setZermeloStepFormula (S f : Class) (hf : IsChoiceFunctionOn S f)
    (hS : IsElement S) (v : Fin 1 → Class) : Prop :=
  ∃ p, ∃ (hp : IsElement p),
    ∃ (hs : IsElement (setZermeloStepValue S f p hf hS)),
      v 0 = orderedPair p (setZermeloStepValue S f p hf hS) hp hs

theorem setZermeloStepFormula_iff (S f : Class) (hf : IsChoiceFunctionOn S f)
    (hS : IsElement S) (q : Class) :
    setZermeloStepFormula S f hf hS (Fin.cases q Fin.elim0) ↔
      ∃ p, ∃ (hp : IsElement p),
        ∃ (hs : IsElement (setZermeloStepValue S f p hf hS)),
          q = orderedPair p (setZermeloStepValue S f p hf hS) hp hs := by
  simp [setZermeloStepFormula]

noncomputable def setZermeloStepGraph (S f : Class) (hf : IsChoiceFunctionOn S f)
    (hS : IsElement S) : Class :=
  Classical.choose
    (schemaOfClassComprehension (n := 0) (setZermeloStepFormula S f hf hS) Fin.elim0)

theorem mem_setZermeloStepGraph_iff (S f : Class) (hf : IsChoiceFunctionOn S f)
    (hS : IsElement S) (q : Class) :
    q ∈ setZermeloStepGraph S f hf hS ↔
      setZermeloStepFormula S f hf hS (Fin.cases q Fin.elim0) ∧ IsElement q :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0) (setZermeloStepFormula S f hf hS) Fin.elim0) q

theorem mem_setZermeloStepGraph_iff' (S f : Class) (hf : IsChoiceFunctionOn S f)
    (hS : IsElement S) (q : Class) :
    q ∈ setZermeloStepGraph S f hf hS ↔
      ∃ p, ∃ (hp : IsElement p),
        ∃ (hs : IsElement (setZermeloStepValue S f p hf hS)),
          q = orderedPair p (setZermeloStepValue S f p hf hS) hp hs := by
  rw [mem_setZermeloStepGraph_iff, setZermeloStepFormula_iff]
  refine Iff.intro (fun h => h.1) (fun ⟨p, hp, hs, heq⟩ => ?_)
  subst heq
  exact ⟨⟨p, hp, hs, rfl⟩,
    isElement_orderedPair p (setZermeloStepValue S f p hf hS) hp hs⟩

theorem isFunctionFromInto_setZermeloStepGraph (S f : Class)
    (hf : IsChoiceFunctionOn S f) (hS : IsElement S) :
    IsFunctionFromInto (setZermeloStepGraph S f hf hS) universeClass universeClass := by
  refine ⟨fun q hq => ?_, fun p hp => ?_⟩
  · rcases (mem_setZermeloStepGraph_iff' S f hf hS q).mp hq with ⟨p₀, hp₀, hs, heq⟩
    subst heq
    exact ⟨p₀, setZermeloStepValue S f p₀ hf hS, hp₀, hs, rfl,
      (mem_universeClass_iff_isElement p₀).mpr hp₀,
      (mem_universeClass_iff_isElement _).mpr hs⟩
  · have hpElem : IsElement p := (mem_universeClass_iff_isElement p).mp hp
    have hs := isElement_setZermeloStepValue S f p hf hS
    refine ⟨setZermeloStepValue S f p hf hS, (mem_universeClass_iff_isElement _).mpr hs, ?_, ?_⟩
    · dsimp [memRelPair]
      exact (mem_setZermeloStepGraph_iff' S f hf hS _).mpr ⟨p, hpElem, hs, rfl⟩
    · intro y' hy' hmem'
      have hy'Elem : IsElement y' := (mem_universeClass_iff_isElement y').mp hy'
      rcases (mem_setZermeloStepGraph_iff' S f hf hS _).mp hmem' with ⟨p₀, hp₀, hs₀, heq⟩
      obtain ⟨heq_p, heq_y⟩ := (orderedPair_eq_iff hpElem hy'Elem hp₀ hs₀).mp heq
      subst heq_p
      exact heq_y

/-- Enumeration of `S` along ordinals via `f`. -/
noncomputable def setZermeloEnum (S f : Class) (hf : IsChoiceFunctionOn S f)
    (hS : IsElement S) : Class :=
  transfiniteRecUnion (setZermeloStepGraph S f hf hS)

theorem setZermeloEnum_spec (S f : Class) (hf : IsChoiceFunctionOn S f)
    (hS : IsElement S) :
    IsFunctionFrom (setZermeloEnum S f hf hS) ordinals universeClass ∧
      relationDomain (setZermeloEnum S f hf hS) = ordinals :=
  let h := transfiniteRecursion (setZermeloStepGraph S f hf hS)
    (isFunctionFromInto_setZermeloStepGraph S f hf hS)
  ⟨h.1, h.2.1⟩

/-- The remaining set after enumerating up to (not including) ordinal `α`. -/
noncomputable def setZermeloRemAt (S f : Class) (hf : IsChoiceFunctionOn S f)
    (hS : IsElement S) (α : Class) (_hα : α ∈ ordinals) : Class :=
  zermeloRemaining S
    (relRestrict (setZermeloEnum S f hf hS)
      (initialSegment (membershipRelationOn ordinals) ordinals α))

theorem set_zermelo_step_eq (S f : Class) (hf : IsChoiceFunctionOn S f)
    (hS : IsElement S) (α : Class) (hα : α ∈ ordinals) :
    ∃ y, ∃ (hy : y ∈ universeClass),
      y = setZermeloStepValue S f
        (relRestrict (setZermeloEnum S f hf hS)
          (initialSegment (membershipRelationOn ordinals) ordinals α)) hf hS ∧
      memRelPair (setZermeloEnum S f hf hS) α y
        (mem_implies_isElement α ordinals hα)
        (mem_implies_isElement y universeClass hy) := by
  have hrec :=
    (transfiniteRecursion (setZermeloStepGraph S f hf hS)
      (isFunctionFromInto_setZermeloStepGraph S f hf hS)).2.2.1 α hα
  rcases hrec with ⟨y, hy, hRel, hG, hF⟩
  have hyEq : y = setZermeloStepValue S f
      (relRestrict (setZermeloEnum S f hf hS)
        (initialSegment (membershipRelationOn ordinals) ordinals α)) hf hS := by
    simp only [setZermeloEnum, transfiniteRecUnion] at hG hRel hF ⊢
    rcases (mem_setZermeloStepGraph_iff' S f hf hS _).mp hG with ⟨p, hp, hs, heq⟩
    obtain ⟨heq_p, heq_y⟩ :=
      (orderedPair_eq_iff hRel (mem_implies_isElement y universeClass hy) hp hs).mp heq
    exact heq_p ▸ heq_y
  exact ⟨y, hy, hyEq, hF⟩

/-- Exhaustion ordinal: remaining is empty. -/
def IsSetZermeloExhausted (S f : Class) (hf : IsChoiceFunctionOn S f)
    (hS : IsElement S) (α : Class) (hα : α ∈ ordinals) : Prop :=
  ∀ x, x ∉ setZermeloRemAt S f hf hS α hα

theorem setZermeloRemAt_eq (S f : Class) (hf : IsChoiceFunctionOn S f)
    (hS : IsElement S) (α : Class) (hα : α ∈ ordinals) :
    setZermeloRemAt S f hf hS α hα =
      zermeloRemaining S (relRestrict (setZermeloEnum S f hf hS) α) := by
  simp only [setZermeloRemAt, initialSegment_membershipOn_ordinals_eq hα]

theorem set_zermelo_enum_value (S f : Class) (hf : IsChoiceFunctionOn S f)
    (hS : IsElement S) (α : Class) (hα : α ∈ ordinals) :
    functionValue (setZermeloEnum S f hf hS) α
        (mem_implies_isElement α ordinals hα)
        (setZermeloEnum_spec S f hf hS).1.2
        ((setZermeloEnum_spec S f hf hS).2.symm ▸ hα) =
      setZermeloStepValue S f
        (relRestrict (setZermeloEnum S f hf hS)
          (initialSegment (membershipRelationOn ordinals) ordinals α)) hf hS := by
  rcases set_zermelo_step_eq S f hf hS α hα with ⟨y, hy, hyEq, hpair⟩
  have hdom := (setZermeloEnum_spec S f hf hS).2
  have hfun : IsFunction (setZermeloEnum S f hf hS) := (setZermeloEnum_spec S f hf hS).1.2
  have hy' := mem_implies_isElement y universeClass hy
  exact (functionValue_eq_of_mem (setZermeloEnum S f hf hS) α y
    (mem_implies_isElement α ordinals hα) hy' hfun (hdom.symm ▸ hα) hpair).trans hyEq

theorem set_zermelo_step_mem_rem_of_nonempty (S f p : Class)
    (hf : IsChoiceFunctionOn S f) (hS : IsElement S)
    (hne : ∃ x, x ∈ zermeloRemaining S p) :
    setZermeloStepValue S f p hf hS ∈ zermeloRemaining S p := by
  dsimp [setZermeloStepValue]
  haveI := Classical.propDecidable (∃ x, x ∈ zermeloRemaining S p)
  rw [dif_pos hne]
  exact (Classical.choose_spec
    (setChoice_picks_from hS hf hne (zermeloRemaining_subset S p)
      (isElement_zermeloRemaining hS))).2.2

theorem set_zermelo_not_exhausted_iff (S f : Class) (hf : IsChoiceFunctionOn S f)
    (hS : IsElement S) (α : Class) (hα : α ∈ ordinals) :
    ¬ IsSetZermeloExhausted S f hf hS α hα ↔
      ∃ x, x ∈ setZermeloRemAt S f hf hS α hα := by
  constructor
  · intro h
    refine Classical.byContradiction fun hnone => h ?_
    intro x hx
    exact hnone ⟨x, hx⟩
  · intro ⟨x, hx⟩ hexh
    exact hexh x hx

theorem set_zermelo_enum_mem_S_of_not_exhausted (S f : Class)
    (hf : IsChoiceFunctionOn S f) (hS : IsElement S)
    (α : Class) (hα : α ∈ ordinals)
    (hnot : ¬ IsSetZermeloExhausted S f hf hS α hα) :
    functionValue (setZermeloEnum S f hf hS) α
        (mem_implies_isElement α ordinals hα)
        (setZermeloEnum_spec S f hf hS).1.2
        ((setZermeloEnum_spec S f hf hS).2.symm ▸ hα) ∈ S ∧
      functionValue (setZermeloEnum S f hf hS) α
        (mem_implies_isElement α ordinals hα)
        (setZermeloEnum_spec S f hf hS).1.2
        ((setZermeloEnum_spec S f hf hS).2.symm ▸ hα) ∉
          relationRange (relRestrict (setZermeloEnum S f hf hS) α) := by
  have hne := (set_zermelo_not_exhausted_iff S f hf hS α hα).mp hnot
  have hremEq := setZermeloRemAt_eq S f hf hS α hα
  rw [hremEq] at hne
  have hval := set_zermelo_enum_value S f hf hS α hα
  have hseg : initialSegment (membershipRelationOn ordinals) ordinals α = α :=
    initialSegment_membershipOn_ordinals_eq hα
  have hmem := set_zermelo_step_mem_rem_of_nonempty S f
    (relRestrict (setZermeloEnum S f hf hS) α) hf hS hne
  rw [← hseg] at hmem
  have hmem' : setZermeloStepValue S f
      (relRestrict (setZermeloEnum S f hf hS)
        (initialSegment (membershipRelationOn ordinals) ordinals α)) hf hS ∈
      zermeloRemaining S (relRestrict (setZermeloEnum S f hf hS) α) := by
    simpa [hseg] using hmem
  rw [hval]
  exact (mem_zermeloRemaining_iff' S (relRestrict (setZermeloEnum S f hf hS) α) _).mp hmem'

theorem set_zermelo_enum_pair_mem (S f : Class) (hf : IsChoiceFunctionOn S f)
    (hS : IsElement S) (α : Class) (hα : α ∈ ordinals) :
    orderedPair α
      (functionValue (setZermeloEnum S f hf hS) α
        (mem_implies_isElement α ordinals hα)
        (setZermeloEnum_spec S f hf hS).1.2
        ((setZermeloEnum_spec S f hf hS).2.symm ▸ hα))
      (mem_implies_isElement α ordinals hα)
      (mem_functionValue_iff (setZermeloEnum S f hf hS) α
        (mem_implies_isElement α ordinals hα)
        (setZermeloEnum_spec S f hf hS).1.2
        ((setZermeloEnum_spec S f hf hS).2.symm ▸ hα)).1 ∈
      setZermeloEnum S f hf hS :=
  (mem_functionValue_iff (setZermeloEnum S f hf hS) α
    (mem_implies_isElement α ordinals hα)
    (setZermeloEnum_spec S f hf hS).1.2
    ((setZermeloEnum_spec S f hf hS).2.symm ▸ hα)).2

/-- Restriction of the enumeration to an ordinal. -/
noncomputable def setZermeloEnumRestr (S f : Class) (hf : IsChoiceFunctionOn S f)
    (hS : IsElement S) (α : Class) : Class :=
  relRestrict (setZermeloEnum S f hf hS) α

theorem set_zermelo_enum_restr_domain (S f : Class) (hf : IsChoiceFunctionOn S f)
    (hS : IsElement S) (α : Class) (hα : α ∈ ordinals) :
    relationDomain (setZermeloEnumRestr S f hf hS α) = α :=
  relationDomain_relRestrict (setZermeloEnum_spec S f hf hS).2
    (fun β hβ => ordinals_isTransitiveClass α hα β hβ)

theorem set_zermelo_enum_restr_isFunctionFrom (S f : Class)
    (hf : IsChoiceFunctionOn S f) (hS : IsElement S)
    (α : Class) (hα : α ∈ ordinals) :
    IsFunctionFrom (setZermeloEnumRestr S f hf hS α) α
      (relationImage (setZermeloEnum S f hf hS) α) :=
  isFunctionFrom_relRestrict (setZermeloEnum_spec S f hf hS).1
    (fun β hβ => ordinals_isTransitiveClass α hα β hβ)
    (setZermeloEnum_spec S f hf hS).2

private theorem mem_ordinals_of_mem_ordinal (α β : Class)
    (hα : α ∈ ordinals) (hβα : β ∈ α) : β ∈ ordinals :=
  ordinals_isTransitiveClass α hα β hβα

theorem set_zermelo_enum_inj_before_exhausted (S f : Class)
    (hf : IsChoiceFunctionOn S f) (hS : IsElement S)
    (α : Class) (hα : α ∈ ordinals)
    (hleast : ∀ β (_hβ : β ∈ α),
      ¬ IsSetZermeloExhausted S f hf hS β (mem_ordinals_of_mem_ordinal α β hα _hβ)) :
    IsInjective (setZermeloEnumRestr S f hf hS α) := by
  intro β₁ β₂ y hβ₁ hβ₂ hy hmem₁ hmem₂
  have hβ₁α : β₁ ∈ α := (mem_relRestrict_iff' (setZermeloEnum S f hf hS) α hβ₁ hy).mp hmem₁ |>.2
  have hβ₂α : β₂ ∈ α := (mem_relRestrict_iff' (setZermeloEnum S f hf hS) α hβ₂ hy).mp hmem₂ |>.2
  have hpair₁ : orderedPair β₁ y hβ₁ hy ∈ setZermeloEnum S f hf hS :=
    (mem_relRestrict_iff' (setZermeloEnum S f hf hS) α hβ₁ hy).mp hmem₁ |>.1
  have hpair₂ : orderedPair β₂ y hβ₂ hy ∈ setZermeloEnum S f hf hS :=
    (mem_relRestrict_iff' (setZermeloEnum S f hf hS) α hβ₂ hy).mp hmem₂ |>.1
  refine Classical.byContradiction fun hne => ?_
  have hβ₁Ord : β₁ ∈ ordinals := mem_ordinals_of_mem_ordinal α β₁ hα hβ₁α
  have hβ₂Ord : β₂ ∈ ordinals := mem_ordinals_of_mem_ordinal α β₂ hα hβ₂α
  rcases ordinals_are_comparable β₁ ((mem_ordinals_iff' β₁).mp hβ₁Ord)
      β₂ ((mem_ordinals_iff' β₂).mp hβ₂Ord) with h12 | heq | h21
  · have hnot₂ := hleast β₂ hβ₂α
    have hmemS := set_zermelo_enum_mem_S_of_not_exhausted S f hf hS β₂ hβ₂Ord hnot₂
    have hyEq₂ : y = functionValue (setZermeloEnum S f hf hS) β₂ hβ₂
        (setZermeloEnum_spec S f hf hS).1.2
        ((setZermeloEnum_spec S f hf hS).2.symm ▸ hβ₂Ord) :=
      (functionValue_eq_of_mem (setZermeloEnum S f hf hS) β₂ y hβ₂ hy
        (setZermeloEnum_spec S f hf hS).1.2
        ((setZermeloEnum_spec S f hf hS).2.symm ▸ hβ₂Ord) hpair₂).symm
    have hyRan : y ∈ relationRange (relRestrict (setZermeloEnum S f hf hS) β₂) := by
      refine (mem_relationRange_iff' (relRestrict (setZermeloEnum S f hf hS) β₂) y).mpr
        ⟨β₁, hβ₁, hy, ?_⟩
      exact (mem_relRestrict_iff' (setZermeloEnum S f hf hS) β₂ hβ₁ hy).mpr ⟨hpair₁, h12⟩
    exact hmemS.2 (hyEq₂ ▸ hyRan)
  · exact hne heq
  · have hnot₁ := hleast β₁ hβ₁α
    have hmemS := set_zermelo_enum_mem_S_of_not_exhausted S f hf hS β₁ hβ₁Ord hnot₁
    have hyEq₁ : y = functionValue (setZermeloEnum S f hf hS) β₁ hβ₁
        (setZermeloEnum_spec S f hf hS).1.2
        ((setZermeloEnum_spec S f hf hS).2.symm ▸ hβ₁Ord) :=
      (functionValue_eq_of_mem (setZermeloEnum S f hf hS) β₁ y hβ₁ hy
        (setZermeloEnum_spec S f hf hS).1.2
        ((setZermeloEnum_spec S f hf hS).2.symm ▸ hβ₁Ord) hpair₁).symm
    have hyRan : y ∈ relationRange (relRestrict (setZermeloEnum S f hf hS) β₁) := by
      refine (mem_relationRange_iff' (relRestrict (setZermeloEnum S f hf hS) β₁) y).mpr
        ⟨β₂, hβ₂, hy, ?_⟩
      exact (mem_relRestrict_iff' (setZermeloEnum S f hf hS) β₁ hβ₂ hy).mpr ⟨hpair₂, h21⟩
    exact hmemS.2 (hyEq₁ ▸ hyRan)

/-- Class of exhausted ordinals that lie in `hartogs(S)`. -/
def setExhaustedInHartogsFormula (S f : Class) (hf : IsChoiceFunctionOn S f)
    (hS : IsElement S) (v : Fin 1 → Class) : Prop :=
  ∃ (hα : v 0 ∈ ordinals),
    v 0 ∈ hartogs S ∧ IsSetZermeloExhausted S f hf hS (v 0) hα

theorem setExhaustedInHartogsFormula_iff (S f : Class) (hf : IsChoiceFunctionOn S f)
    (hS : IsElement S) (α : Class) :
    setExhaustedInHartogsFormula S f hf hS (Fin.cases α Fin.elim0) ↔
      ∃ (hα : α ∈ ordinals),
        α ∈ hartogs S ∧ IsSetZermeloExhausted S f hf hS α hα := by
  simp [setExhaustedInHartogsFormula]

noncomputable def setExhaustedInHartogs (S f : Class) (hf : IsChoiceFunctionOn S f)
    (hS : IsElement S) : Class :=
  Classical.choose
    (schemaOfClassComprehension (n := 0) (setExhaustedInHartogsFormula S f hf hS) Fin.elim0)

theorem mem_setExhaustedInHartogs_iff (S f : Class) (hf : IsChoiceFunctionOn S f)
    (hS : IsElement S) (α : Class) :
    α ∈ setExhaustedInHartogs S f hf hS ↔
      setExhaustedInHartogsFormula S f hf hS (Fin.cases α Fin.elim0) ∧ IsElement α :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0) (setExhaustedInHartogsFormula S f hf hS) Fin.elim0) α

theorem mem_setExhaustedInHartogs_iff' (S f : Class) (hf : IsChoiceFunctionOn S f)
    (hS : IsElement S) (α : Class) :
    α ∈ setExhaustedInHartogs S f hf hS ↔
      ∃ (hα : α ∈ ordinals),
        α ∈ hartogs S ∧ IsSetZermeloExhausted S f hf hS α hα := by
  rw [mem_setExhaustedInHartogs_iff, setExhaustedInHartogsFormula_iff]
  refine Iff.intro (fun h => h.1) (fun ⟨hα, hH, hexh⟩ =>
    ⟨⟨hα, hH, hexh⟩, mem_implies_isElement α ordinals hα⟩)

theorem setExhaustedInHartogs_subset_ordinals (S f : Class)
    (hf : IsChoiceFunctionOn S f) (hS : IsElement S) :
    setExhaustedInHartogs S f hf hS ⊆ ordinals := by
  intro α hα
  rcases (mem_setExhaustedInHartogs_iff' S f hf hS α).mp hα with ⟨hOrd, _, _⟩
  exact hOrd

theorem set_zermelo_enum_restr_to_S (S f : Class) (hf : IsChoiceFunctionOn S f)
    (hS : IsElement S) (α : Class) (hα : α ∈ ordinals)
    (hleast : ∀ β (_hβ : β ∈ α),
      ¬ IsSetZermeloExhausted S f hf hS β (mem_ordinals_of_mem_ordinal α β hα _hβ)) :
    IsFunctionFrom (setZermeloEnumRestr S f hf hS α) α S := by
  refine ⟨fun p hp => ?_, (set_zermelo_enum_restr_isFunctionFrom S f hf hS α hα).2,
    set_zermelo_enum_restr_domain S f hf hS α hα⟩
  rcases (mem_relRestrict_iff (setZermeloEnum S f hf hS) α p).mp hp with ⟨hform, _⟩
  rcases hform with ⟨β, y, hβ, hy, rfl, hpair, hβα⟩
  have hβOrd : β ∈ ordinals := mem_ordinals_of_mem_ordinal α β hα hβα
  have hnot := hleast β hβα
  have hyEq : y = functionValue (setZermeloEnum S f hf hS) β hβ
      (setZermeloEnum_spec S f hf hS).1.2
      ((setZermeloEnum_spec S f hf hS).2.symm ▸ hβOrd) :=
    (functionValue_eq_of_mem (setZermeloEnum S f hf hS) β y hβ hy
      (setZermeloEnum_spec S f hf hS).1.2
      ((setZermeloEnum_spec S f hf hS).2.symm ▸ hβOrd) hpair).symm
  have hyS := (set_zermelo_enum_mem_S_of_not_exhausted S f hf hS β hβOrd hnot).1
  exact (mem_cartesianProduct_iff' α S _).mpr
    ⟨β, y, hβ, hy, rfl, hβα, hyEq ▸ hyS⟩

theorem set_zermelo_exhausted_surjective (S f : Class)
    (hf : IsChoiceFunctionOn S f) (hS : IsElement S)
    (α : Class) (hα : α ∈ ordinals)
    (hexh : IsSetZermeloExhausted S f hf hS α hα) :
    S ⊆ relationRange (setZermeloEnumRestr S f hf hS α) := by
  intro x hxS
  have hrem := setZermeloRemAt_eq S f hf hS α hα
  have hxRem : x ∉ zermeloRemaining S (setZermeloEnumRestr S f hf hS α) := by
    have : x ∉ setZermeloRemAt S f hf hS α hα := hexh x
    simpa [hrem, setZermeloEnumRestr] using this
  have hxRan : ¬ (x ∈ S ∧ x ∉ relationRange (setZermeloEnumRestr S f hf hS α)) := by
    intro h
    exact hxRem ((mem_zermeloRemaining_iff' S (setZermeloEnumRestr S f hf hS α) x).mpr h)
  exact Classical.not_not.mp (fun hxNotRan => hxRan ⟨hxS, hxNotRan⟩)

theorem exists_set_exhausted_in_hartogs (S f : Class)
    (hf : IsChoiceFunctionOn S f) (hS : IsElement S) :
    ∃ α, α ∈ setExhaustedInHartogs S f hf hS := by
  refine Classical.byContradiction fun hnone => ?_
  have hnone' : ∀ α, α ∉ setExhaustedInHartogs S f hf hS :=
    fun α hα => hnone ⟨α, hα⟩
  have hHOrd := hartogs_isOrdinal hS
  have hHmem : hartogs S ∈ ordinals := (mem_ordinals_iff' (hartogs S)).mpr hHOrd
  have hnotExh : ∀ β (_hβ : β ∈ hartogs S),
      ¬ IsSetZermeloExhausted S f hf hS β ((mem_hartogs_iff' S β).mp _hβ |>.1) := by
    intro β hβH hexh
    have hβOrd := (mem_hartogs_iff' S β).mp hβH |>.1
    exact hnone' β ((mem_setExhaustedInHartogs_iff' S f hf hS β).mpr
      ⟨hβOrd, hβH, hexh⟩)
  have hinj : IsInjective (setZermeloEnumRestr S f hf hS (hartogs S)) :=
    set_zermelo_enum_inj_before_exhausted S f hf hS (hartogs S) hHmem
      (fun β hβH => hnotExh β hβH)
  have hfun : IsFunctionFrom (setZermeloEnumRestr S f hf hS (hartogs S))
      (hartogs S) S :=
    set_zermelo_enum_restr_to_S S f hf hS (hartogs S) hHmem
      (fun β hβH => hnotExh β hβH)
  have hemb : embedsInto (hartogs S) S :=
    ⟨setZermeloEnumRestr S f hf hS (hartogs S), hfun, hinj⟩
  exact hartogs_not_embeds_into_self hS hemb

theorem set_zermelo_range_eq_S (S f : Class) (hf : IsChoiceFunctionOn S f)
    (hS : IsElement S) (α : Class) (hα : α ∈ ordinals)
    (hexh : IsSetZermeloExhausted S f hf hS α hα)
    (hleast : ∀ β (_hβ : β ∈ α),
      ¬ IsSetZermeloExhausted S f hf hS β (mem_ordinals_of_mem_ordinal α β hα _hβ)) :
    relationRange (setZermeloEnumRestr S f hf hS α) = S := by
  apply extensionality
  intro x
  constructor
  · intro hx
    have hfun := set_zermelo_enum_restr_to_S S f hf hS α hα hleast
    rcases (mem_relationRange_iff' (setZermeloEnumRestr S f hf hS α) x).mp hx with
      ⟨β, hβ, hx', hpair⟩
    rcases (mem_cartesianProduct_iff' α S _).mp (hfun.1 hpair) with
      ⟨β', x', hβ', hx'', heq, _, hxS⟩
    obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hβ hx' hβ' hx'').mp heq
    exact hxS
  · exact set_zermelo_exhausted_surjective S f hf hS α hα hexh x

theorem set_choice_well_order_of_set {S f : Class}
    (hS : IsElement S) (hf : IsChoiceFunctionOn S f) :
    ∃ R, IsWellOrderingOn R S := by
  rcases exists_set_exhausted_in_hartogs S f hf hS with ⟨α₀, hα₀⟩
  have hsub := setExhaustedInHartogs_subset_ordinals S f hf hS
  rcases ordinals_class_wellFounded hsub ⟨α₀, hα₀⟩ with ⟨α, hαExh, hmin⟩
  rcases (mem_setExhaustedInHartogs_iff' S f hf hS α).mp hαExh with ⟨hαOrd, hαH, hexh⟩
  have hαIsOrd : IsOrdinal α := (mem_ordinals_iff' α).mp hαOrd
  have hleast : ∀ β (_hβ : β ∈ α),
      ¬ IsSetZermeloExhausted S f hf hS β (mem_ordinals_of_mem_ordinal α β hαOrd _hβ) := by
    intro β hβα hexhβ
    have hβOrd := mem_ordinals_of_mem_ordinal α β hαOrd hβα
    -- β ∈ α and α is least exhausted in hartogs; show β ∈ hartogs and exhausted ⇒ contradiction
    have hβH : β ∈ hartogs S := by
      -- hartogs is transitive
      exact hartogs_isTransitive S α hαH β hβα
    have hβExhMem : β ∈ setExhaustedInHartogs S f hf hS :=
      (mem_setExhaustedInHartogs_iff' S f hf hS β).mpr ⟨hβOrd, hβH, hexhβ⟩
    rcases hmin hβExhMem with hαβ | heq
    · exact not_mem_of_mem_isOrdinal hαIsOrd hβα hαβ
    · exact not_mem_self_of_isOrdinal hαIsOrd (heq ▸ hβα)
  have hinj := set_zermelo_enum_inj_before_exhausted S f hf hS α hαOrd hleast
  have hfun := set_zermelo_enum_restr_to_S S f hf hS α hαOrd hleast
  have hdom := set_zermelo_enum_restr_domain S f hf hS α hαOrd
  have hranEq := set_zermelo_range_eq_S S f hf hS α hαOrd hexh hleast
  have hWO := isWellOrderingOn_inducedWellOrder hαIsOrd hfun hinj hdom
  refine ⟨inducedWellOrder (setZermeloEnumRestr S f hf hS α), ?_⟩
  -- transport field from relationRange to S
  simpa [hranEq] using hWO


theorem well_orderability_iff_set_choice {X : Class} (hX : IsElement X) :
    (∃ R, IsWellOrderingOn R X) ↔ (∃ f, IsChoiceFunctionOn X f) := by
  constructor
  · intro ⟨R, hR⟩
    exact well_orderability_implies_set_choice hX hR
  · intro ⟨f, hf⟩
    exact set_choice_well_order_of_set hX hf

end MkLib
