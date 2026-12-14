/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/XRO-GUu5H62I2KNYooUhH
  Counterexample: $G(p)=1$ if $\mathrm{dom}(p)=1$, else $0$. The restriction-form
  solution has $F(0)=0$, $F(1)=1$, $F(\alpha)=0$ for $\alpha\geq 2$, hence cannot
  satisfy any three-clause schema (Markov failure at $h(0)$).

  Coverage failed. The main declaration negates a predicate whose definiens mentions only the
  counterexample recursion, so the failure is not stated for the restriction-form solution of
  the quantified G. The negated predicate contains only the zero and successor clauses, and
  therefore does not deny the limit clause of the three-clause equations. The coverage review is
  stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.CartesianProduct
import MkLib.SetTheory.Definitions.Classes.EmptyClass
import MkLib.SetTheory.Definitions.Functions.Function
import MkLib.SetTheory.Definitions.Functions.FunctionFrom
import MkLib.SetTheory.Definitions.Functions.FunctionFromInto
import MkLib.SetTheory.Definitions.Functions.FunctionValue
import MkLib.SetTheory.Definitions.Orderings.InitialSegment
import MkLib.SetTheory.Definitions.Relations.MembershipRelationOn
import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Definitions.Relations.RelationDomain
import MkLib.SetTheory.Definitions.Classes.UniversalClass
import MkLib.MemImpliesIsElement
import MkLib.SetTheory.Axioms.Extensionality
import MkLib.SetTheory.Axioms.SchemaOfClassComprehension
import MkLib.SetTheory.Definitions.Ordinals.OrdinalNumber
import MkLib.SetTheory.Definitions.Relations.RelationRestrictionToSubclass
import MkLib.SetTheory.Definitions.Ordinals.SuccessorAndLimitOrdinal
import MkLib.SetTheory.Definitions.Recursion.SuccessorFunction
import MkLib.SetTheory.Theorems.CartesianProductIsElement
import MkLib.SetTheory.Theorems.CorollaryProperRestrictionOrderIsomorphism
import MkLib.SetTheory.Theorems.OrderedPairCharacterization
import MkLib.SetTheory.Theorems.OrderedPairIsElement
import MkLib.SetTheory.Theorems.OrdinalMembershipHelpers
import MkLib.SetTheory.Theorems.NoOrdinalContainsItself
import MkLib.SetTheory.Theorems.TransfiniteRecursion
import MkLib.SetTheory.Theorems.UnionFormTransfiniteRecursion

namespace MkLib

open Classical

/-! ### Small ordinals $0,1,2,3$ -/

noncomputable def ordinalOne : Class :=
  succMk (∅ : Class) isElement_emptyClass

theorem isElement_ordinalOne : IsElement ordinalOne :=
  isElement_succMk (∅ : Class) isElement_emptyClass

theorem ordinalOne_isOrdinal : IsOrdinal ordinalOne :=
  succMk_isOrdinal_of_isOrdinal emptyClass_isOrdinal

theorem mem_ordinals_one : ordinalOne ∈ ordinals :=
  (mem_ordinals_iff' ordinalOne).mpr ordinalOne_isOrdinal

noncomputable def ordinalTwo : Class :=
  succMk ordinalOne isElement_ordinalOne

theorem isElement_ordinalTwo : IsElement ordinalTwo :=
  isElement_succMk ordinalOne isElement_ordinalOne

theorem ordinalTwo_isOrdinal : IsOrdinal ordinalTwo :=
  succMk_isOrdinal_of_isOrdinal ordinalOne_isOrdinal

theorem mem_ordinals_two : ordinalTwo ∈ ordinals :=
  (mem_ordinals_iff' ordinalTwo).mpr ordinalTwo_isOrdinal

noncomputable def ordinalThree : Class :=
  succMk ordinalTwo isElement_ordinalTwo

theorem isElement_ordinalThree : IsElement ordinalThree :=
  isElement_succMk ordinalTwo isElement_ordinalTwo

theorem ordinalThree_isOrdinal : IsOrdinal ordinalThree :=
  succMk_isOrdinal_of_isOrdinal ordinalTwo_isOrdinal

theorem mem_ordinals_three : ordinalThree ∈ ordinals :=
  (mem_ordinals_iff' ordinalThree).mpr ordinalThree_isOrdinal

theorem mem_ordinals_zero : (∅ : Class) ∈ ordinals :=
  (mem_ordinals_iff' ∅).mpr emptyClass_isOrdinal

theorem ordinalTwo_ne_ordinalOne : ordinalTwo ≠ ordinalOne := by
  intro h
  have h1in2 : ordinalOne ∈ ordinalTwo :=
    (mem_succMk_iff ordinalOne ordinalOne isElement_ordinalOne).mpr (Or.inr rfl)
  rw [h] at h1in2
  exact not_mem_self_of_isOrdinal ordinalOne_isOrdinal h1in2

theorem ordinalThree_ne_ordinalOne : ordinalThree ≠ ordinalOne := by
  intro heq
  have h2in3 : ordinalTwo ∈ ordinalThree :=
    (mem_succMk_iff ordinalTwo ordinalTwo isElement_ordinalTwo).mpr (Or.inr rfl)
  rw [heq] at h2in3
  have h2eq0 : ordinalTwo = (∅ : Class) := by
    rcases (mem_succMk_iff (∅ : Class) ordinalTwo isElement_emptyClass).mp h2in3 with h | h
    · exact (not_mem_emptyClass ordinalTwo h).elim
    · exact h
  have h1in2 : ordinalOne ∈ ordinalTwo :=
    (mem_succMk_iff ordinalOne ordinalOne isElement_ordinalOne).mpr (Or.inr rfl)
  rw [h2eq0] at h1in2
  exact (not_mem_emptyClass ordinalOne h1in2).elim

/-! ### Packaged step $G$ -/

/-- $G(p)=1$ if $\mathrm{dom}(p)=1$, else $0$. -/
noncomputable def sepCounterexampleStepValue (p : Class) (_hp : IsElement p) : Class :=
  @dite _ (relationDomain p = ordinalOne) (Classical.propDecidable _)
    (fun _ => ordinalOne)
    (fun _ => (∅ : Class))

theorem isElement_sepCounterexampleStepValue (p : Class) (hp : IsElement p) :
    IsElement (sepCounterexampleStepValue p hp) := by
  unfold sepCounterexampleStepValue
  split
  · exact isElement_ordinalOne
  · exact isElement_emptyClass

theorem sepCounterexampleStepValue_of_dom_one (p : Class) (hp : IsElement p)
    (hdom : relationDomain p = ordinalOne) :
    sepCounterexampleStepValue p hp = ordinalOne := by
  unfold sepCounterexampleStepValue
  rw [dif_pos hdom]

theorem sepCounterexampleStepValue_of_dom_ne_one (p : Class) (hp : IsElement p)
    (hdom : relationDomain p ≠ ordinalOne) :
    sepCounterexampleStepValue p hp = (∅ : Class) := by
  unfold sepCounterexampleStepValue
  rw [dif_neg hdom]

theorem relationDomain_emptyClass : relationDomain (∅ : Class) = (∅ : Class) := by
  apply extensionality
  intro x
  constructor
  · intro hx
    rcases (mem_relationDomain_iff' (∅ : Class) x).mp hx with ⟨y, _, _, hpair⟩
    exact (not_mem_emptyClass _ hpair).elim
  · intro hx
    exact (not_mem_emptyClass _ hx).elim

theorem sepCounterexampleStepValue_empty :
    sepCounterexampleStepValue (∅ : Class) isElement_emptyClass = (∅ : Class) := by
  apply sepCounterexampleStepValue_of_dom_ne_one
  intro hdom
  rw [relationDomain_emptyClass] at hdom
  have hIn : (∅ : Class) ∈ ordinalOne :=
    (mem_succMk_iff (∅ : Class) (∅ : Class) isElement_emptyClass).mpr (Or.inr rfl)
  rw [← hdom] at hIn
  exact not_mem_emptyClass _ hIn

theorem sepCounterexampleStepValue_congr (p p' : Class)
    (hp : IsElement p) (hp' : IsElement p') (heq : p = p') :
    sepCounterexampleStepValue p hp = sepCounterexampleStepValue p' hp' := by
  subst heq; rfl

/-! ### Step graph -/

def sepCounterexampleStepFormula (v : Fin 1 → Class) : Prop :=
  ∃ p, ∃ (hp : IsElement p),
    ∃ (hs : IsElement (sepCounterexampleStepValue p hp)),
      v 0 = orderedPair p (sepCounterexampleStepValue p hp) hp hs

theorem sepCounterexampleStepFormula_iff (q : Class) :
    sepCounterexampleStepFormula (Fin.cases q Fin.elim0) ↔
      ∃ p, ∃ (hp : IsElement p),
        ∃ (hs : IsElement (sepCounterexampleStepValue p hp)),
          q = orderedPair p (sepCounterexampleStepValue p hp) hp hs := by
  simp [sepCounterexampleStepFormula]

noncomputable def sepCounterexampleStepGraph : Class :=
  Classical.choose
    (schemaOfClassComprehension (n := 0) sepCounterexampleStepFormula Fin.elim0)

theorem mem_sepCounterexampleStepGraph_iff (q : Class) :
    q ∈ sepCounterexampleStepGraph ↔
      sepCounterexampleStepFormula (Fin.cases q Fin.elim0) ∧ IsElement q :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0) sepCounterexampleStepFormula Fin.elim0) q

theorem mem_sepCounterexampleStepGraph_iff' (q : Class) :
    q ∈ sepCounterexampleStepGraph ↔
      ∃ p, ∃ (hp : IsElement p),
        ∃ (hs : IsElement (sepCounterexampleStepValue p hp)),
          q = orderedPair p (sepCounterexampleStepValue p hp) hp hs ∧
            IsElement q := by
  rw [mem_sepCounterexampleStepGraph_iff, sepCounterexampleStepFormula_iff]
  constructor
  · rintro ⟨⟨p, hp, hs, heq⟩, hq⟩
    exact ⟨p, hp, hs, heq, hq⟩
  · rintro ⟨p, hp, hs, heq, hq⟩
    exact ⟨⟨p, hp, hs, heq⟩, hq⟩

theorem isFunctionFrom_sepCounterexampleStepGraph :
    IsFunctionFrom sepCounterexampleStepGraph universeClass universeClass := by
  constructor
  · intro q hq
    rcases (mem_sepCounterexampleStepGraph_iff' q).mp hq with ⟨p, hp, hs, heq, _⟩
    subst heq
    rw [mem_cartesianProduct_iff']
    refine ⟨p, sepCounterexampleStepValue p hp, hp, hs, rfl, ?_, ?_⟩
    · exact (mem_universeClass_iff_isElement p).2 hp
    · exact (mem_universeClass_iff_isElement _).2 hs
  · intro x y y' hx hy hy' hxy hxy'
    rcases (mem_sepCounterexampleStepGraph_iff'
        (orderedPair x y hx hy)).mp hxy with ⟨p₁, hp₁, hs₁, heqy, _⟩
    rcases (mem_sepCounterexampleStepGraph_iff'
        (orderedPair x y' hx hy')).mp hxy' with ⟨p₂, hp₂, hs₂, heqy', _⟩
    have ⟨hxeq₁, ey⟩ := orderedPair_eq_components hx hy hp₁ hs₁ heqy
    have ⟨hxeq₂, ey'⟩ := orderedPair_eq_components hx hy' hp₂ hs₂ heqy'
    rw [ey, ey']
    have hp₁₂ : p₁ = p₂ := hxeq₁.symm.trans hxeq₂
    subst hp₁₂
    rfl
  · apply extensionality
    intro x
    constructor
    · intro hxdom
      rcases (mem_relationDomain_iff' sepCounterexampleStepGraph x).mp
        hxdom with ⟨y, hx, hy, hxy⟩
      rcases (mem_sepCounterexampleStepGraph_iff'
          (orderedPair x y hx hy)).mp hxy with ⟨p, hp, hs, heq, _⟩
      have ⟨rfl, _⟩ := (orderedPair_eq_iff hx hy hp hs).mp heq
      exact (mem_universeClass_iff_isElement x).2 hp
    · intro hxU
      have hx : IsElement x := (mem_universeClass_iff_isElement x).1 hxU
      have hs := isElement_sepCounterexampleStepValue x hx
      have hmem :
          orderedPair x (sepCounterexampleStepValue x hx) hx hs ∈
            sepCounterexampleStepGraph := by
        refine (mem_sepCounterexampleStepGraph_iff' _).mpr
          ⟨x, hx, hs, rfl,
            isElement_orderedPair x (sepCounterexampleStepValue x hx) hx hs⟩
      exact (mem_relationDomain_iff' sepCounterexampleStepGraph x).mpr
        ⟨sepCounterexampleStepValue x hx, hx, hs, hmem⟩

theorem isFunctionFromInto_sepCounterexampleStepGraph :
    IsFunctionFromInto sepCounterexampleStepGraph universeClass universeClass :=
  isFunctionFromInto_of_isFunctionFrom isFunctionFrom_sepCounterexampleStepGraph

/-! ### Restriction-form solution -/

noncomputable def sepCounterexampleRecUnion : Class :=
  transfiniteRecUnion sepCounterexampleStepGraph

theorem sepCounterexampleRecUnion_spec :
    IsFunctionFrom sepCounterexampleRecUnion ordinals universeClass ∧
      relationDomain sepCounterexampleRecUnion = ordinals :=
  let h := transfiniteRecursion sepCounterexampleStepGraph
    isFunctionFromInto_sepCounterexampleStepGraph
  ⟨h.1, h.2.1⟩

theorem isFunction_sepCounterexampleRecUnion :
    IsFunction sepCounterexampleRecUnion :=
  sepCounterexampleRecUnion_spec.1.2

theorem mem_domain_sepCounterexampleRecUnion {α : Class} (hα : α ∈ ordinals) :
    α ∈ relationDomain sepCounterexampleRecUnion :=
  sepCounterexampleRecUnion_spec.2.symm ▸ hα

noncomputable def sepCounterexampleRecVal (α : Class) (hα : α ∈ ordinals) : Class :=
  functionValue sepCounterexampleRecUnion α
    (mem_implies_isElement α ordinals hα)
    isFunction_sepCounterexampleRecUnion
    (mem_domain_sepCounterexampleRecUnion hα)

theorem isElement_sepCounterexampleRestrict (α : Class) (hα : α ∈ ordinals) :
    IsElement
      (relRestrict sepCounterexampleRecUnion
        (initialSegment (membershipRelationOn ordinals) ordinals α)) := by
  rcases (transfiniteRecursion sepCounterexampleStepGraph
      isFunctionFromInto_sepCounterexampleStepGraph).2.2.1 α hα
    with ⟨_, _, hRel, _⟩
  exact hRel

theorem sepCounterexampleRecVal_eq_step (α : Class) (hα : α ∈ ordinals) :
    sepCounterexampleRecVal α hα =
      sepCounterexampleStepValue
        (relRestrict sepCounterexampleRecUnion
          (initialSegment (membershipRelationOn ordinals) ordinals α))
        (isElement_sepCounterexampleRestrict α hα) := by
  have hrec :=
    (transfiniteRecursion sepCounterexampleStepGraph
      isFunctionFromInto_sepCounterexampleStepGraph).2.2.1 α hα
  rcases hrec with ⟨y, hy, hRel, hG, hF⟩
  have hyElem : IsElement y := mem_implies_isElement y universeClass hy
  have hαElem := mem_implies_isElement α ordinals hα
  have hlev : sepCounterexampleRecVal α hα = y :=
    functionValue_eq_of_mem sepCounterexampleRecUnion α y hαElem hyElem
      isFunction_sepCounterexampleRecUnion
      (mem_domain_sepCounterexampleRecUnion hα) hF
  simp only [sepCounterexampleRecUnion] at hG ⊢
  rcases (mem_sepCounterexampleStepGraph_iff'
      (orderedPair
        (relRestrict (transfiniteRecUnion sepCounterexampleStepGraph)
          (initialSegment (membershipRelationOn ordinals) ordinals α))
        y hRel hyElem)).mp hG with
    ⟨p, hp, hs, heq, _⟩
  have ⟨hpEq, hyEq⟩ := (orderedPair_eq_iff hRel hyElem hp hs).mp heq
  have this' : y =
      sepCounterexampleStepValue
        (relRestrict sepCounterexampleRecUnion
          (initialSegment (membershipRelationOn ordinals) ordinals α))
        (isElement_sepCounterexampleRestrict α hα) := by
    subst hpEq
    simp only [sepCounterexampleRecUnion] at hs hyEq ⊢
    exact hyEq
  exact hlev.trans this'

theorem relationDomain_sepCounterexampleRestrict (α : Class) (hα : α ∈ ordinals) :
    relationDomain
        (relRestrict sepCounterexampleRecUnion
          (initialSegment (membershipRelationOn ordinals) ordinals α)) =
      α := by
  have hseg :
      initialSegment (membershipRelationOn ordinals) ordinals α = α :=
    initialSegment_membershipOn_ordinals_eq hα
  rw [hseg]
  exact relationDomain_relRestrict sepCounterexampleRecUnion_spec.2
    (ordinal_subset_ordinals hα)

/-! ### Values of $F$ at $0,1,2,3$ -/

theorem sepCounterexample_zero :
    sepCounterexampleRecVal (∅ : Class) mem_ordinals_zero = (∅ : Class) := by
  rw [sepCounterexampleRecVal_eq_step (∅ : Class) mem_ordinals_zero]
  have hseg :
      initialSegment (membershipRelationOn ordinals) ordinals (∅ : Class) =
        (∅ : Class) :=
    initialSegment_membershipOn_ordinals_eq mem_ordinals_zero
  have hrestr :
      relRestrict sepCounterexampleRecUnion
          (initialSegment (membershipRelationOn ordinals) ordinals (∅ : Class)) =
        (∅ : Class) := by
    apply eq_emptyClass_iff_classHasNoMembers.mpr
    intro z hz
    rcases (mem_relRestrict_iff _ _ z).mp hz with ⟨⟨x, y, hx, hy, rfl, _, hxseg⟩, _⟩
    rw [hseg] at hxseg
    exact not_mem_emptyClass x hxseg
  rw [sepCounterexampleStepValue_congr _ (∅ : Class) _ isElement_emptyClass hrestr,
    sepCounterexampleStepValue_empty]

theorem sepCounterexample_one :
    sepCounterexampleRecVal ordinalOne mem_ordinals_one = ordinalOne := by
  rw [sepCounterexampleRecVal_eq_step ordinalOne mem_ordinals_one]
  exact sepCounterexampleStepValue_of_dom_one _
    (isElement_sepCounterexampleRestrict ordinalOne mem_ordinals_one)
    (relationDomain_sepCounterexampleRestrict ordinalOne mem_ordinals_one)

theorem sepCounterexample_two :
    sepCounterexampleRecVal ordinalTwo mem_ordinals_two = (∅ : Class) := by
  rw [sepCounterexampleRecVal_eq_step ordinalTwo mem_ordinals_two]
  apply sepCounterexampleStepValue_of_dom_ne_one
  rw [relationDomain_sepCounterexampleRestrict ordinalTwo mem_ordinals_two]
  exact ordinalTwo_ne_ordinalOne

theorem sepCounterexample_three :
    sepCounterexampleRecVal ordinalThree mem_ordinals_three = (∅ : Class) := by
  rw [sepCounterexampleRecVal_eq_step ordinalThree mem_ordinals_three]
  apply sepCounterexampleStepValue_of_dom_ne_one
  rw [relationDomain_sepCounterexampleRestrict ordinalThree mem_ordinals_three]
  exact ordinalThree_ne_ordinalOne

theorem isElement_sepCounterexampleRecVal (α : Class) (hα : α ∈ ordinals) :
    IsElement (sepCounterexampleRecVal α hα) :=
  (mem_functionValue_iff sepCounterexampleRecUnion α
    (mem_implies_isElement α ordinals hα)
    isFunction_sepCounterexampleRecUnion
    (mem_domain_sepCounterexampleRecUnion hα)).1

/-! ### Separation -/

/--
  Zero and successor clauses on the counterexample $F$, stated with
  `sepCounterexampleRecVal` so proof arguments stay uniform.
-/
def SatisfiesThreeClauseOnSep (c h : Class)
    (hh : IsFunctionFromInto h universeClass universeClass) : Prop :=
  sepCounterexampleRecVal (∅ : Class) mem_ordinals_zero = c ∧
  (∀ (β : Class) (hβ : β ∈ ordinals),
    let hβEl := mem_implies_isElement β ordinals hβ
    let hsuccOrd : succMk β hβEl ∈ ordinals :=
      (mem_ordinals_iff' _).mpr
        (succMk_isOrdinal_of_isOrdinal ((mem_ordinals_iff' β).mp hβ))
    sepCounterexampleRecVal (succMk β hβEl) hsuccOrd =
      applyUniverseFn h (sepCounterexampleRecVal β hβ) hh
        ((mem_universeClass_iff_isElement _).mpr
          (isElement_sepCounterexampleRecVal β hβ)))

theorem not_three_clause_on_sepCounterexample :
    ¬ ∃ (c h f : Class) (_hc : IsElement c)
        (hh : IsFunctionFromInto h universeClass universeClass)
        (_hf : IsFunctionFromInto f universeClass universeClass),
      SatisfiesThreeClauseOnSep c h hh := by
  rintro ⟨c, h, f, _hc, hh, _hf, hzero, hsucc⟩
  have F0 := sepCounterexample_zero
  have F1 := sepCounterexample_one
  have F2 := sepCounterexample_two
  have F3 := sepCounterexample_three
  have h_at_0 :
      applyUniverseFn h (∅ : Class) hh
          ((mem_universeClass_iff_isElement _).mpr isElement_emptyClass) =
        ordinalOne := by
    have hstep := hsucc (∅ : Class) mem_ordinals_zero
    -- hstep: F(1) = h(F(0))
    have hstep' :
        sepCounterexampleRecVal ordinalOne mem_ordinals_one =
          applyUniverseFn h (sepCounterexampleRecVal (∅ : Class) mem_ordinals_zero) hh
            ((mem_universeClass_iff_isElement _).mpr
              (isElement_sepCounterexampleRecVal (∅ : Class) mem_ordinals_zero)) := by
      simpa using hstep
    have : ordinalOne =
        applyUniverseFn h (sepCounterexampleRecVal (∅ : Class) mem_ordinals_zero) hh
          ((mem_universeClass_iff_isElement _).mpr
            (isElement_sepCounterexampleRecVal (∅ : Class) mem_ordinals_zero)) :=
      F1.symm.trans hstep'
    exact (applyUniverseFn_congr h
        (sepCounterexampleRecVal (∅ : Class) mem_ordinals_zero) (∅ : Class) hh
        ((mem_universeClass_iff_isElement _).mpr
          (isElement_sepCounterexampleRecVal (∅ : Class) mem_ordinals_zero))
        ((mem_universeClass_iff_isElement _).mpr isElement_emptyClass) F0).symm.trans
      this.symm
  have hEq :
      sepCounterexampleRecVal ordinalThree mem_ordinals_three =
        applyUniverseFn h (sepCounterexampleRecVal ordinalTwo mem_ordinals_two) hh
          ((mem_universeClass_iff_isElement _).mpr
            (isElement_sepCounterexampleRecVal ordinalTwo mem_ordinals_two)) := by
    simpa using hsucc ordinalTwo mem_ordinals_two
  have : ordinalOne = (∅ : Class) := by
    have rhs :
        applyUniverseFn h (sepCounterexampleRecVal ordinalTwo mem_ordinals_two) hh
            ((mem_universeClass_iff_isElement _).mpr
              (isElement_sepCounterexampleRecVal ordinalTwo mem_ordinals_two)) =
          applyUniverseFn h (∅ : Class) hh
            ((mem_universeClass_iff_isElement _).mpr isElement_emptyClass) :=
      applyUniverseFn_congr h _ _ hh _ _ F2
    -- F3: F(3)=0; hEq: F(3)=h(F(2)); rhs: h(F(2))=h(0); h_at_0: h(0)=1
    -- so 0 = F(3) = h(F(2)) = h(0) = 1, hence 1 = 0
    have chain : (∅ : Class) =
        applyUniverseFn h (∅ : Class) hh
          ((mem_universeClass_iff_isElement _).mpr isElement_emptyClass) :=
      F3.symm.trans (hEq.trans rhs)
    exact h_at_0.symm.trans chain.symm
  have hIn : (∅ : Class) ∈ ordinalOne :=
    (mem_succMk_iff (∅ : Class) (∅ : Class) isElement_emptyClass).mpr (Or.inr rfl)
  rw [this] at hIn
  exact (not_mem_emptyClass _ hIn).elim

/-- Main separation theorem. -/
theorem three_clause_does_not_imply_restriction_form :
    ∃ (G : Class),
      IsFunctionFromInto G universeClass universeClass ∧
        IsFunctionFrom (transfiniteRecUnion G) ordinals universeClass ∧
          relationDomain (transfiniteRecUnion G) = ordinals ∧
          ¬ ∃ (c h f : Class) (_hc : IsElement c)
              (hh : IsFunctionFromInto h universeClass universeClass)
              (_hf : IsFunctionFromInto f universeClass universeClass),
            SatisfiesThreeClauseOnSep c h hh :=
  ⟨sepCounterexampleStepGraph,
    isFunctionFromInto_sepCounterexampleStepGraph,
    sepCounterexampleRecUnion_spec.1,
    sepCounterexampleRecUnion_spec.2,
    not_three_clause_on_sepCounterexample⟩

end MkLib
