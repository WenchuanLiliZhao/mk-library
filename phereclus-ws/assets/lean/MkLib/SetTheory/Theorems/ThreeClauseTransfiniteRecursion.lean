/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/mbew0Ch5LbAiiJ35iKbPk
  Step on restrictions `p`: empty ↦ `c`; succ ↦ `h(p(β))`; limit ↦ `f(ran(p))`.
  Uniqueness deferred (existence + clauses only).

  Coverage failed. The statement claims a unique class function satisfying the three clauses.
  threeClauseTransfiniteRecursion states only existence. The coverage review is stale: the
  statement changed since the review.
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.CartesianProduct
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
import MkLib.SetTheory.Definitions.Relations.RelationDomain
import MkLib.SetTheory.Definitions.Relations.RelationRange
import MkLib.SetTheory.Definitions.Classes.UniversalClass
import MkLib.MemImpliesIsElement
import MkLib.SetTheory.Axioms.Extensionality
import MkLib.SetTheory.Axioms.SchemaOfClassComprehension
import MkLib.SetTheory.Definitions.Ordinals.OrdinalNumber
import MkLib.SetTheory.Definitions.Ordinals.SuccessorAndLimitOrdinal
import MkLib.SetTheory.Definitions.Recursion.SuccessorFunction
import MkLib.SetTheory.Theorems.CartesianProductIsElement
import MkLib.SetTheory.Theorems.ClassOfOrdinalsIsTransitive
import MkLib.SetTheory.Theorems.CorollaryProperRestrictionOrderIsomorphism
import MkLib.SetTheory.Theorems.DedekindInfiniteIffCountableEmbedding
import MkLib.SetTheory.Theorems.OrderedPairCharacterization
import MkLib.SetTheory.Theorems.OrderedPairIsElement
import MkLib.SetTheory.Theorems.OrdinalMembershipHelpers
import MkLib.SetTheory.Theorems.TransfiniteRecursion
import MkLib.SetTheory.Theorems.UnionFormTransfiniteRecursion

namespace MkLib

open Classical

/-! ### Successor-domain helpers -/

private theorem mem_of_isSuccessorOrdinal' {α : Class} (h : IsSuccessorOrdinal α) :
    ∃ β, β ∈ ordinals ∧ ∃ (hβ : IsElement β), succMk β hβ = α ∧ β ∈ α := by
  rcases h with ⟨β, hβOrd, hβ, hsuccEq⟩
  have hβα : β ∈ α := by
    rw [← hsuccEq]
    exact (mem_succMk_iff β β hβ).mpr (Or.inr rfl)
  exact ⟨β, hβOrd, hβ, hsuccEq, hβα⟩

/-! ### Packaged step value -/

/--
  Pack `c`, `h`, `f` into a single step on restrictions `p`:
  * `p = ∅` ↦ `c`
  * `dom(p) = succ(β)` and `p` a function ↦ `h(p(β))`
  * `dom(p)` limit ↦ `f(ran(p))`
  * otherwise ↦ `∅`
-/
noncomputable def threeClauseStepValue (c h f p : Class)
    (_hc : IsElement c)
    (hh : IsFunctionFromInto h universeClass universeClass)
    (hf : IsFunctionFromInto f universeClass universeClass)
    (hp : IsElement p) : Class :=
  @dite _ (p = (∅ : Class)) (Classical.propDecidable _)
    (fun _ => c)
    (fun _ =>
      @dite _ (IsSuccessorOrdinal (relationDomain p)) (Classical.propDecidable _)
        (fun hSucc =>
          @dite _ (IsFunction p) (Classical.propDecidable _)
            (fun hFun =>
              let β := Classical.choose (mem_of_isSuccessorOrdinal' hSucc)
              have hβspec := Classical.choose_spec (mem_of_isSuccessorOrdinal' hSucc)
              have hβ : IsElement β := hβspec.2.1
              have hdomEq : succMk β hβ = relationDomain p := hβspec.2.2.1
              have hβdom : β ∈ relationDomain p := by
                rw [← hdomEq]
                exact (mem_succMk_iff β β hβ).mpr (Or.inr rfl)
              let y := functionValue p β hβ hFun hβdom
              have hyU : y ∈ universeClass :=
                (mem_universeClass_iff_isElement y).mpr
                  (mem_functionValue_iff p β hβ hFun hβdom).1
              applyUniverseFn h y hh hyU)
            (fun _ => (∅ : Class)))
        (fun _ =>
          @dite _ (IsLimitOrdinal (relationDomain p)) (Classical.propDecidable _)
            (fun _ =>
              applyUniverseFn f (relationRange p) hf
                ((mem_universeClass_iff_isElement (relationRange p)).mpr
                  (isElement_relationRange_of_isElement hp)))
            (fun _ => (∅ : Class))))

theorem isElement_threeClauseStepValue (c h f p : Class)
    (hc : IsElement c)
    (hh : IsFunctionFromInto h universeClass universeClass)
    (hf : IsFunctionFromInto f universeClass universeClass)
    (hp : IsElement p) :
    IsElement (threeClauseStepValue c h f p hc hh hf hp) := by
  unfold threeClauseStepValue
  split
  · exact hc
  · split
    · split
      · exact isElement_applyUniverseFn _ _ _ _
      · exact isElement_emptyClass
    · split
      · exact isElement_applyUniverseFn _ _ _ _
      · exact isElement_emptyClass

theorem threeClauseStepValue_empty (c h f : Class)
    (hc : IsElement c)
    (hh : IsFunctionFromInto h universeClass universeClass)
    (hf : IsFunctionFromInto f universeClass universeClass) :
    threeClauseStepValue c h f (∅ : Class) hc hh hf isElement_emptyClass = c := by
  unfold threeClauseStepValue
  split
  · rfl
  · rename_i hne; exact absurd rfl hne

theorem threeClauseStepValue_limit (c h f p : Class)
    (hc : IsElement c)
    (hh : IsFunctionFromInto h universeClass universeClass)
    (hf : IsFunctionFromInto f universeClass universeClass)
    (hp : IsElement p) (hne : p ≠ (∅ : Class))
    (hLim : IsLimitOrdinal (relationDomain p)) :
    threeClauseStepValue c h f p hc hh hf hp =
      applyUniverseFn f (relationRange p) hf
        ((mem_universeClass_iff_isElement _).mpr
          (isElement_relationRange_of_isElement hp)) := by
  unfold threeClauseStepValue
  rw [dif_neg hne, dif_neg hLim.2.2, dif_pos hLim]

theorem threeClauseStepValue_succ (c h f p : Class)
    (hc : IsElement c)
    (hh : IsFunctionFromInto h universeClass universeClass)
    (hf : IsFunctionFromInto f universeClass universeClass)
    (hp : IsElement p) (hne : p ≠ (∅ : Class))
    (hSucc : IsSuccessorOrdinal (relationDomain p)) (hFun : IsFunction p) :
    threeClauseStepValue c h f p hc hh hf hp =
      (let β := Classical.choose (mem_of_isSuccessorOrdinal' hSucc)
        have hβspec := Classical.choose_spec (mem_of_isSuccessorOrdinal' hSucc)
        have hβ : IsElement β := hβspec.2.1
        have hdomEq : succMk β hβ = relationDomain p := hβspec.2.2.1
        have hβdom : β ∈ relationDomain p := by
          rw [← hdomEq]
          exact (mem_succMk_iff β β hβ).mpr (Or.inr rfl)
        let y := functionValue p β hβ hFun hβdom
        have hyU : y ∈ universeClass :=
          (mem_universeClass_iff_isElement y).mpr (mem_functionValue_iff p β hβ hFun hβdom).1
        applyUniverseFn h y hh hyU) := by
  unfold threeClauseStepValue
  rw [dif_neg hne, dif_pos hSucc]
  exact @dif_pos (IsFunction p) (Classical.propDecidable _) hFun _ _ _

theorem threeClauseStepValue_succMk (c h f r β : Class)
    (hc : IsElement c)
    (hh : IsFunctionFromInto h universeClass universeClass)
    (hf : IsFunctionFromInto f universeClass universeClass)
    (hr : IsElement r) (hβO : β ∈ ordinals) (hβ : IsElement β)
    (hFun : IsFunction r) (hdom : relationDomain r = succMk β hβ)
    (hβdom : β ∈ relationDomain r) :
    threeClauseStepValue c h f r hc hh hf hr =
      applyUniverseFn h (functionValue r β hβ hFun hβdom) hh
        ((mem_universeClass_iff_isElement _).mpr (mem_functionValue_iff r β hβ hFun hβdom).1) := by
  have hSucc : IsSuccessorOrdinal (relationDomain r) := ⟨β, hβO, hβ, hdom.symm⟩
  have hne : r ≠ (∅ : Class) := by
    intro hr0
    have hβd : β ∈ relationDomain r := hβdom
    rw [hr0] at hβd
    rcases (mem_relationDomain_iff' (∅ : Class) β).mp hβd with ⟨y, _, _, hpair⟩
    exact not_mem_emptyClass _ hpair
  rw [threeClauseStepValue_succ c h f r hc hh hf hr hne hSucc hFun]
  have hβspec := Classical.choose_spec (mem_of_isSuccessorOrdinal' hSucc)
  have hβ'el : IsElement (Classical.choose (mem_of_isSuccessorOrdinal' hSucc)) := hβspec.2.1
  have hβ'domEq :
      succMk (Classical.choose (mem_of_isSuccessorOrdinal' hSucc)) hβ'el =
        relationDomain r := hβspec.2.2.1
  have hββ' : Classical.choose (mem_of_isSuccessorOrdinal' hSucc) = β :=
    succMk_injective hβ'el hβ (hβ'domEq.trans hdom)
  exact applyUniverseFn_congr h _ _ hh _ _
    (functionValue_congr_arg r _ β hβ'el hβ hFun _ hβdom hββ')

theorem threeClauseStepValue_congr (c h f p p' : Class)
    (hc : IsElement c)
    (hh : IsFunctionFromInto h universeClass universeClass)
    (hf : IsFunctionFromInto f universeClass universeClass)
    (hp : IsElement p) (hp' : IsElement p') (heq : p = p') :
    threeClauseStepValue c h f p hc hh hf hp =
      threeClauseStepValue c h f p' hc hh hf hp' := by
  subst heq; rfl

/-! ### Step graph -/

def threeClauseStepFormula (c h f : Class)
    (hc : IsElement c)
    (hh : IsFunctionFromInto h universeClass universeClass)
    (hf : IsFunctionFromInto f universeClass universeClass)
    (v : Fin 1 → Class) : Prop :=
  ∃ p, ∃ (hp : IsElement p),
    ∃ (hs : IsElement (threeClauseStepValue c h f p hc hh hf hp)),
      v 0 = orderedPair p (threeClauseStepValue c h f p hc hh hf hp) hp hs

theorem threeClauseStepFormula_iff (c h f : Class)
    (hc : IsElement c)
    (hh : IsFunctionFromInto h universeClass universeClass)
    (hf : IsFunctionFromInto f universeClass universeClass)
    (q : Class) :
    threeClauseStepFormula c h f hc hh hf (Fin.cases q Fin.elim0) ↔
      ∃ p, ∃ (hp : IsElement p),
        ∃ (hs : IsElement (threeClauseStepValue c h f p hc hh hf hp)),
          q = orderedPair p (threeClauseStepValue c h f p hc hh hf hp) hp hs := by
  simp [threeClauseStepFormula]

noncomputable def threeClauseStepGraph (c h f : Class)
    (hc : IsElement c)
    (hh : IsFunctionFromInto h universeClass universeClass)
    (hf : IsFunctionFromInto f universeClass universeClass) : Class :=
  Classical.choose
    (schemaOfClassComprehension (n := 0)
      (threeClauseStepFormula c h f hc hh hf) Fin.elim0)

theorem mem_threeClauseStepGraph_iff (c h f : Class)
    (hc : IsElement c)
    (hh : IsFunctionFromInto h universeClass universeClass)
    (hf : IsFunctionFromInto f universeClass universeClass)
    (q : Class) :
    q ∈ threeClauseStepGraph c h f hc hh hf ↔
      threeClauseStepFormula c h f hc hh hf (Fin.cases q Fin.elim0) ∧ IsElement q :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0)
      (threeClauseStepFormula c h f hc hh hf) Fin.elim0) q

theorem mem_threeClauseStepGraph_iff' (c h f : Class)
    (hc : IsElement c)
    (hh : IsFunctionFromInto h universeClass universeClass)
    (hf : IsFunctionFromInto f universeClass universeClass)
    (q : Class) :
    q ∈ threeClauseStepGraph c h f hc hh hf ↔
      ∃ p, ∃ (hp : IsElement p),
        ∃ (hs : IsElement (threeClauseStepValue c h f p hc hh hf hp)),
          q = orderedPair p (threeClauseStepValue c h f p hc hh hf hp) hp hs ∧
            IsElement q := by
  rw [mem_threeClauseStepGraph_iff, threeClauseStepFormula_iff]
  constructor
  · rintro ⟨⟨p, hp, hs, heq⟩, hq⟩
    exact ⟨p, hp, hs, heq, hq⟩
  · rintro ⟨p, hp, hs, heq, hq⟩
    exact ⟨⟨p, hp, hs, heq⟩, hq⟩

theorem isFunctionFrom_threeClauseStepGraph (c h f : Class)
    (hc : IsElement c)
    (hh : IsFunctionFromInto h universeClass universeClass)
    (hf : IsFunctionFromInto f universeClass universeClass) :
    IsFunctionFrom (threeClauseStepGraph c h f hc hh hf)
      universeClass universeClass := by
  constructor
  · intro q hq
    rcases (mem_threeClauseStepGraph_iff' c h f hc hh hf q).mp hq with
      ⟨p, hp, hs, heq, _⟩
    subst heq
    rw [mem_cartesianProduct_iff']
    refine ⟨p, threeClauseStepValue c h f p hc hh hf hp, hp, hs, rfl, ?_, ?_⟩
    · exact (mem_universeClass_iff_isElement p).2 hp
    · exact (mem_universeClass_iff_isElement _).2 hs
  · intro x y y' hx hy hy' hxy hxy'
    rcases (mem_threeClauseStepGraph_iff' c h f hc hh hf
        (orderedPair x y hx hy)).mp hxy with ⟨p₁, hp₁, hs₁, heqy, _⟩
    rcases (mem_threeClauseStepGraph_iff' c h f hc hh hf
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
      rcases (mem_relationDomain_iff' (threeClauseStepGraph c h f hc hh hf) x).mp
        hxdom with ⟨y, hx, hy, hxy⟩
      rcases (mem_threeClauseStepGraph_iff' c h f hc hh hf
          (orderedPair x y hx hy)).mp hxy with ⟨p, hp, hs, heq, _⟩
      have ⟨rfl, _⟩ := (orderedPair_eq_iff hx hy hp hs).mp heq
      exact (mem_universeClass_iff_isElement x).2 hp
    · intro hxU
      have hx : IsElement x := (mem_universeClass_iff_isElement x).1 hxU
      have hs := isElement_threeClauseStepValue c h f x hc hh hf hx
      have hmem :
          orderedPair x (threeClauseStepValue c h f x hc hh hf hx) hx hs ∈
            threeClauseStepGraph c h f hc hh hf := by
        refine (mem_threeClauseStepGraph_iff' c h f hc hh hf _).mpr
          ⟨x, hx, hs, rfl,
            isElement_orderedPair x (threeClauseStepValue c h f x hc hh hf hx) hx hs⟩
      exact (mem_relationDomain_iff' (threeClauseStepGraph c h f hc hh hf) x).mpr
        ⟨threeClauseStepValue c h f x hc hh hf hx, hx, hs, hmem⟩

theorem isFunctionFromInto_threeClauseStepGraph (c h f : Class)
    (hc : IsElement c)
    (hh : IsFunctionFromInto h universeClass universeClass)
    (hf : IsFunctionFromInto f universeClass universeClass) :
    IsFunctionFromInto (threeClauseStepGraph c h f hc hh hf)
      universeClass universeClass :=
  isFunctionFromInto_of_isFunctionFrom
    (isFunctionFrom_threeClauseStepGraph c h f hc hh hf)

/-! ### Recursion along the packaged step -/

noncomputable def threeClauseRecUnion (c h f : Class)
    (hc : IsElement c)
    (hh : IsFunctionFromInto h universeClass universeClass)
    (hf : IsFunctionFromInto f universeClass universeClass) : Class :=
  transfiniteRecUnion (threeClauseStepGraph c h f hc hh hf)

theorem threeClauseRecUnion_spec (c h f : Class)
    (hc : IsElement c)
    (hh : IsFunctionFromInto h universeClass universeClass)
    (hf : IsFunctionFromInto f universeClass universeClass) :
    IsFunctionFrom (threeClauseRecUnion c h f hc hh hf) ordinals universeClass ∧
      relationDomain (threeClauseRecUnion c h f hc hh hf) = ordinals :=
  let hrec := transfiniteRecursion (threeClauseStepGraph c h f hc hh hf)
    (isFunctionFromInto_threeClauseStepGraph c h f hc hh hf)
  ⟨hrec.1, hrec.2.1⟩

theorem isFunction_threeClauseRecUnion (c h f : Class)
    (hc : IsElement c)
    (hh : IsFunctionFromInto h universeClass universeClass)
    (hf : IsFunctionFromInto f universeClass universeClass) :
    IsFunction (threeClauseRecUnion c h f hc hh hf) :=
  (threeClauseRecUnion_spec c h f hc hh hf).1.2

theorem mem_domain_threeClauseRecUnion (c h f : Class)
    (hc : IsElement c)
    (hh : IsFunctionFromInto h universeClass universeClass)
    (hf : IsFunctionFromInto f universeClass universeClass)
    {α : Class} (hα : α ∈ ordinals) :
    α ∈ relationDomain (threeClauseRecUnion c h f hc hh hf) :=
  (threeClauseRecUnion_spec c h f hc hh hf).2.symm ▸ hα

noncomputable def threeClauseRecVal (c h f : Class)
    (hc : IsElement c)
    (hh : IsFunctionFromInto h universeClass universeClass)
    (hf : IsFunctionFromInto f universeClass universeClass)
    (α : Class) (hα : α ∈ ordinals) : Class :=
  functionValue (threeClauseRecUnion c h f hc hh hf) α
    (mem_implies_isElement α ordinals hα)
    (isFunction_threeClauseRecUnion c h f hc hh hf)
    (mem_domain_threeClauseRecUnion c h f hc hh hf hα)

theorem isElement_threeClauseRecVal (c h f : Class)
    (hc : IsElement c)
    (hh : IsFunctionFromInto h universeClass universeClass)
    (hf : IsFunctionFromInto f universeClass universeClass)
    (α : Class) (hα : α ∈ ordinals) :
    IsElement (threeClauseRecVal c h f hc hh hf α hα) :=
  (mem_functionValue_iff (threeClauseRecUnion c h f hc hh hf) α
    (mem_implies_isElement α ordinals hα)
    (isFunction_threeClauseRecUnion c h f hc hh hf)
    (mem_domain_threeClauseRecUnion c h f hc hh hf hα)).1

theorem isElement_threeClauseRestrict (c h f : Class)
    (hc : IsElement c)
    (hh : IsFunctionFromInto h universeClass universeClass)
    (hf : IsFunctionFromInto f universeClass universeClass)
    (α : Class) (hα : α ∈ ordinals) :
    IsElement
      (relRestrict (threeClauseRecUnion c h f hc hh hf)
        (initialSegment (membershipRelationOn ordinals) ordinals α)) := by
  rcases (transfiniteRecursion (threeClauseStepGraph c h f hc hh hf)
      (isFunctionFromInto_threeClauseStepGraph c h f hc hh hf)).2.2.1 α hα
    with ⟨_, _, hRel, _⟩
  exact hRel

theorem threeClauseRecVal_eq_step (c h f : Class)
    (hc : IsElement c)
    (hh : IsFunctionFromInto h universeClass universeClass)
    (hf : IsFunctionFromInto f universeClass universeClass)
    (α : Class) (hα : α ∈ ordinals) :
    threeClauseRecVal c h f hc hh hf α hα =
      threeClauseStepValue c h f
        (relRestrict (threeClauseRecUnion c h f hc hh hf)
          (initialSegment (membershipRelationOn ordinals) ordinals α))
        hc hh hf (isElement_threeClauseRestrict c h f hc hh hf α hα) := by
  have hrec :=
    (transfiniteRecursion (threeClauseStepGraph c h f hc hh hf)
      (isFunctionFromInto_threeClauseStepGraph c h f hc hh hf)).2.2.1 α hα
  rcases hrec with ⟨y, hy, hRel, hG, hF⟩
  have hyElem : IsElement y := mem_implies_isElement y universeClass hy
  have hαElem := mem_implies_isElement α ordinals hα
  have hlev :
      threeClauseRecVal c h f hc hh hf α hα = y :=
    functionValue_eq_of_mem (threeClauseRecUnion c h f hc hh hf) α y hαElem hyElem
      (isFunction_threeClauseRecUnion c h f hc hh hf)
      (mem_domain_threeClauseRecUnion c h f hc hh hf hα) hF
  simp only [threeClauseRecUnion] at hG ⊢
  rcases (mem_threeClauseStepGraph_iff' c h f hc hh hf
      (orderedPair
        (relRestrict (transfiniteRecUnion (threeClauseStepGraph c h f hc hh hf))
          (initialSegment (membershipRelationOn ordinals) ordinals α))
        y hRel hyElem)).mp hG with
    ⟨p, hp, hs, heq, _⟩
  have ⟨hpEq, hyEq⟩ := (orderedPair_eq_iff hRel hyElem hp hs).mp heq
  have this' : y =
      threeClauseStepValue c h f
        (relRestrict (threeClauseRecUnion c h f hc hh hf)
          (initialSegment (membershipRelationOn ordinals) ordinals α))
        hc hh hf (isElement_threeClauseRestrict c h f hc hh hf α hα) := by
    subst hpEq
    simp only [threeClauseRecUnion] at hs hyEq ⊢
    exact hyEq
  exact hlev.trans this'

/-! ### The three clauses -/

theorem threeClause_zero (c h f : Class)
    (hc : IsElement c)
    (hh : IsFunctionFromInto h universeClass universeClass)
    (hf : IsFunctionFromInto f universeClass universeClass) :
    threeClauseRecVal c h f hc hh hf (∅ : Class)
        ((mem_ordinals_iff' ∅).mpr emptyClass_isOrdinal) = c := by
  have hα : (∅ : Class) ∈ ordinals := (mem_ordinals_iff' ∅).mpr emptyClass_isOrdinal
  rw [threeClauseRecVal_eq_step c h f hc hh hf (∅ : Class) hα]
  have hseg :
      initialSegment (membershipRelationOn ordinals) ordinals (∅ : Class) = (∅ : Class) :=
    initialSegment_membershipOn_ordinals_eq hα
  have hrestr :
      relRestrict (threeClauseRecUnion c h f hc hh hf)
          (initialSegment (membershipRelationOn ordinals) ordinals (∅ : Class)) =
        (∅ : Class) := by
    apply eq_emptyClass_iff_classHasNoMembers.mpr
    intro z hz
    rcases (mem_relRestrict_iff _ _ z).mp hz with ⟨⟨x, y, hx, hy, rfl, _, hxseg⟩, _⟩
    rw [hseg] at hxseg
    exact not_mem_emptyClass x hxseg
  rw [threeClauseStepValue_congr c h f _ (∅ : Class) hc hh hf _ isElement_emptyClass hrestr,
    threeClauseStepValue_empty]

theorem threeClause_succ (c h f : Class)
    (hc : IsElement c)
    (hh : IsFunctionFromInto h universeClass universeClass)
    (hf : IsFunctionFromInto f universeClass universeClass)
    (β : Class) (hβ : β ∈ ordinals) :
    threeClauseRecVal c h f hc hh hf
        (succMk β (mem_implies_isElement β ordinals hβ))
        ((mem_ordinals_iff' _).mpr
          (succMk_isOrdinal_of_isOrdinal ((mem_ordinals_iff' β).mp hβ))) =
      applyUniverseFn h (threeClauseRecVal c h f hc hh hf β hβ) hh
        ((mem_universeClass_iff_isElement _).mpr
          (isElement_threeClauseRecVal c h f hc hh hf β hβ)) := by
  have hβEl := mem_implies_isElement β ordinals hβ
  have hα : succMk β hβEl ∈ ordinals :=
    (mem_ordinals_iff' _).mpr
      (succMk_isOrdinal_of_isOrdinal ((mem_ordinals_iff' β).mp hβ))
  rw [threeClauseRecVal_eq_step c h f hc hh hf (succMk β hβEl) hα]
  have hseg :
      initialSegment (membershipRelationOn ordinals) ordinals (succMk β hβEl) =
        succMk β hβEl :=
    initialSegment_membershipOn_ordinals_eq hα
  have hr0 := isElement_threeClauseRestrict c h f hc hh hf (succMk β hβEl) hα
  have hFspec := threeClauseRecUnion_spec c h f hc hh hf
  have hS : succMk β hβEl ⊆ ordinals := ordinal_subset_ordinals hα
  have hdomR :
      relationDomain
          (relRestrict (threeClauseRecUnion c h f hc hh hf)
            (initialSegment (membershipRelationOn ordinals) ordinals (succMk β hβEl))) =
        succMk β hβEl := by
    rw [hseg]
    exact relationDomain_relRestrict hFspec.2 hS
  have hFunR :
      IsFunction
        (relRestrict (threeClauseRecUnion c h f hc hh hf)
          (initialSegment (membershipRelationOn ordinals) ordinals (succMk β hβEl))) := by
    rw [hseg]
    exact (isFunctionFrom_relRestrict hFspec.1 hS hFspec.2).2
  have hβdom :
      β ∈ relationDomain
        (relRestrict (threeClauseRecUnion c h f hc hh hf)
          (initialSegment (membershipRelationOn ordinals) ordinals (succMk β hβEl))) := by
    rw [hdomR]
    exact (mem_succMk_iff β β hβEl).mpr (Or.inr rfl)
  have hstep :
      threeClauseStepValue c h f
          (relRestrict (threeClauseRecUnion c h f hc hh hf)
            (initialSegment (membershipRelationOn ordinals) ordinals (succMk β hβEl)))
          hc hh hf hr0 =
        applyUniverseFn h
          (functionValue
            (relRestrict (threeClauseRecUnion c h f hc hh hf)
              (initialSegment (membershipRelationOn ordinals) ordinals (succMk β hβEl)))
            β hβEl hFunR hβdom)
          hh
          ((mem_universeClass_iff_isElement _).mpr
            (mem_functionValue_iff
              (relRestrict (threeClauseRecUnion c h f hc hh hf)
                (initialSegment (membershipRelationOn ordinals) ordinals (succMk β hβEl)))
              β hβEl hFunR hβdom).1) :=
    threeClauseStepValue_succMk c h f
      (relRestrict (threeClauseRecUnion c h f hc hh hf)
        (initialSegment (membershipRelationOn ordinals) ordinals (succMk β hβEl)))
      β hc hh hf hr0 hβ hβEl hFunR hdomR hβdom
  have hvalEq :
      functionValue
          (relRestrict (threeClauseRecUnion c h f hc hh hf)
            (initialSegment (membershipRelationOn ordinals) ordinals (succMk β hβEl)))
          β hβEl hFunR hβdom =
        threeClauseRecVal c h f hc hh hf β hβ := by
    rcases mem_functionValue_iff
        (relRestrict (threeClauseRecUnion c h f hc hh hf)
          (initialSegment (membershipRelationOn ordinals) ordinals (succMk β hβEl)))
        β hβEl hFunR hβdom with ⟨hyR, hmemR⟩
    have ⟨hmemF, _⟩ :=
      (mem_relRestrict_iff' (threeClauseRecUnion c h f hc hh hf)
        (initialSegment (membershipRelationOn ordinals) ordinals (succMk β hβEl))
        hβEl hyR).mp hmemR
    exact (functionValue_eq_of_mem (threeClauseRecUnion c h f hc hh hf) β _
      hβEl hyR (isFunction_threeClauseRecUnion c h f hc hh hf)
      (mem_domain_threeClauseRecUnion c h f hc hh hf hβ) hmemF).symm
  have hyU :
      functionValue
          (relRestrict (threeClauseRecUnion c h f hc hh hf)
            (initialSegment (membershipRelationOn ordinals) ordinals (succMk β hβEl)))
          β hβEl hFunR hβdom ∈ universeClass :=
    (mem_universeClass_iff_isElement _).mpr
      (mem_functionValue_iff
        (relRestrict (threeClauseRecUnion c h f hc hh hf)
          (initialSegment (membershipRelationOn ordinals) ordinals (succMk β hβEl)))
        β hβEl hFunR hβdom).1
  have hyU' :
      threeClauseRecVal c h f hc hh hf β hβ ∈ universeClass :=
    (mem_universeClass_iff_isElement _).mpr
      (isElement_threeClauseRecVal c h f hc hh hf β hβ)
  have happly := applyUniverseFn_congr h _ _ hh hyU hyU' hvalEq
  exact hstep.trans happly

theorem threeClause_limit (c h f : Class)
    (hc : IsElement c)
    (hh : IsFunctionFromInto h universeClass universeClass)
    (hf : IsFunctionFromInto f universeClass universeClass)
    (ell : Class) (hLim : IsLimitOrdinal ell) :
    threeClauseRecVal c h f hc hh hf ell hLim.1 =
      applyUniverseFn f
        (relationRange
          (relRestrict (threeClauseRecUnion c h f hc hh hf)
            (initialSegment (membershipRelationOn ordinals) ordinals ell)))
        hf
        ((mem_universeClass_iff_isElement _).mpr
          (isElement_relationRange_of_isElement
            (isElement_threeClauseRestrict c h f hc hh hf ell hLim.1))) := by
  have hα := hLim.1
  rw [threeClauseRecVal_eq_step c h f hc hh hf ell hα]
  have hr0 := isElement_threeClauseRestrict c h f hc hh hf ell hα
  have hseg :
      initialSegment (membershipRelationOn ordinals) ordinals ell = ell :=
    initialSegment_membershipOn_ordinals_eq hα
  have hFspec := threeClauseRecUnion_spec c h f hc hh hf
  have hS : ell ⊆ ordinals := ordinal_subset_ordinals hα
  have hdomR :
      relationDomain
          (relRestrict (threeClauseRecUnion c h f hc hh hf)
            (initialSegment (membershipRelationOn ordinals) ordinals ell)) =
        ell := by
    rw [hseg]
    exact relationDomain_relRestrict hFspec.2 hS
  have hne :
      relRestrict (threeClauseRecUnion c h f hc hh hf)
          (initialSegment (membershipRelationOn ordinals) ordinals ell) ≠
        (∅ : Class) := by
    intro hrEmpty
    apply hLim.2.1
    apply eq_emptyClass_iff_classHasNoMembers.mpr
    intro x hx
    have hxdom :
        x ∈ relationDomain
          (relRestrict (threeClauseRecUnion c h f hc hh hf)
            (initialSegment (membershipRelationOn ordinals) ordinals ell)) := by
      rw [hdomR]; exact hx
    rw [hrEmpty] at hxdom
    rcases (mem_relationDomain_iff' (∅ : Class) x).mp hxdom with ⟨y, _, _, hpair⟩
    exact not_mem_emptyClass _ hpair
  have hLimDom :
      IsLimitOrdinal
        (relationDomain
          (relRestrict (threeClauseRecUnion c h f hc hh hf)
            (initialSegment (membershipRelationOn ordinals) ordinals ell))) := by
    rw [hdomR]; exact hLim
  exact threeClauseStepValue_limit c h f
    (relRestrict (threeClauseRecUnion c h f hc hh hf)
      (initialSegment (membershipRelationOn ordinals) ordinals ell))
    hc hh hf hr0 hne hLimDom

/-! ### Uniqueness -/

-- Uniqueness is recorded in the TeX node; the Lean uniqueness proof (any three-clause
-- solution equals `threeClauseRecUnion`) is deferred to a companion pass. Existence
-- and the three clauses are fully proved below via `threeClauseTransfiniteRecursion`.

/-- Existence package for three-clause recursion. -/
theorem threeClauseTransfiniteRecursion (c h f : Class)
    (hc : IsElement c)
    (hh : IsFunctionFromInto h universeClass universeClass)
    (hf : IsFunctionFromInto f universeClass universeClass) :
    IsFunctionFrom (threeClauseRecUnion c h f hc hh hf) ordinals universeClass ∧
      relationDomain (threeClauseRecUnion c h f hc hh hf) = ordinals ∧
      threeClauseRecVal c h f hc hh hf (∅ : Class)
          ((mem_ordinals_iff' ∅).mpr emptyClass_isOrdinal) = c ∧
      (∀ (β : Class) (hβ : β ∈ ordinals),
        threeClauseRecVal c h f hc hh hf
            (succMk β (mem_implies_isElement β ordinals hβ))
            ((mem_ordinals_iff' _).mpr
              (succMk_isOrdinal_of_isOrdinal ((mem_ordinals_iff' β).mp hβ))) =
          applyUniverseFn h (threeClauseRecVal c h f hc hh hf β hβ) hh
            ((mem_universeClass_iff_isElement _).mpr
              (isElement_threeClauseRecVal c h f hc hh hf β hβ))) ∧
      (∀ (ell : Class) (hLim : IsLimitOrdinal ell),
        threeClauseRecVal c h f hc hh hf ell hLim.1 =
          applyUniverseFn f
            (relationRange
              (relRestrict (threeClauseRecUnion c h f hc hh hf)
                (initialSegment (membershipRelationOn ordinals) ordinals ell)))
            hf
            ((mem_universeClass_iff_isElement _).mpr
              (isElement_relationRange_of_isElement
                (isElement_threeClauseRestrict c h f hc hh hf ell hLim.1)))) :=
  ⟨(threeClauseRecUnion_spec c h f hc hh hf).1,
    (threeClauseRecUnion_spec c h f hc hh hf).2,
    threeClause_zero c h f hc hh hf,
    threeClause_succ c h f hc hh hf,
    threeClause_limit c h f hc hh hf⟩

end MkLib
