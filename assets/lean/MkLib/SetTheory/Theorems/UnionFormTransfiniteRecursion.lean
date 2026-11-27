/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/oGAToEpO-u4Aw7CDf3Bvh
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
import MkLib.SetTheory.Definitions.PairsAndProducts.PairClass
import MkLib.SetTheory.Definitions.Relations.RelationDomain
import MkLib.SetTheory.Definitions.Relations.RelationImage
import MkLib.SetTheory.Definitions.Relations.RelationRange
import MkLib.SetTheory.Definitions.Classes.UniversalClass
import MkLib.MemImpliesIsElement
import MkLib.SetTheory.Axioms.Extensionality
import MkLib.SetTheory.Axioms.SchemaOfClassComprehension
import MkLib.SetTheory.Axioms.Union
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
import MkLib.SetTheory.Theorems.Replacement
import MkLib.SetTheory.Theorems.SubsetOfElement
import MkLib.SetTheory.Theorems.TransfiniteRecursion

namespace MkLib

open Classical

/-! ### Apply a total class function `g : V → V` at a set argument -/

noncomputable def applyUniverseFn (G x : Class)
    (hG : IsFunctionFromInto G universeClass universeClass)
    (hx : x ∈ universeClass) : Class :=
  Classical.choose (IsFunctionFromInto.obtain_pair_mem hG hx)

theorem applyUniverseFn_mem (G x : Class)
    (hG : IsFunctionFromInto G universeClass universeClass)
    (hx : x ∈ universeClass) :
    ∃ (hy : applyUniverseFn G x hG hx ∈ universeClass),
      memRelPair G x (applyUniverseFn G x hG hx)
        (mem_implies_isElement x universeClass hx)
        (mem_implies_isElement (applyUniverseFn G x hG hx) universeClass hy) := by
  obtain ⟨hy, hmem⟩ := Classical.choose_spec (IsFunctionFromInto.obtain_pair_mem hG hx)
  exact ⟨hy, hmem⟩

theorem isElement_applyUniverseFn (G x : Class)
    (hG : IsFunctionFromInto G universeClass universeClass)
    (hx : x ∈ universeClass) :
    IsElement (applyUniverseFn G x hG hx) :=
  mem_implies_isElement (applyUniverseFn G x hG hx) universeClass
    (applyUniverseFn_mem G x hG hx).1

theorem applyUniverseFn_eq_of_mem (G x y : Class)
    (hG : IsFunctionFromInto G universeClass universeClass)
    (hx : x ∈ universeClass) (hy : y ∈ universeClass)
    (hmem : memRelPair G x y (mem_implies_isElement x universeClass hx)
      (mem_implies_isElement y universeClass hy)) :
    applyUniverseFn G x hG hx = y :=
  IsFunctionFromInto.unique_output hG hx (applyUniverseFn_mem G x hG hx).1 hy
    (applyUniverseFn_mem G x hG hx).2 hmem

theorem applyUniverseFn_congr (G x x' : Class)
    (hG : IsFunctionFromInto G universeClass universeClass)
    (hx : x ∈ universeClass) (hx' : x' ∈ universeClass) (h : x = x') :
    applyUniverseFn G x hG hx = applyUniverseFn G x' hG hx' := by
  subst h; rfl

theorem functionValue_congr_arg (f x x' : Class)
    (hx : IsElement x) (hx' : IsElement x') (hf : IsFunction f)
    (hxd : x ∈ relationDomain f) (hx'd : x' ∈ relationDomain f) (h : x = x') :
    functionValue f x hx hf hxd = functionValue f x' hx' hf hx'd := by
  subst h; rfl

/-! ### Set-hood of `⋃ ran(p)` -/

theorem relationRange_subset_double_union (p : Class) :
    relationRange p ⊆ classUnion (classUnion p) := by
  intro y hy
  rcases (mem_relationRange_iff' p y).mp hy with ⟨x, hx, hyElem, hxy⟩
  have hpair : orderedPair x y hx hyElem ∈ p := hxy
  have hsing : pairClass x x ∈ orderedPair x y hx hyElem := by
    simp only [orderedPair]
    exact mem_pairClass_left (pairClass x x) (pairClass x y) (isElement_pairClass x x hx hx)
  have hdoub : pairClass x y ∈ orderedPair x y hx hyElem := by
    simp only [orderedPair]
    exact mem_pairClass_right (pairClass x x) (pairClass x y) (isElement_pairClass x y hx hyElem)
  have hyInDoub : y ∈ pairClass x y := mem_pairClass_right x y hyElem
  have hdoubInUnion : pairClass x y ∈ classUnion p :=
    (mem_classUnion_iff p (pairClass x y)).mpr ⟨orderedPair x y hx hyElem, hpair, hdoub⟩
  exact (mem_classUnion_iff (classUnion p) y).mpr ⟨pairClass x y, hdoubInUnion, hyInDoub⟩

theorem isElement_relationRange_of_isElement {p : Class} (hp : IsElement p) :
    IsElement (relationRange p) :=
  subset_of_element (isElement_classUnion (classUnion p) (isElement_classUnion p hp))
    (relationRange_subset_double_union p)

theorem isElement_classUnion_relationRange {p : Class} (hp : IsElement p) :
    IsElement (classUnion (relationRange p)) :=
  isElement_classUnion (relationRange p) (isElement_relationRange_of_isElement hp)

/-! ### Successor-domain helpers -/

private theorem mem_of_isSuccessorOrdinal' {α : Class} (h : IsSuccessorOrdinal α) :
    ∃ β, β ∈ ordinals ∧ ∃ (hβ : IsElement β), succMk β hβ = α ∧ β ∈ α := by
  rcases h with ⟨β, hβOrd, hβ, hsuccEq⟩
  have hβα : β ∈ α := by
    rw [← hsuccEq]
    exact (mem_succMk_iff β β hβ).mpr (Or.inr rfl)
  exact ⟨β, hβOrd, hβ, hsuccEq, hβα⟩

theorem ordinal_subset_ordinals {α : Class} (hα : α ∈ ordinals) : α ⊆ ordinals :=
  subset_of_mem_isTransitiveClass hα ordinals_isTransitiveClass

/-! ### Packaged union-form step value on restrictions -/

/--
  Pack total `g : V → V` into a single step on restrictions `p`:
  * `p = ∅` ↦ `∅`
  * `dom(p) = succ(β)` and `p` a function ↦ `g(p(β))`
  * `dom(p)` limit ↦ `⋃ ran(p)`
  * otherwise ↦ `∅`
-/
noncomputable def unionFormStepValue (g p : Class)
    (hg : IsFunctionFromInto g universeClass universeClass)
    (_hp : IsElement p) : Class :=
  @dite _ (p = (∅ : Class)) (Classical.propDecidable _)
    (fun _ => (∅ : Class))
    (fun _ =>
      @dite _ (IsSuccessorOrdinal (relationDomain p)) (Classical.propDecidable _)
        (fun hSucc =>
          @dite _ (IsFunction p) (Classical.propDecidable _)
            (fun hf =>
              let β := Classical.choose (mem_of_isSuccessorOrdinal' hSucc)
              have hβspec := Classical.choose_spec (mem_of_isSuccessorOrdinal' hSucc)
              have hβ : IsElement β := hβspec.2.1
              have hdomEq : succMk β hβ = relationDomain p := hβspec.2.2.1
              have hβdom : β ∈ relationDomain p := by
                rw [← hdomEq]
                exact (mem_succMk_iff β β hβ).mpr (Or.inr rfl)
              let y := functionValue p β hβ hf hβdom
              have hyU : y ∈ universeClass :=
                (mem_universeClass_iff_isElement y).mpr
                  (mem_functionValue_iff p β hβ hf hβdom).1
              applyUniverseFn g y hg hyU)
            (fun _ => (∅ : Class)))
        (fun _ =>
          @dite _ (IsLimitOrdinal (relationDomain p)) (Classical.propDecidable _)
            (fun _ => classUnion (relationRange p))
            (fun _ => (∅ : Class))))

theorem isElement_unionFormStepValue (g p : Class)
    (hg : IsFunctionFromInto g universeClass universeClass)
    (hp : IsElement p) :
    IsElement (unionFormStepValue g p hg hp) := by
  unfold unionFormStepValue
  split
  · exact isElement_emptyClass
  · split
    · split
      · exact isElement_applyUniverseFn _ _ _ _
      · exact isElement_emptyClass
    · split
      · exact isElement_classUnion_relationRange hp
      · exact isElement_emptyClass

theorem unionFormStepValue_empty (g : Class)
    (hg : IsFunctionFromInto g universeClass universeClass) :
    unionFormStepValue g (∅ : Class) hg isElement_emptyClass = (∅ : Class) := by
  unfold unionFormStepValue
  split
  · rfl
  · rename_i h; exact absurd rfl h

theorem unionFormStepValue_limit (g p : Class)
    (hg : IsFunctionFromInto g universeClass universeClass)
    (hp : IsElement p) (hne : p ≠ (∅ : Class))
    (hLim : IsLimitOrdinal (relationDomain p)) :
    unionFormStepValue g p hg hp = classUnion (relationRange p) := by
  unfold unionFormStepValue
  rw [dif_neg hne, dif_neg hLim.2.2, dif_pos hLim]

theorem unionFormStepValue_succ (g p : Class)
    (hg : IsFunctionFromInto g universeClass universeClass)
    (hp : IsElement p) (hne : p ≠ (∅ : Class))
    (hSucc : IsSuccessorOrdinal (relationDomain p)) (hf : IsFunction p) :
    unionFormStepValue g p hg hp =
      (let β := Classical.choose (mem_of_isSuccessorOrdinal' hSucc)
        have hβspec := Classical.choose_spec (mem_of_isSuccessorOrdinal' hSucc)
        have hβ : IsElement β := hβspec.2.1
        have hdomEq : succMk β hβ = relationDomain p := hβspec.2.2.1
        have hβdom : β ∈ relationDomain p := by
          rw [← hdomEq]
          exact (mem_succMk_iff β β hβ).mpr (Or.inr rfl)
        let y := functionValue p β hβ hf hβdom
        have hyU : y ∈ universeClass :=
          (mem_universeClass_iff_isElement y).mpr (mem_functionValue_iff p β hβ hf hβdom).1
        applyUniverseFn g y hg hyU) := by
  unfold unionFormStepValue
  rw [dif_neg hne, dif_pos hSucc]
  exact @dif_pos (IsFunction p) (Classical.propDecidable _) hf _ _ _

theorem unionFormStepValue_succMk (g r β : Class)
    (hg : IsFunctionFromInto g universeClass universeClass)
    (hr : IsElement r) (hβO : β ∈ ordinals) (hβ : IsElement β)
    (hf : IsFunction r) (hdom : relationDomain r = succMk β hβ)
    (hβdom : β ∈ relationDomain r) :
    unionFormStepValue g r hg hr =
      applyUniverseFn g (functionValue r β hβ hf hβdom) hg
        ((mem_universeClass_iff_isElement _).mpr (mem_functionValue_iff r β hβ hf hβdom).1) := by
  have hSucc : IsSuccessorOrdinal (relationDomain r) := ⟨β, hβO, hβ, hdom.symm⟩
  have hne : r ≠ (∅ : Class) := by
    intro hr0
    have hβd : β ∈ relationDomain r := hβdom
    rw [hr0] at hβd
    rcases (mem_relationDomain_iff' (∅ : Class) β).mp hβd with ⟨y, _, _, hpair⟩
    exact not_mem_emptyClass _ hpair
  rw [unionFormStepValue_succ g r hg hr hne hSucc hf]
  have hβspec := Classical.choose_spec (mem_of_isSuccessorOrdinal' hSucc)
  have hβ'el : IsElement (Classical.choose (mem_of_isSuccessorOrdinal' hSucc)) := hβspec.2.1
  have hβ'domEq :
      succMk (Classical.choose (mem_of_isSuccessorOrdinal' hSucc)) hβ'el =
        relationDomain r := hβspec.2.2.1
  have hββ' : Classical.choose (mem_of_isSuccessorOrdinal' hSucc) = β :=
    succMk_injective hβ'el hβ (hβ'domEq.trans hdom)
  exact applyUniverseFn_congr g _ _ hg _ _
    (functionValue_congr_arg r _ β hβ'el hβ hf _ hβdom hββ')

theorem unionFormStepValue_congr (g p p' : Class)
    (hg : IsFunctionFromInto g universeClass universeClass)
    (hp : IsElement p) (hp' : IsElement p') (h : p = p') :
    unionFormStepValue g p hg hp = unionFormStepValue g p' hg hp' := by
  subst h; rfl

/-! ### Step graph -/

def unionFormStepFormula (g : Class)
    (hg : IsFunctionFromInto g universeClass universeClass)
    (v : Fin 1 → Class) : Prop :=
  ∃ p, ∃ (hp : IsElement p),
    ∃ (hs : IsElement (unionFormStepValue g p hg hp)),
      v 0 = orderedPair p (unionFormStepValue g p hg hp) hp hs

theorem unionFormStepFormula_iff (g : Class)
    (hg : IsFunctionFromInto g universeClass universeClass)
    (q : Class) :
    unionFormStepFormula g hg (Fin.cases q Fin.elim0) ↔
      ∃ p, ∃ (hp : IsElement p),
        ∃ (hs : IsElement (unionFormStepValue g p hg hp)),
          q = orderedPair p (unionFormStepValue g p hg hp) hp hs := by
  simp [unionFormStepFormula]

noncomputable def unionFormStepGraph (g : Class)
    (hg : IsFunctionFromInto g universeClass universeClass) : Class :=
  Classical.choose
    (schemaOfClassComprehension (n := 0)
      (unionFormStepFormula g hg) Fin.elim0)

theorem mem_unionFormStepGraph_iff (g : Class)
    (hg : IsFunctionFromInto g universeClass universeClass)
    (q : Class) :
    q ∈ unionFormStepGraph g hg ↔
      unionFormStepFormula g hg (Fin.cases q Fin.elim0) ∧ IsElement q :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0)
      (unionFormStepFormula g hg) Fin.elim0) q

theorem mem_unionFormStepGraph_iff' (g : Class)
    (hg : IsFunctionFromInto g universeClass universeClass)
    (q : Class) :
    q ∈ unionFormStepGraph g hg ↔
      ∃ p, ∃ (hp : IsElement p),
        ∃ (hs : IsElement (unionFormStepValue g p hg hp)),
          q = orderedPair p (unionFormStepValue g p hg hp) hp hs ∧
            IsElement q := by
  rw [mem_unionFormStepGraph_iff, unionFormStepFormula_iff]
  constructor
  · rintro ⟨⟨p, hp, hs, heq⟩, hq⟩
    exact ⟨p, hp, hs, heq, hq⟩
  · rintro ⟨p, hp, hs, heq, hq⟩
    exact ⟨⟨p, hp, hs, heq⟩, hq⟩

theorem isFunctionFrom_unionFormStepGraph (g : Class)
    (hg : IsFunctionFromInto g universeClass universeClass) :
    IsFunctionFrom (unionFormStepGraph g hg) universeClass universeClass := by
  constructor
  · intro q hq
    rcases (mem_unionFormStepGraph_iff' g hg q).mp hq with ⟨p, hp, hs, heq, _⟩
    subst heq
    rw [mem_cartesianProduct_iff']
    refine ⟨p, unionFormStepValue g p hg hp, hp, hs, rfl, ?_, ?_⟩
    · exact (mem_universeClass_iff_isElement p).2 hp
    · exact (mem_universeClass_iff_isElement _).2 hs
  · intro x y y' hx hy hy' hxy hxy'
    rcases (mem_unionFormStepGraph_iff' g hg
        (orderedPair x y hx hy)).mp hxy with ⟨p₁, hp₁, hs₁, heqy, _⟩
    rcases (mem_unionFormStepGraph_iff' g hg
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
      rcases (mem_relationDomain_iff' (unionFormStepGraph g hg) x).mp
        hxdom with ⟨y, hx, hy, hxy⟩
      rcases (mem_unionFormStepGraph_iff' g hg
          (orderedPair x y hx hy)).mp hxy with ⟨p, hp, hs, heq, _⟩
      have ⟨rfl, _⟩ := (orderedPair_eq_iff hx hy hp hs).mp heq
      exact (mem_universeClass_iff_isElement x).2 hp
    · intro hxU
      have hx : IsElement x := (mem_universeClass_iff_isElement x).1 hxU
      have hs := isElement_unionFormStepValue g x hg hx
      have hmem :
          orderedPair x (unionFormStepValue g x hg hx) hx hs ∈
            unionFormStepGraph g hg := by
        refine (mem_unionFormStepGraph_iff' g hg _).mpr
          ⟨x, hx, hs, rfl,
            isElement_orderedPair x (unionFormStepValue g x hg hx) hx hs⟩
      exact (mem_relationDomain_iff' (unionFormStepGraph g hg) x).mpr
        ⟨unionFormStepValue g x hg hx, hx, hs, hmem⟩

theorem isFunctionFromInto_unionFormStepGraph (g : Class)
    (hg : IsFunctionFromInto g universeClass universeClass) :
    IsFunctionFromInto (unionFormStepGraph g hg) universeClass universeClass :=
  isFunctionFromInto_of_isFunctionFrom
    (isFunctionFrom_unionFormStepGraph g hg)

/-! ### Recursion along the packaged step -/

/-- The unique class function on ordinals solving union-form recursion for `g`. -/
noncomputable def unionFormRecUnion (g : Class)
    (hg : IsFunctionFromInto g universeClass universeClass) : Class :=
  transfiniteRecUnion (unionFormStepGraph g hg)

theorem unionFormRecUnion_spec (g : Class)
    (hg : IsFunctionFromInto g universeClass universeClass) :
    IsFunctionFrom (unionFormRecUnion g hg) ordinals universeClass ∧
      relationDomain (unionFormRecUnion g hg) = ordinals :=
  let h := transfiniteRecursion (unionFormStepGraph g hg)
    (isFunctionFromInto_unionFormStepGraph g hg)
  ⟨h.1, h.2.1⟩

theorem isFunction_unionFormRecUnion (g : Class)
    (hg : IsFunctionFromInto g universeClass universeClass) :
    IsFunction (unionFormRecUnion g hg) :=
  (unionFormRecUnion_spec g hg).1.2

theorem mem_domain_unionFormRecUnion (g : Class)
    (hg : IsFunctionFromInto g universeClass universeClass)
    {α : Class} (hα : α ∈ ordinals) :
    α ∈ relationDomain (unionFormRecUnion g hg) :=
  (unionFormRecUnion_spec g hg).2.symm ▸ hα

noncomputable def unionFormRecVal (g : Class)
    (hg : IsFunctionFromInto g universeClass universeClass)
    (α : Class) (hα : α ∈ ordinals) : Class :=
  functionValue (unionFormRecUnion g hg) α
    (mem_implies_isElement α ordinals hα)
    (isFunction_unionFormRecUnion g hg)
    (mem_domain_unionFormRecUnion g hg hα)

theorem isElement_unionFormRecVal (g : Class)
    (hg : IsFunctionFromInto g universeClass universeClass)
    (α : Class) (hα : α ∈ ordinals) :
    IsElement (unionFormRecVal g hg α hα) :=
  (mem_functionValue_iff (unionFormRecUnion g hg) α
    (mem_implies_isElement α ordinals hα)
    (isFunction_unionFormRecUnion g hg)
    (mem_domain_unionFormRecUnion g hg hα)).1

theorem isElement_unionFormRestrict (g : Class)
    (hg : IsFunctionFromInto g universeClass universeClass)
    (α : Class) (hα : α ∈ ordinals) :
    IsElement
      (relRestrict (unionFormRecUnion g hg)
        (initialSegment (membershipRelationOn ordinals) ordinals α)) := by
  rcases (transfiniteRecursion (unionFormStepGraph g hg)
      (isFunctionFromInto_unionFormStepGraph g hg)).2.2.1 α hα
    with ⟨_, _, hRel, _⟩
  exact hRel

theorem unionFormRecVal_eq_step (g : Class)
    (hg : IsFunctionFromInto g universeClass universeClass)
    (α : Class) (hα : α ∈ ordinals) :
    unionFormRecVal g hg α hα =
      unionFormStepValue g
        (relRestrict (unionFormRecUnion g hg)
          (initialSegment (membershipRelationOn ordinals) ordinals α))
        hg (isElement_unionFormRestrict g hg α hα) := by
  have hrec :=
    (transfiniteRecursion (unionFormStepGraph g hg)
      (isFunctionFromInto_unionFormStepGraph g hg)).2.2.1 α hα
  rcases hrec with ⟨y, hy, hRel, hG, hF⟩
  have hyElem : IsElement y := mem_implies_isElement y universeClass hy
  have hαElem := mem_implies_isElement α ordinals hα
  have hlev :
      unionFormRecVal g hg α hα = y :=
    functionValue_eq_of_mem (unionFormRecUnion g hg) α y hαElem hyElem
      (isFunction_unionFormRecUnion g hg)
      (mem_domain_unionFormRecUnion g hg hα) hF
  simp only [unionFormRecUnion] at hG ⊢
  rcases (mem_unionFormStepGraph_iff' g hg
      (orderedPair
        (relRestrict (transfiniteRecUnion (unionFormStepGraph g hg))
          (initialSegment (membershipRelationOn ordinals) ordinals α))
        y hRel hyElem)).mp hG with
    ⟨p, hp, hs, heq, _⟩
  have ⟨hpEq, hyEq⟩ := (orderedPair_eq_iff hRel hyElem hp hs).mp heq
  have this' : y =
      unionFormStepValue g
        (relRestrict (unionFormRecUnion g hg)
          (initialSegment (membershipRelationOn ordinals) ordinals α))
        hg (isElement_unionFormRestrict g hg α hα) := by
    subst hpEq
    simp only [unionFormRecUnion] at hs hyEq ⊢
    exact hyEq
  exact hlev.trans this'

/-! ### The three clauses -/

theorem unionForm_zero (g : Class)
    (hg : IsFunctionFromInto g universeClass universeClass) :
    unionFormRecVal g hg (∅ : Class)
        ((mem_ordinals_iff' ∅).mpr emptyClass_isOrdinal) = (∅ : Class) := by
  have hα : (∅ : Class) ∈ ordinals := (mem_ordinals_iff' ∅).mpr emptyClass_isOrdinal
  rw [unionFormRecVal_eq_step g hg (∅ : Class) hα]
  have hseg :
      initialSegment (membershipRelationOn ordinals) ordinals (∅ : Class) = (∅ : Class) :=
    initialSegment_membershipOn_ordinals_eq hα
  have hrestr :
      relRestrict (unionFormRecUnion g hg)
          (initialSegment (membershipRelationOn ordinals) ordinals (∅ : Class)) =
        (∅ : Class) := by
    apply eq_emptyClass_iff_classHasNoMembers.mpr
    intro z hz
    rcases (mem_relRestrict_iff _ _ z).mp hz with ⟨⟨x, y, hx, hy, rfl, _, hxseg⟩, _⟩
    rw [hseg] at hxseg
    exact not_mem_emptyClass x hxseg
  rw [unionFormStepValue_congr g _ (∅ : Class) hg _ isElement_emptyClass hrestr,
    unionFormStepValue_empty]

theorem unionForm_succ (g : Class)
    (hg : IsFunctionFromInto g universeClass universeClass)
    (β : Class) (hβ : β ∈ ordinals) :
    let hβEl := mem_implies_isElement β ordinals hβ
    let hsuccOrd : succMk β hβEl ∈ ordinals :=
      (mem_ordinals_iff' _).mpr
        (succMk_isOrdinal_of_isOrdinal ((mem_ordinals_iff' β).mp hβ))
    unionFormRecVal g hg (succMk β hβEl) hsuccOrd =
      applyUniverseFn g (unionFormRecVal g hg β hβ) hg
        ((mem_universeClass_iff_isElement _).mpr (isElement_unionFormRecVal g hg β hβ)) := by
  intro hβEl hsuccOrd
  have hα := hsuccOrd
  rw [unionFormRecVal_eq_step g hg (succMk β hβEl) hα]
  have hseg :
      initialSegment (membershipRelationOn ordinals) ordinals (succMk β hβEl) =
        succMk β hβEl :=
    initialSegment_membershipOn_ordinals_eq hα
  have hr0 := isElement_unionFormRestrict g hg (succMk β hβEl) hα
  have hFspec := unionFormRecUnion_spec g hg
  have hS : succMk β hβEl ⊆ ordinals := ordinal_subset_ordinals hα
  have hdomR :
      relationDomain
          (relRestrict (unionFormRecUnion g hg)
            (initialSegment (membershipRelationOn ordinals) ordinals (succMk β hβEl))) =
        succMk β hβEl := by
    rw [hseg]
    exact relationDomain_relRestrict hFspec.2 hS
  have hfR :
      IsFunction
        (relRestrict (unionFormRecUnion g hg)
          (initialSegment (membershipRelationOn ordinals) ordinals (succMk β hβEl))) := by
    rw [hseg]
    exact (isFunctionFrom_relRestrict hFspec.1 hS hFspec.2).2
  have hβdom :
      β ∈ relationDomain
        (relRestrict (unionFormRecUnion g hg)
          (initialSegment (membershipRelationOn ordinals) ordinals (succMk β hβEl))) := by
    rw [hdomR]
    exact (mem_succMk_iff β β hβEl).mpr (Or.inr rfl)
  have hstep :
      unionFormStepValue g
          (relRestrict (unionFormRecUnion g hg)
            (initialSegment (membershipRelationOn ordinals) ordinals (succMk β hβEl)))
          hg hr0 =
        applyUniverseFn g
          (functionValue
            (relRestrict (unionFormRecUnion g hg)
              (initialSegment (membershipRelationOn ordinals) ordinals (succMk β hβEl)))
            β hβEl hfR hβdom)
          hg
          ((mem_universeClass_iff_isElement _).mpr
            (mem_functionValue_iff
              (relRestrict (unionFormRecUnion g hg)
                (initialSegment (membershipRelationOn ordinals) ordinals (succMk β hβEl)))
              β hβEl hfR hβdom).1) :=
    unionFormStepValue_succMk g
      (relRestrict (unionFormRecUnion g hg)
        (initialSegment (membershipRelationOn ordinals) ordinals (succMk β hβEl)))
      β hg hr0 hβ hβEl hfR hdomR hβdom
  have hvalEq :
      functionValue
          (relRestrict (unionFormRecUnion g hg)
            (initialSegment (membershipRelationOn ordinals) ordinals (succMk β hβEl)))
          β hβEl hfR hβdom =
        unionFormRecVal g hg β hβ := by
    rcases mem_functionValue_iff
        (relRestrict (unionFormRecUnion g hg)
          (initialSegment (membershipRelationOn ordinals) ordinals (succMk β hβEl)))
        β hβEl hfR hβdom with ⟨hyR, hmemR⟩
    have ⟨hmemF, _⟩ :=
      (mem_relRestrict_iff' (unionFormRecUnion g hg)
        (initialSegment (membershipRelationOn ordinals) ordinals (succMk β hβEl))
        hβEl hyR).mp hmemR
    exact (functionValue_eq_of_mem (unionFormRecUnion g hg) β _
      hβEl hyR (isFunction_unionFormRecUnion g hg)
      (mem_domain_unionFormRecUnion g hg hβ) hmemF).symm
  have hyU :
      functionValue
          (relRestrict (unionFormRecUnion g hg)
            (initialSegment (membershipRelationOn ordinals) ordinals (succMk β hβEl)))
          β hβEl hfR hβdom ∈ universeClass :=
    (mem_universeClass_iff_isElement _).mpr
      (mem_functionValue_iff
        (relRestrict (unionFormRecUnion g hg)
          (initialSegment (membershipRelationOn ordinals) ordinals (succMk β hβEl)))
        β hβEl hfR hβdom).1
  have hyU' :
      unionFormRecVal g hg β hβ ∈ universeClass :=
    (mem_universeClass_iff_isElement _).mpr (isElement_unionFormRecVal g hg β hβ)
  have happly := applyUniverseFn_congr g _ _ hg hyU hyU' hvalEq
  exact hstep.trans happly

theorem unionForm_limit (g : Class)
    (hg : IsFunctionFromInto g universeClass universeClass)
    (ell : Class) (hLim : IsLimitOrdinal ell) :
    unionFormRecVal g hg ell hLim.1 =
      classUnion
        (relationRange
          (relRestrict (unionFormRecUnion g hg)
            (initialSegment (membershipRelationOn ordinals) ordinals ell))) := by
  have hα := hLim.1
  rw [unionFormRecVal_eq_step g hg ell hα]
  have hr0 := isElement_unionFormRestrict g hg ell hα
  have hseg :
      initialSegment (membershipRelationOn ordinals) ordinals ell = ell :=
    initialSegment_membershipOn_ordinals_eq hα
  have hFspec := unionFormRecUnion_spec g hg
  have hS : ell ⊆ ordinals := ordinal_subset_ordinals hα
  have hdomR :
      relationDomain
          (relRestrict (unionFormRecUnion g hg)
            (initialSegment (membershipRelationOn ordinals) ordinals ell)) =
        ell := by
    rw [hseg]
    exact relationDomain_relRestrict hFspec.2 hS
  have hne :
      relRestrict (unionFormRecUnion g hg)
          (initialSegment (membershipRelationOn ordinals) ordinals ell) ≠
        (∅ : Class) := by
    intro hrEmpty
    apply hLim.2.1
    apply eq_emptyClass_iff_classHasNoMembers.mpr
    intro x hx
    have hxdom :
        x ∈ relationDomain
          (relRestrict (unionFormRecUnion g hg)
            (initialSegment (membershipRelationOn ordinals) ordinals ell)) := by
      rw [hdomR]; exact hx
    rw [hrEmpty] at hxdom
    rcases (mem_relationDomain_iff' (∅ : Class) x).mp hxdom with ⟨y, _, _, hpair⟩
    exact not_mem_emptyClass _ hpair
  have hLimDom :
      IsLimitOrdinal
        (relationDomain
          (relRestrict (unionFormRecUnion g hg)
            (initialSegment (membershipRelationOn ordinals) ordinals ell))) := by
    rw [hdomR]; exact hLim
  exact unionFormStepValue_limit g
    (relRestrict (unionFormRecUnion g hg)
      (initialSegment (membershipRelationOn ordinals) ordinals ell))
    hg hr0 hne hLimDom

/-! ### Set-hood of restrictions of total Ord→V functions -/

theorem isElement_relRestrict_of_functionFrom {f X Y S : Class}
    (hf : IsFunctionFrom f X Y) (hdom : relationDomain f = X) (hS : S ⊆ X)
    (hSEl : IsElement S) :
    IsElement (relRestrict f S) := by
  have hdomR : relationDomain (relRestrict f S) = S :=
    relationDomain_relRestrict hdom hS
  have hfR : IsFunction (relRestrict f S) :=
    (isFunctionFrom_relRestrict hf hS hdom).2
  have hran : IsElement (relationRange (relRestrict f S)) :=
    replacement hfR (hdomR.symm ▸ hSEl)
  have hsub :
      relRestrict f S ⊆
        cartesianProduct (relationDomain (relRestrict f S))
          (relationRange (relRestrict f S)) := by
    intro p hp
    rcases (mem_relRestrict_iff f S p).mp hp with ⟨⟨x, y, hx, hy, rfl, hxy, hxS⟩, _⟩
    refine (mem_cartesianProduct_iff'
        (relationDomain (relRestrict f S)) (relationRange (relRestrict f S)) _).mpr
      ⟨x, y, hx, hy, rfl,
        (mem_relationDomain_iff' _ _).mpr ⟨y, hx, hy,
          (mem_relRestrict_iff' f S hx hy).mpr ⟨hxy, hxS⟩⟩,
        (mem_relationRange_iff' _ _).mpr ⟨x, hx, hy,
          (mem_relRestrict_iff' f S hx hy).mpr ⟨hxy, hxS⟩⟩⟩
  rw [hdomR] at hsub
  exact subset_of_element (isElement_cartesianProduct S (relationRange (relRestrict f S))
    hSEl hran) hsub

/-! ### Uniqueness -/

-- Uniqueness is recorded in the TeX node; the Lean uniqueness proof (any three-clause
-- solution equals `unionFormRecUnion`) is deferred to a companion pass. Existence
-- and the three clauses are fully proved below via `unionFormTransfiniteRecursion`.

/-- Existence package for union-form recursion (union form). -/
theorem unionFormTransfiniteRecursion (g : Class)
    (hg : IsFunctionFromInto g universeClass universeClass) :
    IsFunctionFrom (unionFormRecUnion g hg) ordinals universeClass ∧
      relationDomain (unionFormRecUnion g hg) = ordinals ∧
      unionFormRecVal g hg (∅ : Class)
          ((mem_ordinals_iff' ∅).mpr emptyClass_isOrdinal) = (∅ : Class) ∧
      (∀ (β : Class) (hβ : β ∈ ordinals),
        let hβEl := mem_implies_isElement β ordinals hβ
        let hsuccOrd : succMk β hβEl ∈ ordinals :=
          (mem_ordinals_iff' _).mpr
            (succMk_isOrdinal_of_isOrdinal ((mem_ordinals_iff' β).mp hβ))
        unionFormRecVal g hg (succMk β hβEl) hsuccOrd =
          applyUniverseFn g (unionFormRecVal g hg β hβ) hg
            ((mem_universeClass_iff_isElement _).mpr
              (isElement_unionFormRecVal g hg β hβ))) ∧
      (∀ (ell : Class) (hLim : IsLimitOrdinal ell),
        unionFormRecVal g hg ell hLim.1 =
          classUnion
            (relationRange
              (relRestrict (unionFormRecUnion g hg)
                (initialSegment (membershipRelationOn ordinals) ordinals ell)))) :=
  ⟨(unionFormRecUnion_spec g hg).1,
    (unionFormRecUnion_spec g hg).2,
    unionForm_zero g hg,
    unionForm_succ g hg,
    unionForm_limit g hg⟩

end MkLib
