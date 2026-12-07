/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/NfYtdu_UFZ33AQYQ4aUfd

  Coverage failed. The body defines G by the range when that range is a set and by the empty
  class otherwise, and claims G is total. Neither main declaration states those claims. The body
  binds the isomorphism to the recursion given by that G. The theorem concludes only that some
  ordinal and some order isomorphism exist. The coverage review is stale: the statement changed
  since the review.
-/

import MkLib.SetTheory.Axioms.Extensionality
import MkLib.SetTheory.Axioms.SchemaOfClassComprehension
import MkLib.SetTheory.Definitions.Ordinals.OrdinalNumber
import MkLib.SetTheory.Theorems.NoOrdinalContainsItself
import MkLib.SetTheory.Theorems.NoOrdinalIsomorphicToInitialSegment
import MkLib.SetTheory.Theorems.OrdinalsAreComparable
import MkLib.SetTheory.Theorems.OrderIsomorphismProperties
import MkLib.SetTheory.Theorems.OrderingCharacterization
import MkLib.SetTheory.Theorems.OrdinalMembershipHelpers
import MkLib.SetTheory.Theorems.SubsetOfElement
import MkLib.SetTheory.Definitions.Functions.Bijective
import MkLib.SetTheory.Definitions.PairsAndProducts.CartesianProduct
import MkLib.SetTheory.Theorems.StrictOrderingAntireflexive
import MkLib.SetTheory.Theorems.TransfiniteRecursion
import MkLib.SetTheory.Theorems.CorollaryProperRestrictionOrderIsomorphism
import MkLib.SetTheory.Theorems.WellOrderRecursion
import MkLib.SetTheory.Definitions.Classes.EmptyClass
import MkLib.SetTheory.Definitions.Functions.FunctionFrom
import MkLib.SetTheory.Definitions.Functions.FunctionFromInto
import MkLib.SetTheory.Definitions.Functions.FunctionValue
import MkLib.SetTheory.Definitions.Orderings.InitialSegment
import MkLib.SetTheory.Definitions.PairsAndProducts.MemRelPair
import MkLib.SetTheory.Definitions.Relations.MembershipRelationOn
import MkLib.SetTheory.Definitions.Orderings.OrderIsomorphism
import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Theorems.OrderedPairCharacterization
import MkLib.SetTheory.Definitions.Orderings.OrderingInduced
import MkLib.SetTheory.Definitions.Relations.RelationImage
import MkLib.SetTheory.Definitions.Relations.RelationRange
import MkLib.SetTheory.Definitions.Relations.RelationDomain
import MkLib.SetTheory.Definitions.Relations.RelationInverse
import MkLib.SetTheory.Definitions.Relations.RelationCompose
import MkLib.SetTheory.Definitions.Orderings.TransitiveClass
import MkLib.SetTheory.Definitions.Classes.UniversalClass
import MkLib.SetTheory.Definitions.Orderings.WellOrdering
import MkLib.MemImpliesIsElement

namespace MkLib

/-! ### Range step function $G(p) := \ran(p)$ -/

def rangeStepFormula (v : Fin 1 → Class) : Prop :=
  ∃ (p y : Class) (hp : IsElement p) (hy : IsElement y),
    v 0 = orderedPair p y hp hy ∧
    ((IsElement (relationRange p) ∧ y = relationRange p) ∨
      (¬ IsElement (relationRange p) ∧ y = (∅ : Class)))

theorem rangeStepFormula_iff (pair : Class) :
    rangeStepFormula (Fin.cases pair Fin.elim0) ↔
      ∃ (p y : Class) (hp : IsElement p) (hy : IsElement y),
        pair = orderedPair p y hp hy ∧
        ((IsElement (relationRange p) ∧ y = relationRange p) ∨
          (¬ IsElement (relationRange p) ∧ y = (∅ : Class))) := by
  simp only [rangeStepFormula, Fin.cases]
  exact Iff.rfl

noncomputable def rangeStepClass : Class :=
  Classical.choose (schemaOfClassComprehension (n := 0) rangeStepFormula Fin.elim0)

theorem mem_rangeStepClass_iff (pair : Class) :
    pair ∈ rangeStepClass ↔ rangeStepFormula (Fin.cases pair Fin.elim0) ∧ IsElement pair :=
  Classical.choose_spec (schemaOfClassComprehension (n := 0) rangeStepFormula Fin.elim0) pair

theorem mem_rangeStepClass_iff' (pair : Class) :
    pair ∈ rangeStepClass ↔
      ∃ (p y : Class) (hp : IsElement p) (hy : IsElement y),
        pair = orderedPair p y hp hy ∧
        ((IsElement (relationRange p) ∧ y = relationRange p) ∨
          (¬ IsElement (relationRange p) ∧ y = (∅ : Class))) := by
  rw [mem_rangeStepClass_iff, rangeStepFormula_iff]
  refine Iff.intro (fun h => h.1) (fun ⟨p, y, hp, hy, heq, hbranch⟩ => ?_)
  subst heq
  exact ⟨⟨p, y, hp, hy, rfl, hbranch⟩, isElement_orderedPair p y hp hy⟩

theorem rangeStep_isFunctionFromInto :
    IsFunctionFromInto rangeStepClass universeClass universeClass := by
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · rcases (mem_rangeStepClass_iff' p).mp hp with ⟨p₀, y, hp₀, hy, heq, _⟩
    subst heq
    exact ⟨p₀, y, hp₀, hy, rfl, (mem_universeClass_iff_isElement p₀).mpr hp₀,
      (mem_universeClass_iff_isElement y).mpr hy⟩
  · rcases (mem_universeClass_iff_isElement p).mp hp with hpElem
    rcases Classical.em (IsElement (relationRange p)) with hran | hran
    · let hyRan := (mem_universeClass_iff_isElement (relationRange p)).mpr hran
      refine ⟨relationRange p, hyRan, ?_, ?_⟩
      · dsimp [memRelPair]
        exact (mem_rangeStepClass_iff' _).mpr
          ⟨p, relationRange p, hpElem, hran, rfl, Or.inl ⟨hran, rfl⟩⟩
      · intro y' hy' hmem'
        let hy'Elem := (mem_universeClass_iff_isElement y').mp hy'
        rcases (mem_rangeStepClass_iff' _).mp hmem' with
          ⟨p₀, y₀, hp₀, hy₀, heq, hbranch⟩
        obtain ⟨heq_p, heq_y⟩ := (orderedPair_eq_iff hpElem hy'Elem hp₀ hy₀).mp heq
        subst heq_p
        rcases hbranch with ⟨_, heq_y₀⟩ | ⟨hnran, heq_y₀⟩
        · exact heq_y.trans heq_y₀
        · exact absurd hran hnran
    · refine ⟨(∅ : Class), (mem_universeClass_iff_isElement ∅).mpr isElement_emptyClass, ?_, ?_⟩
      · dsimp [memRelPair]
        exact (mem_rangeStepClass_iff' _).mpr
          ⟨p, ∅, hpElem, isElement_emptyClass, rfl, Or.inr ⟨hran, rfl⟩⟩
      · intro y' hy' hmem'
        let hy'Elem := (mem_universeClass_iff_isElement y').mp hy'
        rcases (mem_rangeStepClass_iff' _).mp hmem' with
          ⟨p₀, y₀, hp₀, hy₀, heq, hbranch⟩
        obtain ⟨heq_p, heq_y⟩ := (orderedPair_eq_iff hpElem hy'Elem hp₀ hy₀).mp heq
        subst heq_p
        rcases hbranch with ⟨hran', heq_y₀⟩ | ⟨_, heq_y₀⟩
        · exact absurd hran' hran
        · exact heq_y.trans heq_y₀

/-! ### Helpers for strict part of a well-ordering -/

private theorem isWellFoundedOn_orderingStrictPart {R X : Class} (hord : IsOrderingOn R X)
    (hWF : IsWellFoundedOn R X) :
    IsWellFoundedOn (orderingStrictPart R X) X := by
  refine ⟨isRelationFrom_orderingStrictPart hord.1.1, ?_⟩
  intro Y hYX hne
  obtain ⟨x, hxY, hmin⟩ := hWF.2 hYX hne
  refine ⟨x, hxY, fun z hzY => ?_⟩
  rcases hmin hzY with hRz | heq
  · by_cases hxz : x = z
    · exact Or.inr hxz
    · exact Or.inl ((mem_orderingStrictPart_iff' R X
        (hYX x hxY) (hYX z hzY)).mpr ⟨hRz, hxz⟩)
  · exact Or.inr heq

private theorem isSetLikeWellOrder_of_element {prec X : Class} (hX : IsElement X)
    (hsegSub : ∀ a (_ha : a ∈ X), initialSegment prec X a ⊆ X) :
    IsSetLikeWellOrder prec X := by
  intro a ha
  exact subset_of_element hX (hsegSub a ha)

private theorem ordinals_isStrictTotalOrderingOn :
    IsStrictTotalOrderingOn (membershipRelationOn ordinals) ordinals := by
  refine ⟨ordinals_isStrictOrderingOn, ?_⟩
  intro x y hx hy hne
  rcases ordinals_are_comparable x ((mem_ordinals_iff' x).mp hx) y ((mem_ordinals_iff' y).mp hy) with
      hxy | heq | hyx
  · exact Or.inl ((mem_membershipRelationOn_iff' ordinals hx hy).mpr hxy)
  · exact absurd heq hne
  · exact Or.inr ((mem_membershipRelationOn_iff' ordinals hy hx).mpr hyx)

private theorem ordinals_isWellOrderedByMembershipOn :
    IsWellOrderedByMembershipOn ordinals :=
  ⟨ordinals_isStrictOrderingOn, ordinals_isStrictTotalOrderingOn, ordinals_isWellFoundedOn⟩

private theorem isOrdinal_of_transitive_members_ordinals {Y : Class}
    (hY : IsElement Y) (hYtr : IsTransitiveClass Y)
    (hYsub : Y ⊆ ordinals) :
    IsOrdinal Y := by
  exact ⟨hY, hYtr, isWellOrderedByMembershipOn_of_subset hYsub ordinals_isWellOrderedByMembershipOn⟩

/-! ### Well-founded induction (copied from WellOrderRecursion) -/

private def counterExampleWellOrderFormula (X : Class) (P : Class → Prop) (v : Fin 1 → Class) : Prop :=
  v 0 ∈ X ∧ ¬P (v 0)

private theorem counterExampleWellOrderFormula_iff (X : Class) (P : Class → Prop) (a : Class) :
    counterExampleWellOrderFormula X P (Fin.cases a Fin.elim0) ↔ a ∈ X ∧ ¬P a := by
  simp [counterExampleWellOrderFormula]

private noncomputable def counterExampleWellOrder (X : Class) (P : Class → Prop) : Class :=
  Classical.choose
    (schemaOfClassComprehension (n := 0) (counterExampleWellOrderFormula X P) Fin.elim0)

private theorem mem_counterExampleWellOrder_iff (X : Class) (P : Class → Prop) (a : Class) :
    a ∈ counterExampleWellOrder X P ↔
      counterExampleWellOrderFormula X P (Fin.cases a Fin.elim0) ∧ IsElement a :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0) (counterExampleWellOrderFormula X P) Fin.elim0) a

private theorem mem_counterExampleWellOrder_iff' (X : Class) (P : Class → Prop) (a : Class) :
    a ∈ counterExampleWellOrder X P ↔ a ∈ X ∧ ¬P a := by
  rw [mem_counterExampleWellOrder_iff, counterExampleWellOrderFormula_iff]
  refine Iff.intro (fun h => h.1) (fun h => ⟨h, mem_implies_isElement a X h.1⟩)

private theorem counterExampleWellOrder_subset (X : Class) (P : Class → Prop) :
    counterExampleWellOrder X P ⊆ X :=
  fun a ha => (mem_counterExampleWellOrder_iff' X P a).mp ha |>.1

private theorem mem_initialSegment_imp_pair_mem {prec X a b : Class} (ha : a ∈ X) (hb : b ∈ X)
    (hbseg : b ∈ initialSegment prec X a) :
    orderedPair b a (mem_implies_isElement b X hb) (mem_implies_isElement a X ha) ∈ prec := by
  rcases (mem_initialSegment_iff' prec X a (hxX := hb)).mp hbseg with ⟨_, _, hp⟩
  exact hp

private theorem wellFounded_induction {prec X : Class}
    (hstrict : IsStrictOrderingOn prec X) (hWF : IsWellFoundedOn prec X) {P : Class → Prop}
    (hstep : ∀ a (_ha : a ∈ X), (∀ b (_hb : b ∈ initialSegment prec X a), P b) → P a) :
    ∀ a (_ha : a ∈ X), P a := by
  intro a ha
  refine Classical.byContradiction fun hnot => ?_
  have hne : ∃ x, x ∈ counterExampleWellOrder X P :=
    ⟨a, (mem_counterExampleWellOrder_iff' X P a).mpr ⟨ha, hnot⟩⟩
  rcases hWF.2 (counterExampleWellOrder_subset X P) hne with ⟨m, hmCE, hmin⟩
  have hmX : m ∈ X := (mem_counterExampleWellOrder_iff' X P m).mp hmCE |>.1
  have hmnot : ¬P m := (mem_counterExampleWellOrder_iff' X P m).mp hmCE |>.2
  have hPseg : ∀ b (_hb : b ∈ initialSegment prec X m), P b := by
    intro b hbseg
    refine Classical.byContradiction fun hnotb => ?_
    have hbX : b ∈ X := initialSegment_subset prec X m b hbseg
    rcases hmin ((mem_counterExampleWellOrder_iff' X P b).mpr ⟨hbX, hnotb⟩) with hmb | heq
    · have hbm := mem_initialSegment_imp_pair_mem hmX hbX hbseg
      let hmb_not := hstrict.2.1 hbX hmX hbm
      exact hmb_not hmb
    · subst heq
      rcases (mem_initialSegment_iff' prec X m (hxX := hmX)).mp hbseg with ⟨_, _, hp⟩
      rcases strictOrdering_iff_antireflexive_transitive.mp hstrict with ⟨_, hanti, _⟩
      exact hanti hmX hp
  exact hmnot (hstep m hmX hPseg)

private noncomputable def recUnionVal {prec X : Class}
    (hsetlike : IsSetLikeWellOrder prec X) (hstrict : IsStrictOrderingOn prec X)
    (hWF : IsWellFoundedOn prec X) (a : Class) (haX : a ∈ X) : Class :=
  functionValue (wellOrderRecUnion prec X rangeStepClass) a
    (mem_implies_isElement a X haX)
    (wellOrderRecUnion_isFunctionFrom hsetlike hstrict hWF rangeStep_isFunctionFromInto).2
    ((wellOrderRecUnion_domain_eq hsetlike hstrict hWF rangeStep_isFunctionFromInto).symm ▸ haX)

private theorem recUnion_value_eq_range_restrict {prec X : Class}
    (hsetlike : IsSetLikeWellOrder prec X) (hstrict : IsStrictOrderingOn prec X)
    (hWF : IsWellFoundedOn prec X) (x : Class) (hx : x ∈ X) :
    recUnionVal hsetlike hstrict hWF x hx =
      relationRange (relRestrict (wellOrderRecUnion prec X rangeStepClass) (initialSegment prec X x)) := by
  dsimp [recUnionVal]
  let F := wellOrderRecUnion prec X rangeStepClass
  let seg := initialSegment prec X x
  let hF := wellOrderRecUnion_isFunctionFrom hsetlike hstrict hWF rangeStep_isFunctionFromInto
  let hdom := wellOrderRecUnion_domain_eq hsetlike hstrict hWF rangeStep_isFunctionFromInto
  let hxElem := mem_implies_isElement x X hx
  let hxdom := hdom.symm ▸ hx
  rcases wellOrderRecUnion_equation hsetlike hstrict hWF rangeStep_isFunctionFromInto x hx with
    ⟨y, hy, hRel, hGmem, hpair⟩
  have hsegSub : seg ⊆ X := fun z hz => initialSegment_subset prec X x z hz
  have hrestrFun := isFunctionFrom_relRestrict hF hsegSub hdom
  have hsegElem := hsetlike x hx
  have hdomRestr := relationDomain_relRestrict hdom hsegSub
  have hdomRestrElem : IsElement (relationDomain (relRestrict F seg)) :=
    hdomRestr.symm ▸ hsegElem
  have hranElem := replacement hrestrFun.2 hdomRestrElem
  have hRelUniv := (mem_universeClass_iff_isElement _).mpr hRel
  have hyRan := (mem_universeClass_iff_isElement (relationRange (relRestrict F seg))).mpr hranElem
  have hGmemRan : memRelPair rangeStepClass (relRestrict F seg) (relationRange (relRestrict F seg))
      hRel hranElem := by
    dsimp [memRelPair]
    exact (mem_rangeStepClass_iff' _).mpr
      ⟨relRestrict F seg, relationRange (relRestrict F seg), hRel, hranElem, rfl,
        Or.inl ⟨hranElem, rfl⟩⟩
  have hy_eq := IsFunctionFromInto.unique_output rangeStep_isFunctionFromInto hRelUniv hy hyRan hGmem hGmemRan
  exact (functionValue_eq_of_mem F x y hxElem
      (mem_implies_isElement y universeClass hy) hF.2 hxdom hpair).trans hy_eq

private theorem recUnion_value_is_ordinal {prec X : Class}
    (hsetlike : IsSetLikeWellOrder prec X) (hstrict : IsStrictOrderingOn prec X)
    (hWF : IsWellFoundedOn prec X) (x : Class) (hx : x ∈ X) :
    IsOrdinal (recUnionVal hsetlike hstrict hWF x hx) := by
  let F := wellOrderRecUnion prec X rangeStepClass
  let hF := wellOrderRecUnion_isFunctionFrom hsetlike hstrict hWF rangeStep_isFunctionFromInto
  let hdom := wellOrderRecUnion_domain_eq hsetlike hstrict hWF rangeStep_isFunctionFromInto
  refine (wellFounded_induction hstrict hWF
    (P := fun a => ∀ (haX : a ∈ X), IsOrdinal (recUnionVal hsetlike hstrict hWF a haX))
    (fun a ha ih => fun haX => ?_)) x hx hx
  let val := recUnionVal hsetlike hstrict hWF a haX
  let seg := initialSegment prec X a
  let restr := relRestrict F seg
  have heq := recUnion_value_eq_range_restrict hsetlike hstrict hWF a haX
  have hsegSub : seg ⊆ X := fun z hz => initialSegment_subset prec X a z hz
  have hrestrFun := isFunctionFrom_relRestrict hF hsegSub hdom
  have hsegElem := hsetlike a haX
  have hdomRestr := relationDomain_relRestrict hdom hsegSub
  have hdomRestrElem : IsElement (relationDomain restr) := hdomRestr.symm ▸ hsegElem
  have heq' : val = relationRange restr := heq
  have hvalElem : IsElement val := heq' ▸ replacement hrestrFun.2 hdomRestrElem
  have htr : IsTransitiveClass val := by
    intro w hw_val z hz_w
    have hw_val' : w ∈ relationRange restr := by
      rw [← heq']
      exact hw_val
    rcases (mem_relationRange_iff' restr w).mp hw_val' with ⟨b, hb, hw', hbw⟩
    have hbseg : b ∈ seg := (mem_relRestrict_iff' F seg hb hw').mp hbw |>.2
    have hbX : b ∈ X := initialSegment_subset prec X a b hbseg
    have heq_b := recUnion_value_eq_range_restrict hsetlike hstrict hWF b hbX
    have hbw_F := (mem_relRestrict_iff' F seg hb hw').mp hbw |>.1
    have hw_eq : w = recUnionVal hsetlike hstrict hWF b hbX := by
      dsimp [recUnionVal]
      exact (functionValue_eq_of_mem F b w hb hw' hF.2 (hdom.symm ▸ hbX) hbw_F).symm
    have hz_w' : z ∈ relationRange (relRestrict F (initialSegment prec X b)) :=
      heq_b ▸ (hw_eq ▸ hz_w)
    rcases (mem_relationRange_iff' (relRestrict F (initialSegment prec X b)) z).mp hz_w' with
      ⟨u, hu, hz, hub⟩
    have huseg_b : u ∈ initialSegment prec X b :=
      (mem_relRestrict_iff' F (initialSegment prec X b) hu hz).mp hub |>.2
    have huseg : u ∈ seg := initialSegment_trans ha hstrict hbseg huseg_b
    have huX : u ∈ X := initialSegment_subset prec X a u huseg
    have hub_in_F := (mem_relRestrict_iff' F (initialSegment prec X b) hu hz).mp hub |>.1
    have hz_val := (mem_relationRange_iff' restr z).mpr
      ⟨u, mem_implies_isElement u X huX, hz,
        (mem_relRestrict_iff' F seg (mem_implies_isElement u X huX) hz).mpr ⟨hub_in_F, huseg⟩⟩
    exact heq' ▸ hz_val
  have hsub : val ⊆ ordinals := by
    intro w hw
    have hw' : w ∈ relationRange restr := heq' ▸ hw
    rcases (mem_relationRange_iff' restr w).mp hw' with ⟨b, hb, hwElem, hbw⟩
    have hbseg : b ∈ seg := (mem_relRestrict_iff' F seg hb hwElem).mp hbw |>.2
    have hbX : b ∈ X := initialSegment_subset prec X a b hbseg
    have hw_eq := functionValue_eq_of_mem F b w hb hwElem hF.2 (hdom.symm ▸ hbX)
      ((mem_relRestrict_iff' F seg hb hwElem).mp hbw |>.1)
    exact (mem_ordinals_iff' w).mpr (hw_eq ▸ ih b hbseg hbX)
  exact isOrdinal_of_transitive_members_ordinals hvalElem htr hsub

private theorem recUnionVal_mem_codomain {prec X : Class}
    (hsetlike : IsSetLikeWellOrder prec X) (hstrict : IsStrictOrderingOn prec X)
    (hWF : IsWellFoundedOn prec X) (a : Class) (haX : a ∈ X) :
    recUnionVal hsetlike hstrict hWF a haX ∈ relationRange (wellOrderRecUnion prec X rangeStepClass) := by
  dsimp [recUnionVal]
  let F := wellOrderRecUnion prec X rangeStepClass
  let hF := wellOrderRecUnion_isFunctionFrom hsetlike hstrict hWF rangeStep_isFunctionFromInto
  let hdom := wellOrderRecUnion_domain_eq hsetlike hstrict hWF rangeStep_isFunctionFromInto
  let ha := mem_implies_isElement a X haX
  let hadom := hdom.symm ▸ haX
  exact (mem_relationRange_iff' F (functionValue F a ha hF.2 hadom)).mpr
    ⟨a, ha, (mem_functionValue_iff F a ha hF.2 hadom).1, (mem_functionValue_iff F a ha hF.2 hadom).2⟩

private theorem mem_universe_of_pair_mem {f X x y : Class} (hf : IsFunctionFrom f X universeClass)
    (hx : IsElement x) (hy : IsElement y) (hmem : memRelPair f x y hx hy) :
    y ∈ universeClass := by
  rcases (mem_cartesianProduct_iff' X universeClass (orderedPair x y hx hy)).mp (hf.1 hmem) with
    ⟨x', y', hx', hy', hp_eq, _, hyU⟩
  have ⟨rfl, rfl⟩ := (orderedPair_eq_iff hx hy hx' hy').mp hp_eq
  exact hyU

private theorem recUnionVal_eq_functionValue {prec X : Class}
    (hsetlike : IsSetLikeWellOrder prec X) (hstrict : IsStrictOrderingOn prec X)
    (hWF : IsWellFoundedOn prec X) (a : Class) (haX : a ∈ X) :
    recUnionVal hsetlike hstrict hWF a haX =
      functionValue (wellOrderRecUnion prec X rangeStepClass) a
        (mem_implies_isElement a X haX)
        (wellOrderRecUnion_isFunctionFrom hsetlike hstrict hWF rangeStep_isFunctionFromInto).2
        ((wellOrderRecUnion_domain_eq hsetlike hstrict hWF rangeStep_isFunctionFromInto).symm ▸ haX) := by
  dsimp [recUnionVal]

/-! ### Representation theorem -/

theorem representation_theorem_well_ordered_set {X prec : Class}
    (hX : IsElement X) (hWO : IsWellOrderingOn prec X) :
    ∃ (α : Class) (_ : IsOrdinal α) (f : Class),
      IsOrderIsomorphismFrom f X α (orderingStrictPart prec X) (membershipRelationOn α) := by
  let precStrict := orderingStrictPart prec X
  have hsegSub : ∀ a (_ha : a ∈ X), initialSegment precStrict X a ⊆ X :=
    fun a _ => initialSegment_subset precStrict X a
  have hsetlike := isSetLikeWellOrder_of_element hX hsegSub
  have hstrict := isStrictOrderingOn_orderingStrictPart hWO.1.1
  have hWF := isWellFoundedOn_orderingStrictPart hWO.1.1 hWO.2
  let f := wellOrderRecUnion precStrict X rangeStepClass
  let hF := wellOrderRecUnion_isFunctionFrom hsetlike hstrict hWF rangeStep_isFunctionFromInto
  let hdom := wellOrderRecUnion_domain_eq hsetlike hstrict hWF rangeStep_isFunctionFromInto
  let α := relationRange f
  have hαElem : IsElement α := replacement hF.2 (hdom.symm ▸ hX)
  have hαval_eq : ∀ a (haX : a ∈ X), ∀ w, w = functionValue f a (mem_implies_isElement a X haX) hF.2
      (hdom.symm ▸ haX) → w = recUnionVal hsetlike hstrict hWF a haX := by
    intro a haX w hw
    exact hw.trans (recUnionVal_eq_functionValue hsetlike hstrict hWF a haX).symm
  have hαtr : IsTransitiveClass α := by
    intro w hw z hz
    rcases (mem_relationRange_iff' f w).mp hw with ⟨a, ha, hwElem, hpair⟩
    have haX := hdom.symm ▸ (mem_relationDomain_iff' f a).mpr ⟨w, ha, hwElem, hpair⟩
    have hw_eq : w = recUnionVal hsetlike hstrict hWF a haX :=
      hαval_eq a haX w (functionValue_eq_of_mem f a w ha hwElem hF.2 (hdom.symm ▸ haX) hpair).symm
    rw [hw_eq, recUnion_value_eq_range_restrict hsetlike hstrict hWF a haX] at hz
    rcases (mem_relationRange_iff' (relRestrict f (initialSegment precStrict X a)) z).mp hz with
      ⟨b, hb, hzElem, hbw⟩
    have hbseg := (mem_relRestrict_iff' f (initialSegment precStrict X a) hb hzElem).mp hbw |>.2
    have hbF := (mem_relRestrict_iff' f (initialSegment precStrict X a) hb hzElem).mp hbw |>.1
    exact (mem_relationRange_iff' f z).mpr ⟨b, hb, hzElem, hbF⟩
  have hαsub : α ⊆ ordinals := by
    intro w hw
    rcases (mem_relationRange_iff' f w).mp hw with ⟨a, ha, hwElem, hpair⟩
    have haX := hdom.symm ▸ (mem_relationDomain_iff' f a).mpr ⟨w, ha, hwElem, hpair⟩
    have hw_eq : w = recUnionVal hsetlike hstrict hWF a haX :=
      hαval_eq a haX w (functionValue_eq_of_mem f a w ha hwElem hF.2 (hdom.symm ▸ haX) hpair).symm
    exact (mem_ordinals_iff' w).mpr (hw_eq ▸ recUnion_value_is_ordinal hsetlike hstrict hWF a haX)
  have hαOrd : IsOrdinal α := isOrdinal_of_transitive_members_ordinals hαElem hαtr hαsub
  refine ⟨α, hαOrd, f, ?_⟩
  have hfunα : IsFunctionFrom f X α := by
    refine ⟨fun p hp => ?_, hF.2, hdom⟩
    rcases (mem_cartesianProduct_iff' X universeClass p).mp (hF.1 hp) with
      ⟨x, y, hx, hy, heq, hxX, _⟩
    subst heq
    have hmem : memRelPair f x y hx hy := by dsimp [memRelPair]; exact hp
    have hyU := mem_universe_of_pair_mem hF hx hy hmem
    exact (mem_cartesianProduct_iff' X α (orderedPair x y hx hy)).mpr
      ⟨x, y, hx, hy, rfl, hxX, (mem_relationRange_iff' f y).mpr
        ⟨x, hx, mem_implies_isElement y universeClass hyU, hmem⟩⟩
  have hinj : IsInjective f := by
    intro x x' y hx hx' hy hmem hmem'
    let hxX := hdom.symm ▸ (mem_relationDomain_iff' f x).mpr ⟨y, hx, hy, hmem⟩
    let hx'X := hdom.symm ▸ (mem_relationDomain_iff' f x').mpr ⟨y, hx', hy, hmem'⟩
    have heq_val := (functionValue_eq_of_mem f x y hx hy hF.2 (hdom.symm ▸ hxX) hmem).trans
      (functionValue_eq_of_mem f x' y hx' hy hF.2 (hdom.symm ▸ hx'X) hmem').symm
    have heq_recVal : recUnionVal hsetlike hstrict hWF x hxX = recUnionVal hsetlike hstrict hWF x' hx'X := by
      dsimp only [f] at heq_val ⊢
      exact (recUnionVal_eq_functionValue hsetlike hstrict hWF x hxX).trans
        (heq_val.trans (recUnionVal_eq_functionValue hsetlike hstrict hWF x' hx'X).symm)
    refine Classical.byContradiction fun hne => ?_
    rcases hWO.1.2 hxX hx'X hne with hxx' | hx'x
    · rcases (isOrderingInducedBy_orderingStrictPart hWO.1.1).2.2 hxX hx'X |>.mp hxx' with hxx'strict | heq
      · have hxseg : x ∈ initialSegment precStrict X x' :=
          (mem_initialSegment_iff' precStrict X x' (hxX := hxX)).mpr
            ⟨(mem_implies_isElement x X hxX), (mem_implies_isElement x' X hx'X), hxx'strict⟩
        let fx := functionValue f x (mem_implies_isElement x X hxX) hF.2 (hdom.symm ▸ hxX)
        let hfx := (mem_functionValue_iff f x (mem_implies_isElement x X hxX) hF.2 (hdom.symm ▸ hxX)).1
        have hpair_fx : orderedPair x fx hx hfx ∈ f :=
          (mem_functionValue_iff f x (mem_implies_isElement x X hxX) hF.2 (hdom.symm ▸ hxX)).2
        have hlt : recUnionVal hsetlike hstrict hWF x hxX ∈ recUnionVal hsetlike hstrict hWF x' hx'X := by
          rw [recUnion_value_eq_range_restrict hsetlike hstrict hWF x' hx'X]
          exact (mem_relationRange_iff' (relRestrict f (initialSegment precStrict X x')) fx).mpr
            ⟨x, hx, hfx, (mem_relRestrict_iff' f (initialSegment precStrict X x') hx hfx).mpr
              ⟨hpair_fx, hxseg⟩⟩
        have heq_rec := heq_recVal
        exact not_mem_self_of_isOrdinal (recUnion_value_is_ordinal hsetlike hstrict hWF x' hx'X)
          (heq_rec ▸ hlt)
      · exact absurd heq hne
    · rcases (isOrderingInducedBy_orderingStrictPart hWO.1.1).2.2 hx'X hxX |>.mp hx'x with hx'xstrict | heq
      · have hx'seg : x' ∈ initialSegment precStrict X x :=
          (mem_initialSegment_iff' precStrict X x (hxX := hx'X)).mpr
            ⟨(mem_implies_isElement x' X hx'X), (mem_implies_isElement x X hxX), hx'xstrict⟩
        let fx' := functionValue f x' (mem_implies_isElement x' X hx'X) hF.2 (hdom.symm ▸ hx'X)
        let hfx' := (mem_functionValue_iff f x' (mem_implies_isElement x' X hx'X) hF.2 (hdom.symm ▸ hx'X)).1
        have hpair_fx' : orderedPair x' fx' hx' hfx' ∈ f :=
          (mem_functionValue_iff f x' (mem_implies_isElement x' X hx'X) hF.2 (hdom.symm ▸ hx'X)).2
        have hlt : recUnionVal hsetlike hstrict hWF x' hx'X ∈ recUnionVal hsetlike hstrict hWF x hxX := by
          rw [recUnion_value_eq_range_restrict hsetlike hstrict hWF x hxX]
          exact (mem_relationRange_iff' (relRestrict f (initialSegment precStrict X x)) fx').mpr
            ⟨x', hx', hfx', (mem_relRestrict_iff' f (initialSegment precStrict X x) hx' hfx').mpr
              ⟨hpair_fx', hx'seg⟩⟩
        have heq_rec := heq_recVal.symm
        exact not_mem_self_of_isOrdinal (recUnion_value_is_ordinal hsetlike hstrict hWF x hxX)
          (heq_rec ▸ hlt)
      · exact absurd heq.symm hne
  refine ⟨⟨hfunα, hinj, rfl⟩, hdom, ?_⟩
  intro a b haX hbX
  let ha := mem_implies_isElement a X haX
  let hb := mem_implies_isElement b X hbX
  let hadom := hdom.symm ▸ haX
  let bdom := hdom.symm ▸ hbX
  let fa := functionValue f a ha hF.2 hadom
  let fb := functionValue f b hb hF.2 bdom
  let hfa := (mem_functionValue_iff f a ha hF.2 hadom).1
  let hfb := (mem_functionValue_iff f b hb hF.2 bdom).1
  constructor
  · intro hab
    rcases (mem_orderingStrictPart_iff' prec X haX hbX).mp hab with ⟨habR, hneab⟩
    have hlt : recUnionVal hsetlike hstrict hWF a haX ∈ recUnionVal hsetlike hstrict hWF b hbX := by
      rw [recUnion_value_eq_range_restrict hsetlike hstrict hWF b hbX]
      exact (mem_relationRange_iff' (relRestrict f (initialSegment precStrict X b)) fa).mpr
        ⟨a, ha, hfa, (mem_relRestrict_iff' f (initialSegment precStrict X b) ha hfa).mpr
          ⟨(mem_functionValue_iff f a ha hF.2 hadom).2,
            (mem_initialSegment_iff' precStrict X b (hxX := haX)).mpr
              ⟨ha, hb, (mem_orderingStrictPart_iff' prec X haX hbX).mpr ⟨habR, hneab⟩⟩⟩⟩
    exact (mem_membershipRelationOn_iff' α
      (recUnionVal_mem_codomain hsetlike hstrict hWF a haX)
      (recUnionVal_mem_codomain hsetlike hstrict hWF b hbX)).mpr
      (recUnionVal_eq_functionValue hsetlike hstrict hWF a haX ▸
        recUnionVal_eq_functionValue hsetlike hstrict hWF b hbX ▸ hlt)
  · intro hmem
    rcases (mem_membershipRelationOn_iff' α
      (recUnionVal_mem_codomain hsetlike hstrict hWF a haX)
      (recUnionVal_mem_codomain hsetlike hstrict hWF b hbX)).mp hmem with ha_fb
    have ha_fb' : recUnionVal hsetlike hstrict hWF a haX ∈ recUnionVal hsetlike hstrict hWF b hbX :=
      recUnionVal_eq_functionValue hsetlike hstrict hWF a haX ▸
        recUnionVal_eq_functionValue hsetlike hstrict hWF b hbX ▸ ha_fb
    have hran : fa ∈ relationRange (relRestrict f (initialSegment precStrict X b)) :=
      recUnion_value_eq_range_restrict hsetlike hstrict hWF b hbX ▸ ha_fb'
    rcases (mem_relationRange_iff' (relRestrict f (initialSegment precStrict X b)) fa).mp hran with
      ⟨c, hc, hcval, hpairc⟩
    have hcX := initialSegment_subset precStrict X b c
      ((mem_relRestrict_iff' f (initialSegment precStrict X b) hc hcval).mp hpairc |>.2)
    have hcseg := (mem_relRestrict_iff' f (initialSegment precStrict X b) hc hcval).mp hpairc |>.2
    rcases (mem_initialSegment_iff' precStrict X b (hxX := hcX)).mp hcseg with ⟨_, _, hpaircb⟩
    have hc_eq_a : c = a :=
      hinj hc ha hcval
        ((mem_relRestrict_iff' f (initialSegment precStrict X b) hc hcval).mp hpairc |>.1)
        (mem_functionValue_iff f a ha hF.2 hadom).2
    rcases (mem_orderingStrictPart_iff' prec X hcX hbX).mp hpaircb with
      ⟨habR, hneab⟩
    subst hc_eq_a
    exact (mem_orderingStrictPart_iff' prec X haX hbX).mpr ⟨habR, hneab⟩

theorem representation_theorem_well_ordered_set_unique {X prec : Class}
    (_hX : IsElement X) (_hWO : IsWellOrderingOn prec X)
    (α β : Class) (hαOrd : IsOrdinal α) (hβOrd : IsOrdinal β)
    (f : Class) (g : Class)
    (hf : IsOrderIsomorphismFrom f X α (orderingStrictPart prec X) (membershipRelationOn α))
    (hg : IsOrderIsomorphismFrom g X β (orderingStrictPart prec X) (membershipRelationOn β)) :
    α = β := by
  by_cases heq : α = β
  · exact heq
  rcases ordinals_are_comparable α hαOrd β hβOrd with hαβ | hαeq | hβα
  · exact (no_ordinal_isomorphic_to_initial_segment β α hβOrd hαβ
      ⟨relationCompose (relationInverse g) f, orderIso_comp (orderIso_inverse hg) hf⟩).elim
  · exact absurd hαeq heq
  · exact (no_ordinal_isomorphic_to_initial_segment α β hαOrd hβα
      ⟨relationCompose (relationInverse f) g, orderIso_comp (orderIso_inverse hf) hg⟩).elim

end MkLib
