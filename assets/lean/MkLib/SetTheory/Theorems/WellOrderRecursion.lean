/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/WsW9YUAfqSR8ajsFk5mIq
-/

import MkLib.SetTheory.Axioms.Extensionality
import MkLib.SetTheory.Axioms.Pairing
import MkLib.SetTheory.Axioms.SchemaOfClassComprehension
import MkLib.SetTheory.Axioms.Union
import MkLib.SetTheory.Definitions.Numbers.NaturalNumber
import MkLib.SetTheory.Definitions.Recursion.WellOrderRecursionApproximation
import MkLib.SetTheory.Theorems.CartesianProductIsElement
import MkLib.SetTheory.Theorems.CorollaryProperRestrictionOrderIsomorphism
import MkLib.SetTheory.Theorems.OrderedPairCharacterization
import MkLib.SetTheory.Theorems.OrderedPairIsElement
import MkLib.SetTheory.Theorems.Replacement
import MkLib.SetTheory.Theorems.StrictOrderingAntireflexive
import MkLib.SetTheory.Theorems.SubsetOfElement
import MkLib.SetTheory.Definitions.PairsAndProducts.CartesianProduct
import MkLib.SetTheory.Definitions.Classes.ClassUnion
import MkLib.SetTheory.Definitions.Classes.EmptyClass
import MkLib.SetTheory.Definitions.Functions.FunctionFrom
import MkLib.SetTheory.Definitions.Functions.FunctionFromInto
import MkLib.SetTheory.Definitions.Classes.IndexedIntersection
import MkLib.SetTheory.Definitions.Classes.IndexedUnion
import MkLib.SetTheory.Definitions.Orderings.InitialSegment
import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Definitions.PairsAndProducts.PairClass
import MkLib.SetTheory.Definitions.Relations.RelationDomain
import MkLib.SetTheory.Definitions.Relations.RelationRange
import MkLib.SetTheory.Definitions.Orderings.StrictOrdering
import MkLib.SetTheory.Definitions.Classes.UniversalClass
import MkLib.SetTheory.Definitions.Orderings.WellFounded

namespace MkLib

/-! ### Approximations class and union -/

def wellOrderApproximationsFormula (v : Fin 4 → Class) : Prop :=
  IsWellOrderRecursionApproximation (v 1) (v 2) (v 3) (v 0) ∧ IsElement (v 0)

def wellOrderApproximationsParams (prec X G : Class) : Fin 3 → Class :=
  fun i => match i with | 0 => prec | 1 => X | 2 => G

theorem wellOrderApproximationsFormula_iff (prec X G h : Class) :
    wellOrderApproximationsFormula (Fin.cases h (wellOrderApproximationsParams prec X G)) ↔
      IsWellOrderRecursionApproximation prec X G h ∧ IsElement h := by
  simp only [wellOrderApproximationsFormula, wellOrderApproximationsParams, Fin.cases]
  exact Iff.rfl

noncomputable def wellOrderApproximationsClass (prec X G : Class) : Class :=
  Classical.choose
    (schemaOfClassComprehension (n := 3) wellOrderApproximationsFormula
      (wellOrderApproximationsParams prec X G))

theorem mem_wellOrderApproximationsClass_iff (prec X G h : Class) :
    h ∈ wellOrderApproximationsClass prec X G ↔
      wellOrderApproximationsFormula (Fin.cases h (wellOrderApproximationsParams prec X G)) ∧ IsElement h :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 3) wellOrderApproximationsFormula
      (wellOrderApproximationsParams prec X G)) h

theorem mem_wellOrderApproximationsClass_iff' (prec X G h : Class) :
    h ∈ wellOrderApproximationsClass prec X G ↔
      IsWellOrderRecursionApproximation prec X G h ∧ IsElement h := by
  rw [mem_wellOrderApproximationsClass_iff, wellOrderApproximationsFormula_iff]
  constructor
  · intro ⟨⟨happ, hElem⟩, _⟩
    exact ⟨happ, hElem⟩
  · intro ⟨happ, hElem⟩
    exact ⟨⟨happ, hElem⟩, hElem⟩

noncomputable def wellOrderRecUnion (prec X G : Class) : Class :=
  classUnion (wellOrderApproximationsClass prec X G)

theorem mem_wellOrderRecUnion_iff (prec X G p : Class) :
    p ∈ wellOrderRecUnion prec X G ↔
      ∃ h, h ∈ wellOrderApproximationsClass prec X G ∧ p ∈ h := by
  simpa [wellOrderRecUnion] using mem_classUnion_iff (wellOrderApproximationsClass prec X G) p

/-! ### Initial segment helpers -/

theorem initialSegment_subset (prec X a : Class) : initialSegment prec X a ⊆ X := by
  intro x hx
  exact (mem_initialSegment_iff prec X a x).mp hx |>.1.1

theorem initialSegment_trans {prec X a b c : Class} (ha : a ∈ X) (hstrict : IsStrictOrderingOn prec X)
    (hb : b ∈ initialSegment prec X a) (hc : c ∈ initialSegment prec X b) :
    c ∈ initialSegment prec X a := by
  have hbX : b ∈ X := initialSegment_subset prec X a b hb
  have hcX : c ∈ X := initialSegment_subset prec X b c hc
  rcases (mem_initialSegment_iff' prec X a (hxX := hbX)).mp hb with ⟨_, _, hab⟩
  rcases (mem_initialSegment_iff' prec X b (hxX := hcX)).mp hc with ⟨_, _, hbc⟩
  rcases strictOrdering_iff_antireflexive_transitive.mp hstrict with ⟨_, _, htrans⟩
  exact (mem_initialSegment_iff' prec X a (hxX := hcX)).mpr
    ⟨(mem_implies_isElement c X hcX), (mem_implies_isElement a X ha),
      htrans (mem_implies_isElement c X hcX) (mem_implies_isElement b X hbX)
        (mem_implies_isElement a X ha) hbc hab⟩

def isMinimalUnder (prec X a : Class) (_ha : a ∈ X) : Prop :=
  ∀ x, x ∈ initialSegment prec X a → False

theorem initialSegment_eq_empty_of_isMinimal {prec X a : Class} (ha : a ∈ X)
    (hmin : isMinimalUnder prec X a ha) :
    initialSegment prec X a = (∅ : Class) := by
  apply eq_emptyClass_iff_classHasNoMembers.mpr
  intro x hx
  exact hmin x hx

/-! ### Well-founded induction (salvaged) -/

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

private theorem ne_of_mem_initialSegment {prec X a₀ b : Class} (hstrict : IsStrictOrderingOn prec X)
    (ha₀ : a₀ ∈ X) (_hb : b ∈ X) (hbseg : b ∈ initialSegment prec X a₀) : b ≠ a₀ := by
  intro heq
  have hbseg' : a₀ ∈ initialSegment prec X a₀ := heq ▸ hbseg
  rcases (mem_initialSegment_iff' prec X a₀ (hxX := ha₀)).mp hbseg' with ⟨_, _, hp⟩
  rcases strictOrdering_iff_antireflexive_transitive.mp hstrict with ⟨_, hanti, _⟩
  exact hanti ha₀ hp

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

/-! ### Function helpers -/

theorem mem_relationDomain_of_isFunctionFrom {f X Y a y : Class}
    (_hf : IsFunctionInto f X Y) (ha : a ∈ X) (hy : y ∈ Y)
    (hmem : memRelPair f a y (mem_implies_isElement a X ha) (mem_implies_isElement y Y hy)) :
    a ∈ relationDomain f :=
  (mem_relationDomain_iff' f a).mpr
    ⟨y, mem_implies_isElement a X ha, mem_implies_isElement y Y hy, hmem⟩

private theorem isFunction_of_isFunctionInto {f X Y : Class} (hf : IsFunctionInto f X Y) :
    IsFunction f :=
  hf.2

private theorem isFunction_of_isFunctionFrom {f X Y : Class} (hf : IsFunctionFrom f X Y) :
    IsFunction f :=
  hf.2

private theorem graph_subset_domain_cartesianProduct_range {f X : Class}
    (hf : IsFunctionInto f X universeClass) :
    f ⊆ cartesianProduct (relationDomain f) (relationRange f) := by
  intro p hp
  rcases (mem_cartesianProduct_iff' X universeClass p).mp (hf.1 hp) with
    ⟨x, y, hx, hy, hp_eq, _, _⟩
  exact (mem_cartesianProduct_iff' (relationDomain f) (relationRange f) p).mpr
    ⟨x, y, hx, hy, hp_eq,
      (mem_relationDomain_iff' f x).mpr ⟨y, hx, hy, hp_eq ▸ hp⟩,
      (mem_relationRange_iff' f y).mpr ⟨x, hx, hy, hp_eq ▸ hp⟩⟩

private theorem memRelPair_transport_fst {G h₁ h₂ y : Class}
    (hrestr : h₁ = h₂) (hRel₁ : IsElement h₁) (hRel₂ : IsElement h₂) (hy : IsElement y)
    (hmem : memRelPair G h₁ y hRel₁ hy) :
    memRelPair G h₂ y hRel₂ hy := by
  subst hrestr
  simpa using hmem

private theorem mem_universe_of_pair_mem {f X x y : Class} (hf : IsFunctionInto f X universeClass)
    (hx : IsElement x) (hy : IsElement y) (hmem : memRelPair f x y hx hy) :
    y ∈ universeClass := by
  rcases (mem_cartesianProduct_iff' X universeClass (orderedPair x y hx hy)).mp (hf.1 hmem) with
    ⟨x', y', hx', hy', hp_eq, _, hyU⟩
  have ⟨rfl, rfl⟩ := (orderedPair_eq_iff hx hy hx' hy').mp hp_eq
  exact hyU

private theorem dom_mem_of_seg_mem {prec X h a c : Class}
    (hdown : IsDownwardClosedDomain prec X h) (ha : a ∈ relationDomain h)
    (hc : c ∈ initialSegment prec X a) :
    c ∈ relationDomain h :=
  hdown a ha c hc

private theorem approximation_output_at {prec X G h a : Class}
    (happ : IsWellOrderRecursionApproximation prec X G h) (ha : a ∈ relationDomain h) (haX : a ∈ X) :
    ∃ y, ∃ (hy : y ∈ universeClass),
      memRelPair h a y (mem_implies_isElement a X haX) (mem_implies_isElement y universeClass hy) := by
  rcases happ.2.2 a ha haX with ⟨y, hy, _, _, hmem⟩
  exact ⟨y, hy, hmem⟩

private theorem approximation_output_unique {prec X G h z y y' : Class}
    (happ : IsWellOrderRecursionApproximation prec X G h) (_hz : z ∈ relationDomain h) (hzX : z ∈ X)
    (hy : y ∈ universeClass) (hy' : y' ∈ universeClass)
    (hm : memRelPair h z y (mem_implies_isElement z X hzX) (mem_implies_isElement y universeClass hy))
    (hm' : memRelPair h z y' (mem_implies_isElement z X hzX) (mem_implies_isElement y' universeClass hy')) :
    y = y' := by
  rcases happ.1 with ⟨_, hfn⟩
  exact hfn (mem_implies_isElement z X hzX) (mem_implies_isElement y universeClass hy)
    (mem_implies_isElement y' universeClass hy') hm hm'

private theorem approximation_G_mem_at {prec X G h a : Class}
    (happ : IsWellOrderRecursionApproximation prec X G h) (ha : a ∈ relationDomain h) (haX : a ∈ X) :
    ∃ y, ∃ (hy : y ∈ universeClass) (hRel : IsElement (relRestrict h (initialSegment prec X a))),
      memRelPair G (relRestrict h (initialSegment prec X a)) y hRel
        (mem_implies_isElement y universeClass hy) := by
  rcases happ.2.2 a ha haX with ⟨y, hy, hRel, hGmem, _⟩
  exact ⟨y, hy, hRel, hGmem⟩

/-! ### Approximation agreement -/

theorem approximation_agree_on_domain {prec X G : Class}
    (_hsetlike : IsSetLikeWellOrder prec X) (hstrict : IsStrictOrderingOn prec X)
    (hWF : IsWellFoundedOn prec X) (hG : IsFunctionFromInto G universeClass universeClass)
    (h₁ h₂ : Class) (happ₁ : IsWellOrderRecursionApproximation prec X G h₁)
    (happ₂ : IsWellOrderRecursionApproximation prec X G h₂) (a y₁ y₂ : Class) (_haX : a ∈ X)
    (ha₁ : a ∈ relationDomain h₁) (ha₂ : a ∈ relationDomain h₂)
    (hy₁ : y₁ ∈ universeClass) (hy₂ : y₂ ∈ universeClass)
    (hmem₁ : memRelPair h₁ a y₁ (mem_implies_isElement a X _haX)
      (mem_implies_isElement y₁ universeClass hy₁))
    (hmem₂ : memRelPair h₂ a y₂ (mem_implies_isElement a X _haX)
      (mem_implies_isElement y₂ universeClass hy₂)) :
    y₁ = y₂ := by
  have hind :=
    wellFounded_induction hstrict hWF
      (P := fun z =>
        ∀ (w₁ w₂ : Class) (hzX : z ∈ X) (hz₁ : z ∈ relationDomain h₁) (hz₂ : z ∈ relationDomain h₂)
          (hw₁ : w₁ ∈ universeClass) (hw₂ : w₂ ∈ universeClass)
          (hm₁ : memRelPair h₁ z w₁ (mem_implies_isElement z X hzX)
            (mem_implies_isElement w₁ universeClass hw₁))
          (hm₂ : memRelPair h₂ z w₂ (mem_implies_isElement z X hzX)
            (mem_implies_isElement w₂ universeClass hw₂)),
          w₁ = w₂)
      (by
        intro z hzX hseg
        intro w₁ w₂ _ hz₁ hz₂ hw₁ hw₂ hm₁ hm₂
        rcases happ₁.2.2 z hz₁ hzX with ⟨yG₁, hyG₁, hRel₁', hG₁', hmem₁_at⟩
        rcases happ₂.2.2 z hz₂ hzX with ⟨yG₂, hyG₂, hRel₂', hG₂', hmem₂_at⟩
        have hw1_eq : w₁ = yG₁ :=
          approximation_output_unique happ₁ hz₁ hzX hw₁ hyG₁ hm₁ hmem₁_at
        have hw2_eq : w₂ = yG₂ :=
          approximation_output_unique happ₂ hz₂ hzX hw₂ hyG₂ hm₂ hmem₂_at
        let seg := initialSegment prec X z
        have hrestrEq : relRestrict h₁ seg = relRestrict h₂ seg := by
          apply extensionality
          intro p
          constructor <;> intro hp <;> rcases (mem_relRestrict_iff _ seg p).mp hp with ⟨hform, _⟩
          · rcases hform with ⟨b, y, hx, hy, rfl, hpb, hbseg⟩
            have hbX : b ∈ X := initialSegment_subset prec X z b hbseg
            have hb₁ := dom_mem_of_seg_mem happ₁.2.1 hz₁ hbseg
            have hb₂ := dom_mem_of_seg_mem happ₂.2.1 hz₂ hbseg
            rcases approximation_output_at happ₂ hb₂ hbX with ⟨y₂, hy₂, hpb₂⟩
            have hyU := mem_universe_of_pair_mem happ₁.1 hx hy hpb
            have heq := hseg b hbseg y y₂ hbX hb₁ hb₂ hyU hy₂ hpb hpb₂
            exact (mem_relRestrict_iff' h₂ seg _ _).mpr ⟨heq.symm ▸ hpb₂, hbseg⟩
          · rcases hform with ⟨b, y, hx, hy, rfl, hpb, hbseg⟩
            have hbX : b ∈ X := initialSegment_subset prec X z b hbseg
            have hb₁ := dom_mem_of_seg_mem happ₁.2.1 hz₁ hbseg
            have hb₂ := dom_mem_of_seg_mem happ₂.2.1 hz₂ hbseg
            rcases approximation_output_at happ₁ hb₁ hbX with ⟨y₁, hy₁, hpb₁⟩
            have hyU := mem_universe_of_pair_mem happ₂.1 hx hy hpb
            have heq := hseg b hbseg y₁ y hbX hb₁ hb₂ hy₁ hyU hpb₁ hpb
            exact (mem_relRestrict_iff' h₁ seg _ _).mpr ⟨heq ▸ hpb₁, hbseg⟩
        have hG₁_on_h₂ : memRelPair G (relRestrict h₂ seg) yG₁ hRel₂' (mem_implies_isElement yG₁ universeClass hyG₁) :=
          memRelPair_transport_fst hrestrEq hRel₁' hRel₂' (mem_implies_isElement yG₁ universeClass hyG₁) hG₁'
        have hRel₂_mem : relRestrict h₂ seg ∈ universeClass :=
          (mem_universeClass_iff_isElement _).mpr hRel₂'
        have heq := IsFunctionFromInto.unique_output hG hRel₂_mem hyG₁ hyG₂ hG₁_on_h₂ hG₂'
        have hw2_inv : yG₂ = w₂ := Eq.symm hw2_eq
        rw [hw1_eq, heq, hw2_inv])
  exact (hind a _haX) y₁ y₂ _haX ha₁ ha₂ hy₁ hy₂ hmem₁ hmem₂

theorem approximation_relRestrict_eq {prec X G : Class}
    (hsetlike : IsSetLikeWellOrder prec X) (hstrict : IsStrictOrderingOn prec X)
    (hWF : IsWellFoundedOn prec X) (hG : IsFunctionFromInto G universeClass universeClass)
    (h₁ h₂ : Class) (happ₁ : IsWellOrderRecursionApproximation prec X G h₁)
    (happ₂ : IsWellOrderRecursionApproximation prec X G h₂) (a : Class) (_haX : a ∈ X)
    (ha₁ : a ∈ relationDomain h₁) (ha₂ : a ∈ relationDomain h₂) :
    relRestrict h₁ (initialSegment prec X a) = relRestrict h₂ (initialSegment prec X a) := by
  let seg := initialSegment prec X a
  apply extensionality
  intro p
  constructor <;> intro hp <;> rcases (mem_relRestrict_iff _ seg p).mp hp with ⟨hform, _⟩
  · rcases hform with ⟨b, y, hx, hy, rfl, hpb, hbseg⟩
    have hbX : b ∈ X := initialSegment_subset prec X a b hbseg
    have hb₁ := dom_mem_of_seg_mem happ₁.2.1 ha₁ hbseg
    have hb₂ := dom_mem_of_seg_mem happ₂.2.1 ha₂ hbseg
    rcases approximation_output_at happ₂ hb₂ hbX with ⟨y₂, hy₂, hpb₂⟩
    have hyU := mem_universe_of_pair_mem happ₁.1 hx hy hpb
    have heq := approximation_agree_on_domain hsetlike hstrict hWF hG h₁ h₂ happ₁ happ₂ b y y₂ hbX hb₁ hb₂ hyU hy₂ hpb hpb₂
    exact (mem_relRestrict_iff' h₂ seg _ _).mpr ⟨heq.symm ▸ hpb₂, hbseg⟩
  · rcases hform with ⟨b, y, hx, hy, rfl, hpb, hbseg⟩
    have hbX : b ∈ X := initialSegment_subset prec X a b hbseg
    have hb₁ := dom_mem_of_seg_mem happ₁.2.1 ha₁ hbseg
    have hb₂ := dom_mem_of_seg_mem happ₂.2.1 ha₂ hbseg
    rcases approximation_output_at happ₁ hb₁ hbX with ⟨y₁, hy₁, hpb₁⟩
    have hyU := mem_universe_of_pair_mem happ₂.1 hx hy hpb
    have heq := approximation_agree_on_domain hsetlike hstrict hWF hG h₁ h₂ happ₁ happ₂ b y₁ y hbX hb₁ hb₂ hy₁ hyU hpb₁ hpb
    exact (mem_relRestrict_iff' h₁ seg _ _).mpr ⟨heq ▸ hpb₁, hbseg⟩

theorem approximation_is_set {prec X G h : Class}
    (happ : IsWellOrderRecursionApproximation prec X G h) (hdom : IsElement (relationDomain h)) :
    IsElement h := by
  have hran := replacement (isFunction_of_isFunctionInto happ.1) hdom
  exact subset_of_element (isElement_cartesianProduct (relationDomain h) (relationRange h) hdom hran)
    (graph_subset_domain_cartesianProduct_range happ.1)

/-! ### Singleton-graph helpers -/

private theorem pairClass_self_isElement (p : Class) (hp : IsElement p) :
    IsElement (pairClass p p) :=
  isElement_pairClass p p hp hp

private theorem mem_pairClass_self_iff (p w : Class) (hp : IsElement p) :
    w ∈ pairClass p p ↔ w = p := by
  rw [mem_pairClass_iff']
  constructor
  · rintro ⟨hor, _⟩
    rcases hor with hor | hor <;> exact hor
  · intro heq
    subst heq
    exact ⟨Or.inl rfl, hp⟩

private theorem relationDomain_pairClass_self {x y : Class} (hx : IsElement x) (hy : IsElement y)
    (hpa : IsElement (orderedPair x y hx hy)) :
    relationDomain (pairClass (orderedPair x y hx hy) (orderedPair x y hx hy)) = pairClass x x := by
  let p := orderedPair x y hx hy
  apply extensionality
  intro z
  constructor
  · intro hz
    rw [mem_relationDomain_iff'] at hz
    obtain ⟨w, hz', hw, hm⟩ := hz
    rw [mem_pairClass_self_iff p _ hpa] at hm
    have heq : orderedPair z w hz' hw = orderedPair x y hx hy := by simpa [p] using hm
    obtain ⟨hz_eq, _⟩ := orderedPair_eq_components hz' hw hx hy heq
    rw [hz_eq]
    exact mem_pairClass_left x x hx
  · intro hzxx
    rw [mem_pairClass_iff'] at hzxx
    have hz_eq : z = x := by rcases hzxx.1 with h | h <;> exact h
    rw [hz_eq]
    rw [mem_relationDomain_iff']
    refine ⟨y, hx, hy, ?_⟩
    dsimp [memRelPair]
    rw [mem_pairClass_self_iff (orderedPair x y hx hy) _ hpa]

private theorem isFunction_pairClass_self {p : Class} (hp : IsElement p) : IsFunction (pairClass p p) := by
  intro x y y' hx hy hy' hm hm'
  rw [mem_pairClass_self_iff p _ hp] at hm hm'
  have heq : orderedPair x y hx hy = orderedPair x y' hx hy' := hm.trans hm'.symm
  exact (orderedPair_eq_components hx hy hx hy' heq).2

private theorem isFunctionInto_singletonGraph {X x y : Class} (hx : IsElement x) (hy : IsElement y)
    (hXx : x ∈ X) (hyU : y ∈ universeClass) (hpa : IsElement (orderedPair x y hx hy)) :
    IsFunctionInto (pairClass (orderedPair x y hx hy) (orderedPair x y hx hy)) X universeClass := by
  let p := orderedPair x y hx hy
  refine ⟨?_, isFunction_pairClass_self hpa⟩
  intro q hq
  rw [mem_pairClass_self_iff p _ hpa] at hq
  subst hq
  exact (mem_cartesianProduct_iff' X universeClass _).mpr ⟨x, y, hx, hy, rfl, hXx, hyU⟩

private theorem relRestrict_initialSegment_empty {prec X h a : Class}
    (hseg : initialSegment prec X a = (∅ : Class)) :
    relRestrict h (initialSegment prec X a) = (∅ : Class) := by
  apply eq_emptyClass_iff_classHasNoMembers.mpr
  intro p hp
  rcases (mem_relRestrict_iff _ _ p).mp hp with ⟨hform, hpseg⟩
  rcases hform with ⟨x, y, hx, hy, rfl, _, hxseg⟩
  have : x ∈ (∅ : Class) := hseg ▸ hxseg
  exact not_mem_emptyClass x this

private theorem memRelPair_singletonGraph {x y : Class} (hx : IsElement x) (hy : IsElement y)
    (hpa : IsElement (orderedPair x y hx hy)) :
    memRelPair (pairClass (orderedPair x y hx hy) (orderedPair x y hx hy)) x y hx hy := by
  dsimp [memRelPair]
  rw [mem_pairClass_self_iff (orderedPair x y hx hy) _ hpa]

private theorem minimal_singleton_approximation {prec X G a y : Class}
    (hXa : a ∈ X) (hy : y ∈ universeClass)
    (hG : memRelPair G (∅ : Class) y isElement_emptyClass (mem_implies_isElement y universeClass hy))
    (hseg : initialSegment prec X a = (∅ : Class)) :
    IsWellOrderRecursionApproximation prec X G
      (pairClass (orderedPair a y (mem_implies_isElement a X hXa) (mem_implies_isElement y universeClass hy))
        (orderedPair a y (mem_implies_isElement a X hXa) (mem_implies_isElement y universeClass hy))) := by
  let hx := mem_implies_isElement a X hXa
  let hy' := mem_implies_isElement y universeClass hy
  let p := orderedPair a y hx hy'
  let hpa := isElement_orderedPair a y hx hy'
  refine ⟨isFunctionInto_singletonGraph hx hy' hXa hy hpa, ?_, ?_⟩
  · intro b _hb c _hc
    rw [mem_relationDomain_iff'] at _hb
    obtain ⟨w, hb', hw, hm⟩ := _hb
    rw [mem_pairClass_self_iff p _ hpa] at hm
    have heq : orderedPair b w hb' hw = orderedPair a y hx hy' := by simpa [p] using hm
    obtain ⟨hb_eq, _⟩ := orderedPair_eq_components hb' hw hx hy' heq
    rw [hb_eq] at _hc
    rw [hseg] at _hc
    exact absurd _hc (not_mem_emptyClass c)
  · intro z hz hzX
    rw [mem_relationDomain_iff'] at hz
    obtain ⟨w, hz', hw, hm⟩ := hz
    rw [mem_pairClass_self_iff p _ hpa] at hm
    have heq : orderedPair z w hz' hw = orderedPair a y hx hy' := by simpa [p] using hm
    obtain ⟨hz_eq, _⟩ := orderedPair_eq_components hz' hw hx hy' heq
    have hseg_z : initialSegment prec X z = (∅ : Class) := by
      rw [hz_eq]
      exact hseg
    have hRelEmpty : IsElement (relRestrict (pairClass p p) (initialSegment prec X z)) := by
      rw [relRestrict_initialSegment_empty hseg_z]
      exact isElement_emptyClass
    have hrestr_eq : relRestrict (pairClass p p) (initialSegment prec X z) = (∅ : Class) :=
      relRestrict_initialSegment_empty hseg_z
    have hG' : memRelPair G (relRestrict (pairClass p p) (initialSegment prec X z)) y
        hRelEmpty (mem_implies_isElement y universeClass hy) :=
      memRelPair_transport_fst hrestr_eq.symm isElement_emptyClass hRelEmpty
        (mem_implies_isElement y universeClass hy) hG
    exact ⟨y, hy, hRelEmpty, hG', hz_eq ▸ memRelPair_singletonGraph hx hy' hpa⟩

private theorem approximationAlong_exists {prec X G : Class} (_ : Class) (seg : Class)
    (ih : ∀ b (_hb : b ∈ seg), ∃ h, h ∈ wellOrderApproximationsClass prec X G ∧ b ∈ relationDomain h)
    (b : Class) :
    ∃ h, (b ∈ seg ∧ h ∈ wellOrderApproximationsClass prec X G ∧ b ∈ relationDomain h) ∨
      (b ∉ seg ∧ h = (∅ : Class)) := by
  classical
  by_cases hb : ∃ hb' : b ∈ seg, True
  · rcases hb with ⟨hb', _⟩
    rcases ih b hb' with ⟨h, hmem, hdom⟩
    refine ⟨h, Or.inl ⟨hb', hmem, hdom⟩⟩
  · refine ⟨∅, Or.inr ⟨?_, rfl⟩⟩
    intro hb'
    exact hb ⟨hb', trivial⟩

private noncomputable def approximationAlong {prec X G a : Class} (seg : Class)
    (ih : ∀ b (_hb : b ∈ seg), ∃ h, h ∈ wellOrderApproximationsClass prec X G ∧ b ∈ relationDomain h)
    (b : Class) : Class :=
  Classical.choose (approximationAlong_exists (prec := prec) (X := X) (G := G) a seg ih b)

private theorem approximationAlong_spec_seg {prec X G a : Class} (seg : Class)
    (ih : ∀ b (_hb : b ∈ seg), ∃ h, h ∈ wellOrderApproximationsClass prec X G ∧ b ∈ relationDomain h)
    {b : Class} (hb : b ∈ seg) :
    approximationAlong (prec := prec) (X := X) (G := G) (a := a) seg ih b ∈ wellOrderApproximationsClass prec X G ∧
      b ∈ relationDomain (approximationAlong (prec := prec) (X := X) (G := G) (a := a) seg ih b) := by
  dsimp [approximationAlong]
  rcases Classical.choose_spec (approximationAlong_exists (prec := prec) (X := X) (G := G) a seg ih b) with
    hAnd | ⟨hnot, _⟩
  · exact ⟨hAnd.2.1, hAnd.2.2⟩
  · exact absurd hb hnot

private theorem mem_approximationUnion_iff {prec X G a : Class} (seg : Class)
    (ih : ∀ b (_hb : b ∈ seg), ∃ h, h ∈ wellOrderApproximationsClass prec X G ∧ b ∈ relationDomain h)
    (p : Class) :
    p ∈ indexedUnion (fun b => b ∈ seg) (approximationAlong (prec := prec) (X := X) (G := G) (a := a) seg ih) ↔
      ∃ b, b ∈ seg ∧ p ∈ approximationAlong (prec := prec) (X := X) (G := G) (a := a) seg ih b := by
  simpa using mem_indexedUnion_iff' (fun b => b ∈ seg) (approximationAlong (prec := prec) (X := X) (G := G) (a := a) seg ih) p

private theorem not_mem_initialSegment_self {prec X a : Class} (hstrict : IsStrictOrderingOn prec X)
    (ha : a ∈ X) : a ∉ initialSegment prec X a := by
  intro hseg
  exact ne_of_mem_initialSegment hstrict ha ha hseg rfl

private theorem relRestrict_subset_relation {f S : Class} : relRestrict f S ⊆ f := by
  intro p hp
  rcases (mem_relRestrict_iff f S p).mp hp with ⟨hform, _⟩
  rcases hform with ⟨x, y, hx, hy, rfl, hmem, _⟩
  exact hmem

private theorem isElement_relRestrict_of_approximation {prec X G h a : Class}
    (_happ : IsWellOrderRecursionApproximation prec X G h) (hElem : IsElement h)
    (_hsetlike : IsSetLikeWellOrder prec X) (_haX : a ∈ X) :
    IsElement (relRestrict h (initialSegment prec X a)) :=
  subset_of_element hElem (relRestrict_subset_relation (f := h) (S := initialSegment prec X a))

private theorem mem_empty_universeClass : (∅ : Class) ∈ universeClass :=
  (mem_universeClass_iff_isElement _).mpr isElement_emptyClass

private noncomputable def approximationUnion (prec X G seg : Class)
    (ih : ∀ b (_hb : b ∈ seg), ∃ h, h ∈ wellOrderApproximationsClass prec X G ∧ b ∈ relationDomain h) : Class :=
  indexedUnion (fun b => b ∈ seg) (approximationAlong (prec := prec) (X := X) (G := G) (a := seg) seg ih)

private theorem mem_approximationUnion_iff' {prec X G seg : Class}
    (ih : ∀ b (_hb : b ∈ seg), ∃ h, h ∈ wellOrderApproximationsClass prec X G ∧ b ∈ relationDomain h)
    (p : Class) :
    p ∈ approximationUnion prec X G seg ih ↔
      ∃ b, b ∈ seg ∧ p ∈ approximationAlong (prec := prec) (X := X) (G := G) (a := seg) seg ih b := by
  simpa [approximationUnion] using
    mem_approximationUnion_iff (prec := prec) (X := X) (G := G) (a := seg) seg ih p

private theorem exists_mem_initialSegment_of_not_minimal {prec X a : Class} (ha : a ∈ X)
    (hnotmin : ¬isMinimalUnder prec X a ha) : ∃ b, b ∈ initialSegment prec X a := by
  refine Classical.byContradiction fun hempty => hnotmin ?_
  intro x hx
  exact hempty ⟨x, hx⟩

private theorem initialSegment_mem_trans {prec X a : Class} (ha : a ∈ X)
    (hstrict : IsStrictOrderingOn prec X) {b c : Class}
    (hb : b ∈ initialSegment prec X a) (hc : c ∈ initialSegment prec X b) :
    c ∈ initialSegment prec X a :=
  initialSegment_trans ha hstrict hb hc

private theorem approximationAlong_is_approximation {prec X G seg : Class}
    (ih : ∀ b (_hb : b ∈ seg), ∃ h, h ∈ wellOrderApproximationsClass prec X G ∧ b ∈ relationDomain h)
    {b : Class} (hb : b ∈ seg) :
    IsWellOrderRecursionApproximation prec X G
      (approximationAlong (prec := prec) (X := X) (G := G) (a := seg) seg ih b) := by
  rcases (mem_wellOrderApproximationsClass_iff' prec X G
      (approximationAlong (prec := prec) (X := X) (G := G) (a := seg) seg ih b)).mp
    (approximationAlong_spec_seg (prec := prec) (X := X) (G := G) (a := seg) seg ih hb).1 with
    ⟨happ, _⟩
  exact happ

private theorem approximationAlong_is_set {prec X G seg : Class}
    (ih : ∀ b (_hb : b ∈ seg), ∃ h, h ∈ wellOrderApproximationsClass prec X G ∧ b ∈ relationDomain h)
    {b : Class} (hb : b ∈ seg) :
    IsElement (approximationAlong (prec := prec) (X := X) (G := G) (a := seg) seg ih b) := by
  rcases (mem_wellOrderApproximationsClass_iff' prec X G
      (approximationAlong (prec := prec) (X := X) (G := G) (a := seg) seg ih b)).mp
    (approximationAlong_spec_seg (prec := prec) (X := X) (G := G) (a := seg) seg ih hb).1 with
    ⟨_, hElem⟩
  exact hElem

private theorem approximationUnion_agree_outputs {prec X G seg : Class}
    (hsetlike : IsSetLikeWellOrder prec X) (hstrict : IsStrictOrderingOn prec X)
    (hWF : IsWellFoundedOn prec X) (hG : IsFunctionFromInto G universeClass universeClass)
    (ih : ∀ b (_hb : b ∈ seg), ∃ h, h ∈ wellOrderApproximationsClass prec X G ∧ b ∈ relationDomain h)
    {b b' z y₁ y₂ : Class} (hb : b ∈ seg) (hb' : b' ∈ seg) (hzX : z ∈ X)
    (hz₁ : z ∈ relationDomain (approximationAlong (prec := prec) (X := X) (G := G) (a := seg) seg ih b))
    (hz₂ : z ∈ relationDomain (approximationAlong (prec := prec) (X := X) (G := G) (a := seg) seg ih b'))
    (hy₁ : y₁ ∈ universeClass) (hy₂ : y₂ ∈ universeClass)
    (hmem₁ : memRelPair (approximationAlong (prec := prec) (X := X) (G := G) (a := seg) seg ih b) z y₁
      (mem_implies_isElement z X hzX) (mem_implies_isElement y₁ universeClass hy₁))
    (hmem₂ : memRelPair (approximationAlong (prec := prec) (X := X) (G := G) (a := seg) seg ih b') z y₂
      (mem_implies_isElement z X hzX) (mem_implies_isElement y₂ universeClass hy₂)) :
    y₁ = y₂ :=
  approximation_agree_on_domain hsetlike hstrict hWF hG
    (approximationAlong (prec := prec) (X := X) (G := G) (a := seg) seg ih b)
    (approximationAlong (prec := prec) (X := X) (G := G) (a := seg) seg ih b')
    (approximationAlong_is_approximation ih hb) (approximationAlong_is_approximation ih hb')
    z y₁ y₂ hzX hz₁ hz₂ hy₁ hy₂ hmem₁ hmem₂

private theorem mem_seg_of_mem_dom_relRestrict_approximationUnion {prec X G seg : Class}
    (ih : ∀ b (_hb : b ∈ seg), ∃ h, h ∈ wellOrderApproximationsClass prec X G ∧ b ∈ relationDomain h)
    {z : Class} (hzdom : z ∈ relationDomain (relRestrict (approximationUnion prec X G seg ih) seg)) :
    z ∈ seg := by
  rw [mem_relationDomain_iff'] at hzdom
  obtain ⟨w, hz', hw, hm⟩ := hzdom
  rcases (mem_relRestrict_iff' (approximationUnion prec X G seg ih) seg hz' hw).mp hm with ⟨_, hzseg⟩
  exact hzseg

private theorem isFunctionFrom_relRestrict_approximationUnion {prec X G seg : Class}
    (hsegSub : seg ⊆ X) (hsetlike : IsSetLikeWellOrder prec X)
    (hstrict : IsStrictOrderingOn prec X) (hWF : IsWellFoundedOn prec X)
    (hG : IsFunctionFromInto G universeClass universeClass)
    (ih : ∀ b (_hb : b ∈ seg), ∃ h, h ∈ wellOrderApproximationsClass prec X G ∧ b ∈ relationDomain h) :
    IsFunctionInto (relRestrict (approximationUnion prec X G seg ih) seg) X universeClass := by
  refine ⟨?_, ?_⟩
  · intro p hp
    rcases (mem_relRestrict_iff (approximationUnion prec X G seg ih) seg p).mp hp with ⟨hform, _⟩
    rcases hform with ⟨x, y, hx, hy, rfl, hmU, hxseg⟩
    rcases (mem_approximationUnion_iff' ih (orderedPair x y hx hy)).mp hmU with ⟨b, hb, hm⟩
    have hxX : x ∈ X := hsegSub x hxseg
    have hyU := mem_universe_of_pair_mem (approximationAlong_is_approximation ih hb).1 hx hy hm
    exact (mem_cartesianProduct_iff' X universeClass (orderedPair x y hx hy)).mpr
      ⟨x, y, hx, hy, rfl, hxX, hyU⟩
  · intro x y y' hx hy hy' hm hm'
    rcases (mem_relRestrict_iff' (approximationUnion prec X G seg ih) seg hx hy).mp hm with ⟨hmU, hxseg⟩
    rcases (mem_relRestrict_iff' (approximationUnion prec X G seg ih) seg hx hy').mp hm' with ⟨hmU', _⟩
    rcases (mem_approximationUnion_iff' ih (orderedPair x y hx hy)).mp hmU with ⟨b, hb, hm⟩
    rcases (mem_approximationUnion_iff' ih (orderedPair x y' hx hy')).mp hmU' with ⟨b', hb', hm'⟩
    have hxX : x ∈ X := hsegSub x hxseg
    have hz₁ : x ∈ relationDomain (approximationAlong (prec := prec) (X := X) (G := G) (a := seg) seg ih b) :=
      (mem_relationDomain_iff' _ x).mpr ⟨y, hx, hy, hm⟩
    have hz₂ : x ∈ relationDomain (approximationAlong (prec := prec) (X := X) (G := G) (a := seg) seg ih b') :=
      (mem_relationDomain_iff' _ x).mpr ⟨y', hx, hy', hm'⟩
    have hyU := mem_universe_of_pair_mem (approximationAlong_is_approximation ih hb).1 hx hy hm
    have hy'U := mem_universe_of_pair_mem (approximationAlong_is_approximation ih hb').1 hx hy' hm'
    exact approximationUnion_agree_outputs hsetlike hstrict hWF hG ih hb hb' hxX hz₁ hz₂ hyU hy'U hm hm'

private theorem relationDomain_relRestrict_approximationUnion_subset_seg {prec X G seg : Class}
    (ih : ∀ b (_hb : b ∈ seg), ∃ h, h ∈ wellOrderApproximationsClass prec X G ∧ b ∈ relationDomain h) :
    relationDomain (relRestrict (approximationUnion prec X G seg ih) seg) ⊆ seg := by
  intro z hz
  exact mem_seg_of_mem_dom_relRestrict_approximationUnion ih hz

private theorem isElement_approximationUnion {prec X G seg : Class}
    (hsegElem : IsElement seg) (hsegSub : seg ⊆ X)
    (hsetlike : IsSetLikeWellOrder prec X) (hstrict : IsStrictOrderingOn prec X)
    (hWF : IsWellFoundedOn prec X) (hG : IsFunctionFromInto G universeClass universeClass)
    (ih : ∀ b (_hb : b ∈ seg), ∃ h, h ∈ wellOrderApproximationsClass prec X G ∧ b ∈ relationDomain h) :
    IsElement (relRestrict (approximationUnion prec X G seg ih) seg) := by
  let u := relRestrict (approximationUnion prec X G seg ih) seg
  have hf := isFunctionFrom_relRestrict_approximationUnion hsegSub hsetlike hstrict hWF hG ih
  have hdom : IsElement (relationDomain u) :=
    subset_of_element hsegElem (relationDomain_relRestrict_approximationUnion_subset_seg ih)
  have hran := replacement hf.2 hdom
  exact subset_of_element (isElement_cartesianProduct (relationDomain u) (relationRange u) hdom hran)
    (graph_subset_domain_cartesianProduct_range hf)

private theorem seg_eq_initialSegment_subset {prec X a : Class} {seg : Class}
    (hseg : seg = initialSegment prec X a) : seg ⊆ X := by
  intro z hz
  rw [hseg] at hz
  exact initialSegment_subset prec X a z hz

private theorem mem_seg_of_mem_initialSegment_seg {prec X a z c : Class} (ha : a ∈ X)
    (hstrict : IsStrictOrderingOn prec X) {seg : Class} (hseg : seg = initialSegment prec X a)
    (hz : z ∈ seg) (hc : c ∈ initialSegment prec X z) : c ∈ seg := by
  rw [hseg]
  exact initialSegment_mem_trans ha hstrict (hseg ▸ hz) hc

private theorem relationDomain_relRestrict_approximationUnion_eq_seg {prec X G seg : Class}
    (hsegSub : seg ⊆ X)
    (ih : ∀ b (_hb : b ∈ seg), ∃ h, h ∈ wellOrderApproximationsClass prec X G ∧ b ∈ relationDomain h) :
    relationDomain (relRestrict (approximationUnion prec X G seg ih) seg) = seg := by
  apply extensionality
  intro z
  constructor
  · intro hz
    exact mem_seg_of_mem_dom_relRestrict_approximationUnion ih hz
  · intro hz
    rcases approximationAlong_spec_seg (prec := prec) (X := X) (G := G) (a := seg) seg ih hz with ⟨_, hzdom⟩
    rcases approximation_output_at (approximationAlong_is_approximation ih hz) hzdom (hsegSub z hz) with
      ⟨y, hy, hmem⟩
    let hx := mem_implies_isElement z X (hsegSub z hz)
    let hy' := mem_implies_isElement y universeClass hy
    refine (mem_relationDomain_iff' (relRestrict (approximationUnion prec X G seg ih) seg) z).mpr
      ⟨y, hx, hy', (mem_relRestrict_iff' (approximationUnion prec X G seg ih) seg hx hy').mpr
        ⟨(mem_approximationUnion_iff' ih (orderedPair z y hx hy')).mpr ⟨z, hz, hmem⟩, hz⟩⟩

private theorem relRestrict_relRestrict_approximationUnion_eq_approximationAlong {prec X G a seg : Class}
    (ha : a ∈ X) (hstrict : IsStrictOrderingOn prec X)
    (hsetlike : IsSetLikeWellOrder prec X) (hWF : IsWellFoundedOn prec X)
    (hG : IsFunctionFromInto G universeClass universeClass)
    (hseg : seg = initialSegment prec X a)
    (ih : ∀ b (_hb : b ∈ seg), ∃ h, h ∈ wellOrderApproximationsClass prec X G ∧ b ∈ relationDomain h)
    {z : Class} (hz : z ∈ seg) :
    relRestrict (relRestrict (approximationUnion prec X G seg ih) seg) (initialSegment prec X z) =
      relRestrict (approximationAlong (prec := prec) (X := X) (G := G) (a := seg) seg ih z)
        (initialSegment prec X z) := by
  let u := relRestrict (approximationUnion prec X G seg ih) seg
  let h_z := approximationAlong (prec := prec) (X := X) (G := G) (a := seg) seg ih z
  let seg_z := initialSegment prec X z
  let hsegSub := seg_eq_initialSegment_subset hseg
  apply extensionality
  intro p
  constructor
  · intro hp
    rcases (mem_relRestrict_iff u seg_z p).mp hp with ⟨hform, _⟩
    rcases (relRestrictFormulaFor_iff u seg_z p).mp hform with ⟨x, y, hx, hy, rfl, hmem, hpseg_z⟩
    dsimp [u] at hmem
    have hpair := (mem_relRestrict_iff' (approximationUnion prec X G seg ih) seg hx hy).mp hmem
    have hxseg' : x ∈ seg := hpair.2
    have hxX : x ∈ X := hsegSub x hxseg'
    have hxz : x ∈ seg_z := hpseg_z
    rcases (mem_approximationUnion_iff' ih (orderedPair x y hx hy)).mp hpair.1 with ⟨b, hb, hpb⟩
    have hxdom_b : x ∈ relationDomain (approximationAlong (prec := prec) (X := X) (G := G) (a := seg) seg ih b) :=
      (mem_relationDomain_iff' _ x).mpr ⟨y, hx, hy, hpb⟩
    have hzdom : z ∈ relationDomain h_z :=
      (approximationAlong_spec_seg (prec := prec) (X := X) (G := G) (a := seg) seg ih hz).2
    have hxdom_z : x ∈ relationDomain h_z :=
      dom_mem_of_seg_mem (approximationAlong_is_approximation ih hz).2.1 hzdom hxz
    rcases approximation_output_at (approximationAlong_is_approximation ih hz) hxdom_z hxX with ⟨y', hy', hpb_z⟩
    have hyU : y ∈ universeClass := mem_universe_of_pair_mem (approximationAlong_is_approximation ih hb).1 hx hy hpb
    have heq := approximationUnion_agree_outputs hsetlike hstrict hWF hG ih hb hz hxX hxdom_b hxdom_z hyU hy' hpb hpb_z
    exact (mem_relRestrict_iff' h_z seg_z hx hy).mpr ⟨heq ▸ hpb_z, hxz⟩
  · intro hp
    rcases (mem_relRestrict_iff h_z seg_z p).mp hp with ⟨hform, _⟩
    rcases (relRestrictFormulaFor_iff h_z seg_z p).mp hform with ⟨x, y, hx, hy, rfl, hmem, hpseg_z⟩
    have hxseg' : x ∈ seg := by
      rw [hseg]
      exact initialSegment_mem_trans ha hstrict (hseg ▸ hz) hpseg_z
    exact (mem_relRestrict_iff' u seg_z hx hy).mpr
      ⟨(mem_relRestrict_iff' (approximationUnion prec X G seg ih) seg hx hy).mpr
        ⟨(mem_approximationUnion_iff' ih (orderedPair x y hx hy)).mpr ⟨z, hz, hmem⟩, hxseg'⟩, hpseg_z⟩

private theorem relRestrict_approximationUnion_is_approximation {prec X G a seg : Class}
    (ha : a ∈ X) (hseg : seg = initialSegment prec X a)
    (hsetlike : IsSetLikeWellOrder prec X) (hstrict : IsStrictOrderingOn prec X)
    (hWF : IsWellFoundedOn prec X) (hG : IsFunctionFromInto G universeClass universeClass)
    (ih : ∀ b (_hb : b ∈ seg), ∃ h, h ∈ wellOrderApproximationsClass prec X G ∧ b ∈ relationDomain h) :
    IsWellOrderRecursionApproximation prec X G (relRestrict (approximationUnion prec X G seg ih) seg) := by
  let u := relRestrict (approximationUnion prec X G seg ih) seg
  let hsegSub := seg_eq_initialSegment_subset hseg
  refine ⟨isFunctionFrom_relRestrict_approximationUnion hsegSub hsetlike hstrict hWF hG ih, ?_, ?_⟩
  · intro b hb c hc
    have hbseg := mem_seg_of_mem_dom_relRestrict_approximationUnion ih hb
    rcases (mem_relationDomain_iff' u b).mp hb with ⟨y, bElem, hy', hm⟩
    dsimp [u] at hm
    rcases (mem_relRestrict_iff' (approximationUnion prec X G seg ih) seg bElem hy').mp hm with ⟨hmU, _⟩
    rcases (mem_approximationUnion_iff' ih (orderedPair b y bElem hy')).mp hmU with ⟨idx, hidx, hpb⟩
    have hbdom' : b ∈ relationDomain (approximationAlong (prec := prec) (X := X) (G := G) (a := seg) seg ih idx) :=
      (mem_relationDomain_iff' _ b).mpr ⟨y, bElem, hy', hpb⟩
    have hcseg : c ∈ seg := mem_seg_of_mem_initialSegment_seg ha hstrict hseg hbseg hc
    have hcdom' := dom_mem_of_seg_mem (approximationAlong_is_approximation ih hidx).2.1 hbdom' hc
    rcases approximation_output_at (approximationAlong_is_approximation ih hidx) hcdom' (hsegSub c hcseg) with
      ⟨y', hy', hmem'⟩
    let hc' := mem_implies_isElement c X (hsegSub c hcseg)
    let hy'' := mem_implies_isElement y' universeClass hy'
    refine (mem_relationDomain_iff' u c).mpr ⟨y', hc', hy'',
      (mem_relRestrict_iff' (approximationUnion prec X G seg ih) seg hc' hy'').mpr
        ⟨(mem_approximationUnion_iff' ih (orderedPair c y' hc' hy'')).mpr ⟨idx, hidx, hmem'⟩, hcseg⟩⟩
  · intro z hz hzX
    have hzseg : z ∈ seg := mem_seg_of_mem_dom_relRestrict_approximationUnion ih hz
    rcases approximationAlong_spec_seg (prec := prec) (X := X) (G := G) (a := seg) seg ih hzseg with ⟨_, hzdom⟩
    rcases (approximationAlong_is_approximation ih hzseg).2.2 z hzdom (hsegSub z hzseg) with
      ⟨y, hy, hRel_z, hGmem_z, hmem_z⟩
    have heq := relRestrict_relRestrict_approximationUnion_eq_approximationAlong ha hstrict hsetlike hWF hG hseg ih hzseg
    have hRelElem : IsElement (relRestrict u (initialSegment prec X z)) := heq ▸ hRel_z
    let hz' := mem_implies_isElement z X (hsegSub z hzseg)
    let hy' := mem_implies_isElement y universeClass hy
    have hrestrEq := heq.symm
    exact ⟨y, hy, hRelElem,
      memRelPair_transport_fst hrestrEq hRel_z hRelElem hy' hGmem_z,
      (mem_relRestrict_iff' (approximationUnion prec X G seg ih) seg hz' hy').mpr
        ⟨(mem_approximationUnion_iff' ih (orderedPair z y hz' hy')).mpr ⟨z, hzseg, hmem_z⟩, hzseg⟩⟩

private theorem not_mem_initialSegment_of_mem_initialSegment {prec X a z : Class}
    (hstrict : IsStrictOrderingOn prec X) (ha : a ∈ X) (hzseg : z ∈ initialSegment prec X a) :
    a ∉ initialSegment prec X z := by
  intro hza
  have hz := initialSegment_mem_trans ha hstrict hzseg hza
  exact not_mem_initialSegment_self hstrict ha hz

private theorem relRestrict_binaryUnion_hpre_seg {prec X hpre a y seg : Class}
    (_hstrict : IsStrictOrderingOn prec X) (ha : a ∈ X)
    (_hf : IsFunctionInto hpre X universeClass) (hpreElem : IsElement hpre) (hy : y ∈ universeClass)
    (hana : a ∉ seg) :
    relRestrict (binaryUnion hpre
      (pairClass (orderedPair a y (mem_implies_isElement a X ha)
        (mem_implies_isElement y universeClass hy))
        (orderedPair a y (mem_implies_isElement a X ha)
          (mem_implies_isElement y universeClass hy))))
      seg = relRestrict hpre seg := by
  let hx := mem_implies_isElement a X ha
  let hy' := mem_implies_isElement y universeClass hy
  let p := orderedPair a y hx hy'
  let hpa := isElement_orderedPair a y hx hy'
  let sg := pairClass p p
  let h := binaryUnion hpre sg
  let sgElem := pairClass_self_isElement p hpa
  apply extensionality
  intro q
  constructor
  · intro hq
    rcases (mem_relRestrict_iff h seg q).mp hq with ⟨hform, _⟩
    rcases (relRestrictFormulaFor_iff h seg q).mp hform with ⟨b, w, hb, hw, rfl, hmem, hbseg⟩
    have hbne : b ≠ a := by
      intro heq
      subst heq
      exact hana hbseg
    rcases (mem_binaryUnion_iff hpre sg (orderedPair b w hb hw) hpreElem sgElem).mp hmem with hor | hor
    · exact (mem_relRestrict_iff' hpre seg hb hw).mpr ⟨hor, hbseg⟩
    · rw [mem_pairClass_self_iff p (orderedPair b w hb hw) hpa] at hor
      have heq : orderedPair b w hb hw = p := by simpa [p] using hor
      obtain ⟨hb_eq, _⟩ := orderedPair_eq_components hb hw hx hy' heq
      exact absurd hb_eq hbne
  · intro hq
    rcases (mem_relRestrict_iff hpre seg q).mp hq with ⟨hform, _⟩
    rcases (relRestrictFormulaFor_iff hpre seg q).mp hform with ⟨b, w, hb, hw, rfl, hmem, hbseg⟩
    exact (mem_relRestrict_iff' h seg hb hw).mpr
      ⟨(mem_binaryUnion_iff hpre sg _ hpreElem sgElem).mpr (Or.inl hmem), hbseg⟩

private theorem relRestrict_binaryUnion_hpre_singleton {prec X hpre a y : Class}
    (hstrict : IsStrictOrderingOn prec X) (ha : a ∈ X)
    (hf : IsFunctionInto hpre X universeClass) (hpreElem : IsElement hpre) (hy : y ∈ universeClass) :
    relRestrict (binaryUnion hpre
      (pairClass (orderedPair a y (mem_implies_isElement a X ha)
        (mem_implies_isElement y universeClass hy))
        (orderedPair a y (mem_implies_isElement a X ha)
          (mem_implies_isElement y universeClass hy))))
      (initialSegment prec X a) =
      relRestrict hpre (initialSegment prec X a) :=
  relRestrict_binaryUnion_hpre_seg hstrict ha hf hpreElem hy (not_mem_initialSegment_self hstrict ha)

private theorem binaryUnion_extend_singleton_approximation {prec X G hpre a y : Class}
    (hstrict : IsStrictOrderingOn prec X) (ha : a ∈ X)
    (happ : IsWellOrderRecursionApproximation prec X G hpre) (hpreElem : IsElement hpre)
    (hnotdom : a ∉ relationDomain hpre)
    (hdomSeg : initialSegment prec X a ⊆ relationDomain hpre)
    (hdomSub : relationDomain hpre ⊆ initialSegment prec X a)
    (hy : y ∈ universeClass)
    (hRelElem : IsElement (relRestrict hpre (initialSegment prec X a)))
    (hG : memRelPair G (relRestrict hpre (initialSegment prec X a)) y hRelElem
      (mem_implies_isElement y universeClass hy)) :
    IsWellOrderRecursionApproximation prec X G
      (binaryUnion hpre
        (pairClass (orderedPair a y (mem_implies_isElement a X ha)
            (mem_implies_isElement y universeClass hy))
          (orderedPair a y (mem_implies_isElement a X ha)
            (mem_implies_isElement y universeClass hy)))) := by
  let hx := mem_implies_isElement a X ha
  let hy' := mem_implies_isElement y universeClass hy
  let p := orderedPair a y hx hy'
  let hpa := isElement_orderedPair a y hx hy'
  let sg := pairClass p p
  let h := binaryUnion hpre sg
  let sgElem := pairClass_self_isElement p hpa
  have hrestrEq := relRestrict_binaryUnion_hpre_singleton hstrict ha happ.1 hpreElem hy
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro q hq
      rcases (mem_binaryUnion_iff hpre sg q hpreElem sgElem).mp hq with hqpre | hqsg
      · exact happ.1.1 hqpre
      · rw [mem_pairClass_self_iff p q hpa] at hqsg
        subst hqsg
        exact (mem_cartesianProduct_iff' X universeClass p).mpr ⟨a, y, hx, hy', rfl, ha, hy⟩
    · intro x y₁ y₂ hx₁ hy₁ hy₂ hm₁ hm₂
      rcases (mem_binaryUnion_iff hpre sg _ hpreElem sgElem).mp hm₁ with hm₁ | hm₁ <;>
        rcases (mem_binaryUnion_iff hpre sg _ hpreElem sgElem).mp hm₂ with hm₂ | hm₂
      · exact happ.1.2 hx₁ hy₁ hy₂ hm₁ hm₂
      · rw [mem_pairClass_self_iff p (orderedPair x y₂ hx₁ hy₂) hpa] at hm₂
        have hx_eq := (orderedPair_eq_components hx₁ hy₂ hx hy' hm₂).1
        have hdom : a ∈ relationDomain hpre := hx_eq ▸ (mem_relationDomain_iff' hpre x).mpr ⟨y₁, hx₁, hy₁, hm₁⟩
        exact absurd hdom hnotdom
      · rw [mem_pairClass_self_iff p (orderedPair x y₁ hx₁ hy₁) hpa] at hm₁
        have hx_eq := (orderedPair_eq_components hx₁ hy₁ hx hy' hm₁).1
        have hdom : a ∈ relationDomain hpre := hx_eq ▸ (mem_relationDomain_iff' hpre x).mpr ⟨y₂, hx₁, hy₂, hm₂⟩
        exact absurd hdom hnotdom
      · exact isFunction_pairClass_self hpa hx₁ hy₁ hy₂ hm₁ hm₂
  · intro b hb c hc
    by_cases hbpre : b ∈ relationDomain hpre
    · have hcpre := dom_mem_of_seg_mem happ.2.1 hbpre hc
      rcases (mem_relationDomain_iff' hpre c).mp hcpre with ⟨w, hcElem, hw, hm⟩
      refine (mem_relationDomain_iff' h c).mpr ⟨w, hcElem, hw, ?_⟩
      exact (mem_binaryUnion_iff hpre sg _ hpreElem sgElem).mpr (Or.inl hm)
    · have hba : b = a := by
        rcases (mem_relationDomain_iff' h b).mp hb with ⟨w, hbElem, hw, hm⟩
        rcases (mem_binaryUnion_iff hpre sg _ hpreElem sgElem).mp hm with hor | hor
        · exact absurd ((mem_relationDomain_iff' hpre b).mpr ⟨w, hbElem, hw, hor⟩) hbpre
        · rw [mem_pairClass_self_iff p (orderedPair b w hbElem hw) hpa] at hor
          exact (orderedPair_eq_components hbElem hw hx hy' (by simpa [p] using hor)).1
      subst hba
      have hcpre := hdomSeg c hc
      rcases (mem_relationDomain_iff' hpre c).mp hcpre with ⟨w, hcElem, hw, hm⟩
      refine (mem_relationDomain_iff' h c).mpr ⟨w, hcElem, hw, ?_⟩
      exact (mem_binaryUnion_iff hpre sg _ hpreElem sgElem).mpr (Or.inl hm)
  · intro z hz hzX
    by_cases hzpre : z ∈ relationDomain hpre
    · rcases happ.2.2 z hzpre hzX with ⟨w, hw, hRel, hGw, hzw⟩
      have hzseg : z ∈ initialSegment prec X a := hdomSub z hzpre
      have hrestrSeg := relRestrict_binaryUnion_hpre_seg hstrict ha happ.1 hpreElem hy
        (not_mem_initialSegment_of_mem_initialSegment hstrict ha hzseg)
      have hRel' : IsElement (relRestrict h (initialSegment prec X z)) := hrestrSeg ▸ hRel
      have hGw' := memRelPair_transport_fst hrestrSeg.symm hRel hRel' (mem_implies_isElement w universeClass hw) hGw
      have hzw' := (mem_binaryUnion_iff hpre sg _ hpreElem sgElem).mpr (Or.inl hzw)
      exact ⟨w, hw, hRel', hGw', hzw'⟩
    · have hz_eq : z = a := by
        rcases (mem_relationDomain_iff' h z).mp hz with ⟨w, hz', hw, hm⟩
        rcases (mem_binaryUnion_iff hpre sg _ hpreElem sgElem).mp hm with hor | hor
        · exact absurd ((mem_relationDomain_iff' hpre z).mpr ⟨w, hz', hw, hor⟩) hzpre
        · rw [mem_pairClass_self_iff p (orderedPair z w hz' hw) hpa] at hor
          exact (orderedPair_eq_components hz' hw hx hy' (by simpa [p] using hor)).1
      rcases hz_eq
      have hRelA : IsElement (relRestrict h (initialSegment prec X a)) := hrestrEq ▸ hRelElem
      have hGw' := memRelPair_transport_fst hrestrEq.symm hRelElem hRelA hy' hG
      have hmem_a : memRelPair h a y hx hy' :=
        (mem_binaryUnion_iff hpre sg _ hpreElem sgElem).mpr
          (Or.inr ((mem_pairClass_self_iff p p hpa).mpr rfl))
      exact ⟨y, hy, hRelA, hGw', hmem_a⟩

private theorem mem_wellOrderRecUnion_of_mem_approximation {prec X G h p : Class}
    (hmem : h ∈ wellOrderApproximationsClass prec X G) (hp : p ∈ h) :
    p ∈ wellOrderRecUnion prec X G :=
  (mem_wellOrderRecUnion_iff prec X G p).mpr ⟨h, hmem, hp⟩

private theorem relRestrict_wellOrderRecUnion_eq_approximation {prec X G a h : Class}
    (hsetlike : IsSetLikeWellOrder prec X) (hstrict : IsStrictOrderingOn prec X)
    (hWF : IsWellFoundedOn prec X) (hG : IsFunctionFromInto G universeClass universeClass)
    (happ : IsWellOrderRecursionApproximation prec X G h) (hmem : h ∈ wellOrderApproximationsClass prec X G)
    (ha : a ∈ relationDomain h) :
    relRestrict (wellOrderRecUnion prec X G) (initialSegment prec X a) =
      relRestrict h (initialSegment prec X a) := by
  let F := wellOrderRecUnion prec X G
  let seg := initialSegment prec X a
  apply extensionality
  intro p
  constructor
  · intro hp
    rcases (mem_relRestrict_iff F seg p).mp hp with ⟨hform, _⟩
    rcases (relRestrictFormulaFor_iff F seg p).mp hform with ⟨b, y, hx, hy, rfl, hmemF, hbseg⟩
    have hbX : b ∈ X := initialSegment_subset prec X a b hbseg
    have hbdom := dom_mem_of_seg_mem happ.2.1 ha hbseg
    rcases approximation_output_at happ hbdom hbX with ⟨y₀, hy₀, hpb₀⟩
    rcases (mem_wellOrderRecUnion_iff prec X G (orderedPair b y hx hy)).mp hmemF with
      ⟨h', h'mem, hmem'⟩
    rcases (mem_wellOrderApproximationsClass_iff' prec X G h').mp h'mem with ⟨happ', _⟩
    have hbdom' := (mem_relationDomain_iff' h' b).mpr ⟨y, hx, hy, hmem'⟩
    have hyU := mem_universe_of_pair_mem happ'.1 hx hy hmem'
    let hxB := mem_implies_isElement b X hbX
    let hyU' := mem_implies_isElement y universeClass hyU
    have hmem'RP : memRelPair h' b y hxB hyU' := hmem'
    have heq := approximation_agree_on_domain hsetlike hstrict hWF hG h h' happ happ' b y₀ y hbX hbdom hbdom' hy₀ hyU hpb₀ hmem'RP
    exact (mem_relRestrict_iff' h seg hx hy).mpr ⟨heq ▸ hpb₀, hbseg⟩
  · intro hp
    rcases (mem_relRestrict_iff h seg p).mp hp with ⟨hform, _⟩
    rcases (relRestrictFormulaFor_iff h seg p).mp hform with ⟨b, y, hx, hy, rfl, hpb, hbseg⟩
    exact (mem_relRestrict_iff' F seg hx hy).mpr
      ⟨mem_wellOrderRecUnion_of_mem_approximation hmem hpb, hbseg⟩

/-! ### Existence and union theorems -/

theorem exists_approximation_at {prec X G a : Class}
    (hsetlike : IsSetLikeWellOrder prec X) (hstrict : IsStrictOrderingOn prec X)
    (hWF : IsWellFoundedOn prec X) (hG : IsFunctionFromInto G universeClass universeClass)
    (haX : a ∈ X) :
    ∃ h, h ∈ wellOrderApproximationsClass prec X G ∧ a ∈ relationDomain h := by
  have h :=
    wellFounded_induction hstrict hWF
      (P := fun a => ∃ h, h ∈ wellOrderApproximationsClass prec X G ∧ a ∈ relationDomain h)
      (by
        intro a haX ih
        by_cases hmin : isMinimalUnder prec X a haX
        · let seg := initialSegment prec X a
          have hseg : seg = (∅ : Class) := initialSegment_eq_empty_of_isMinimal haX hmin
          obtain ⟨y, hy, hGmem⟩ := IsFunctionFromInto.obtain_pair_mem hG mem_empty_universeClass
          let hx := mem_implies_isElement a X haX
          let hy' := mem_implies_isElement y universeClass hy
          let p := orderedPair a y hx hy'
          let hpa := isElement_orderedPair a y hx hy'
          let h := pairClass p p
          have happ : IsWellOrderRecursionApproximation prec X G h :=
            minimal_singleton_approximation haX hy hGmem hseg
          have hdomElem : IsElement (relationDomain h) := by
            rw [relationDomain_pairClass_self hx hy' hpa]
            exact isElement_pairClass a a hx hx
          have hElem := approximation_is_set happ hdomElem
          refine ⟨h, (mem_wellOrderApproximationsClass_iff' prec X G h).mpr ⟨happ, hElem⟩, ?_⟩
          rw [relationDomain_pairClass_self hx hy' hpa]
          exact mem_pairClass_left a a hx
        · rcases exists_mem_initialSegment_of_not_minimal haX hmin with ⟨_, _⟩
          let seg := initialSegment prec X a
          have hseg : seg = initialSegment prec X a := rfl
          have hsegSub := initialSegment_subset prec X a
          have hsegElem := hsetlike a haX
          let hpre := relRestrict (approximationUnion prec X G seg ih) seg
          have hpre_app := relRestrict_approximationUnion_is_approximation haX hseg hsetlike hstrict hWF hG ih
          have hpreElem := isElement_approximationUnion hsegElem hsegSub hsetlike hstrict hWF hG ih
          have hdomEq := relationDomain_relRestrict_approximationUnion_eq_seg hsegSub ih
          have hnotdom : a ∉ relationDomain hpre := by
            rw [hdomEq]
            exact not_mem_initialSegment_self hstrict haX
          have hRelElem := isElement_relRestrict_of_approximation hpre_app hpreElem hsetlike haX
          rcases IsFunctionFromInto.obtain_pair_mem hG ((mem_universeClass_iff_isElement _).mpr hRelElem) with
            ⟨y, hy, hGmem⟩
          let hx := mem_implies_isElement a X haX
          let hy' := mem_implies_isElement y universeClass hy
          let p := orderedPair a y hx hy'
          let hpa := isElement_orderedPair a y hx hy'
          let sg := pairClass p p
          let h := binaryUnion hpre sg
          let sgElem := pairClass_self_isElement p hpa
          have happ := binaryUnion_extend_singleton_approximation hstrict haX hpre_app hpreElem hnotdom
            (by intro c hc; rw [hdomEq]; exact hc)
            (by intro z hz; rw [hdomEq] at hz; exact hz)
            hy hRelElem hGmem
          have hdomPreElem : IsElement (relationDomain hpre) :=
            subset_of_element hsegElem (relationDomain_relRestrict_approximationUnion_subset_seg ih)
          have hdomSgElem : IsElement (relationDomain sg) := by
            rw [relationDomain_pairClass_self hx hy' hpa]
            exact isElement_pairClass a a hx hx
          have hdomBin : IsElement (binaryUnion (relationDomain hpre) (relationDomain sg)) := by
            simpa [binaryUnion] using
              isElement_classUnion (pairClass (relationDomain hpre) (relationDomain sg))
                (isElement_pairClass (relationDomain hpre) (relationDomain sg) hdomPreElem hdomSgElem)
          have hdomElem : IsElement (relationDomain h) :=
            subset_of_element hdomBin (by
                intro z hz
                rcases (mem_relationDomain_iff' h z).mp hz with ⟨w, hz', hw, hm⟩
                rcases (mem_binaryUnion_iff hpre sg _ hpreElem sgElem).mp hm with hor | hor
                · exact (mem_binaryUnion_iff (relationDomain hpre) (relationDomain sg) z hdomPreElem hdomSgElem).mpr
                    (Or.inl ((mem_relationDomain_iff' hpre z).mpr ⟨w, hz', hw, hor⟩))
                · rw [mem_pairClass_self_iff p (orderedPair z w hz' hw) hpa] at hor
                  obtain ⟨hz_eq, _⟩ := orderedPair_eq_components hz' hw hx hy' hor
                  rw [hz_eq]
                  exact (mem_binaryUnion_iff (relationDomain hpre) (relationDomain sg) a hdomPreElem hdomSgElem).mpr
                    (Or.inr (by rw [relationDomain_pairClass_self hx hy' hpa]; exact mem_pairClass_left a a hx)))
          have hElem := approximation_is_set happ hdomElem
          refine ⟨h, (mem_wellOrderApproximationsClass_iff' prec X G h).mpr ⟨happ, hElem⟩, ?_⟩
          exact (mem_relationDomain_iff' h a).mpr ⟨y, hx, hy',
            (mem_binaryUnion_iff hpre sg _ hpreElem sgElem).mpr
              (Or.inr ((mem_pairClass_self_iff p p hpa).mpr rfl))⟩)
  exact h a haX

theorem isElement_relRestrict_wellOrderRecUnion {prec X G a : Class}
    (hsetlike : IsSetLikeWellOrder prec X) (hstrict : IsStrictOrderingOn prec X)
    (hWF : IsWellFoundedOn prec X) (hG : IsFunctionFromInto G universeClass universeClass)
    (haX : a ∈ X) :
    IsElement (relRestrict (wellOrderRecUnion prec X G) (initialSegment prec X a)) := by
  rcases exists_approximation_at hsetlike hstrict hWF hG haX with ⟨h, hmem, ha⟩
  rcases (mem_wellOrderApproximationsClass_iff' prec X G h).mp hmem with ⟨happ, hElem⟩
  rw [relRestrict_wellOrderRecUnion_eq_approximation hsetlike hstrict hWF hG happ hmem ha]
  exact isElement_relRestrict_of_approximation happ hElem hsetlike haX

theorem wellOrderRecUnion_isFunctionInto {prec X G : Class}
    (hsetlike : IsSetLikeWellOrder prec X) (hstrict : IsStrictOrderingOn prec X)
    (hWF : IsWellFoundedOn prec X) (hG : IsFunctionFromInto G universeClass universeClass) :
    IsFunctionInto (wellOrderRecUnion prec X G) X universeClass := by
  let F := wellOrderRecUnion prec X G
  refine ⟨?_, ?_⟩
  · intro p hp
    rcases (mem_wellOrderRecUnion_iff prec X G p).mp hp with ⟨h, hmem, hp'⟩
    rcases (mem_wellOrderApproximationsClass_iff' prec X G h).mp hmem with ⟨happ, _⟩
    exact happ.1.1 hp'
  · dsimp [IsFunction]
    intro x y y' hx hy hy'Elem hm hm'
    rcases (mem_wellOrderRecUnion_iff prec X G (orderedPair x y hx hy)).mp hm with ⟨h, hmem, hmU⟩
    rcases (mem_wellOrderRecUnion_iff prec X G (orderedPair x y' hx hy'Elem)).mp hm' with
      ⟨h', h'mem, hmU'⟩
    rcases (mem_wellOrderApproximationsClass_iff' prec X G h).mp hmem with ⟨happ, _⟩
    rcases (mem_wellOrderApproximationsClass_iff' prec X G h').mp h'mem with ⟨happ', _⟩
    rcases (mem_cartesianProduct_iff' X universeClass (orderedPair x y hx hy)).mp (happ.1.1 hmU) with
      ⟨x₀, y₀, hx₀, hy₀, heq, hxX₀, _⟩
    have hxX : x ∈ X := (orderedPair_eq_iff hx hy hx₀ hy₀).mp heq |>.1 ▸ hxX₀
    have hyU := mem_universe_of_pair_mem happ.1 hx hy hmU
    have hy'U := mem_universe_of_pair_mem happ'.1 hx hy'Elem hmU'
    have hxdom := (mem_relationDomain_iff' h x).mpr ⟨y, hx, hy, hmU⟩
    have hxdom' := (mem_relationDomain_iff' h' x).mpr ⟨y', hx, hy'Elem, hmU'⟩
    exact approximation_agree_on_domain hsetlike hstrict hWF hG h h' happ happ' x y y' hxX hxdom hxdom' hyU hy'U hmU hmU'

theorem wellOrderRecUnion_domain_eq {prec X G : Class}
    (hsetlike : IsSetLikeWellOrder prec X) (hstrict : IsStrictOrderingOn prec X)
    (hWF : IsWellFoundedOn prec X) (hG : IsFunctionFromInto G universeClass universeClass) :
    relationDomain (wellOrderRecUnion prec X G) = X := by
  let F := wellOrderRecUnion prec X G
  apply extensionality
  intro z
  constructor
  · intro hz
    rcases (mem_relationDomain_iff' F z).mp hz with ⟨w, hz', hw, hm⟩
    rcases (mem_wellOrderRecUnion_iff prec X G (orderedPair z w hz' hw)).mp hm with ⟨h, hmem, hp⟩
    rcases (mem_wellOrderApproximationsClass_iff' prec X G h).mp hmem with ⟨happ, _⟩
    rcases (mem_cartesianProduct_iff' X universeClass (orderedPair z w hz' hw)).mp (happ.1.1 hp) with
      ⟨x, y, hx', hy', heq, hxX, _⟩
    obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hz' hw hx' hy').mp heq
    exact hxX
  · intro hzX
    rcases exists_approximation_at hsetlike hstrict hWF hG hzX with ⟨h, hmem, hzdom⟩
    rcases (mem_wellOrderApproximationsClass_iff' prec X G h).mp hmem with ⟨happ, _⟩
    rcases approximation_output_at happ hzdom hzX with ⟨y, hy, hm⟩
    let hx := mem_implies_isElement z X hzX
    let hy' := mem_implies_isElement y universeClass hy
    exact (mem_relationDomain_iff' F z).mpr ⟨y, hx, hy', mem_wellOrderRecUnion_of_mem_approximation hmem hm⟩

theorem wellOrderRecUnion_isFunctionFrom {prec X G : Class}
    (hsetlike : IsSetLikeWellOrder prec X) (hstrict : IsStrictOrderingOn prec X)
    (hWF : IsWellFoundedOn prec X) (hG : IsFunctionFromInto G universeClass universeClass) :
    IsFunctionFrom (wellOrderRecUnion prec X G) X universeClass :=
  let h := wellOrderRecUnion_isFunctionInto hsetlike hstrict hWF hG
  ⟨h.1, h.2, wellOrderRecUnion_domain_eq hsetlike hstrict hWF hG⟩

theorem wellOrderRecUnion_equation {prec X G : Class}
    (hsetlike : IsSetLikeWellOrder prec X) (hstrict : IsStrictOrderingOn prec X)
    (hWF : IsWellFoundedOn prec X) (hG : IsFunctionFromInto G universeClass universeClass)
    (a : Class) (haX : a ∈ X) :
    ∃ y, ∃ (hy : y ∈ universeClass),
      ∃ (hRel : IsElement (relRestrict (wellOrderRecUnion prec X G) (initialSegment prec X a))),
        memRelPair G (relRestrict (wellOrderRecUnion prec X G) (initialSegment prec X a)) y hRel
          (mem_implies_isElement y universeClass hy) ∧
        memRelPair (wellOrderRecUnion prec X G) a y (mem_implies_isElement a X haX)
          (mem_implies_isElement y universeClass hy) := by
  let F := wellOrderRecUnion prec X G
  let seg := initialSegment prec X a
  rcases exists_approximation_at hsetlike hstrict hWF hG haX with ⟨h, hInClass, ha⟩
  rcases (mem_wellOrderApproximationsClass_iff' prec X G h).mp hInClass with ⟨happ, hElem⟩
  rcases happ.2.2 a ha haX with ⟨y, hy, hRelH, hGmem, hpair⟩
  have hRelF : IsElement (relRestrict F seg) := by
    rw [relRestrict_wellOrderRecUnion_eq_approximation hsetlike hstrict hWF hG happ hInClass ha]
    exact isElement_relRestrict_of_approximation happ hElem hsetlike haX
  have hGmemF := memRelPair_transport_fst
    (relRestrict_wellOrderRecUnion_eq_approximation hsetlike hstrict hWF hG happ hInClass ha).symm
    hRelH hRelF (mem_implies_isElement y universeClass hy) hGmem
  refine ⟨y, hy, hRelF, hGmemF, ?_⟩
  exact mem_wellOrderRecUnion_of_mem_approximation hInClass hpair

private theorem relRestrict_recursion_functions_eq {prec X G f a : Class}
    (hsetlike : IsSetLikeWellOrder prec X) (hstrict : IsStrictOrderingOn prec X)
    (hWF : IsWellFoundedOn prec X) (hG : IsFunctionFromInto G universeClass universeClass)
    (hf : IsFunctionFrom f X universeClass) (_hdom : relationDomain f = X)
    (heq : ∀ a (_ha : a ∈ X),
      ∃ y, ∃ (hy : y ∈ universeClass),
        ∃ (hRel : IsElement (relRestrict f (initialSegment prec X a))),
          memRelPair G (relRestrict f (initialSegment prec X a)) y hRel
            (mem_implies_isElement y universeClass hy) ∧
          memRelPair f a y (mem_implies_isElement a X _ha) (mem_implies_isElement y universeClass hy))
    (_haX : a ∈ X)
    (ih : ∀ b (_hb : b ∈ initialSegment prec X a),
      relRestrict f (initialSegment prec X b) = relRestrict (wellOrderRecUnion prec X G) (initialSegment prec X b)) :
    relRestrict f (initialSegment prec X a) =
      relRestrict (wellOrderRecUnion prec X G) (initialSegment prec X a) := by
  let F := wellOrderRecUnion prec X G
  let seg := initialSegment prec X a
  apply extensionality
  intro p
  constructor
  · intro hp
    rcases (mem_relRestrict_iff f seg p).mp hp with ⟨hform, _⟩
    rcases (relRestrictFormulaFor_iff f seg p).mp hform with ⟨b, w, hx, hy, rfl, hfw, hbseg⟩
    have hbX : b ∈ X := initialSegment_subset prec X a b hbseg
    have hrestrEq := ih b hbseg
    rcases heq b hbX with ⟨wH, hyH, hRelf, hGf, hfmem⟩
    have hyU := mem_universe_of_pair_mem hf.toInto hx hy hfw
    let hwy := mem_implies_isElement w universeClass hyU
    let hwyH := mem_implies_isElement wH universeClass hyH
    have hw_eq := hf.2 hx hwy hwyH hfw hfmem
    rcases wellOrderRecUnion_equation hsetlike hstrict hWF hG b hbX with
      ⟨w₀, hy₀, hRelF, hGmemF, hmemF⟩
    have hRelF' := hrestrEq ▸ hRelf
    have hRelUniv := (mem_universeClass_iff_isElement _).mpr hRelF'
    have hGf' := memRelPair_transport_fst hrestrEq hRelf hRelF'
      (mem_implies_isElement wH universeClass hyH) hGf
    have hG_eq := IsFunctionFromInto.unique_output hG hRelUniv hy₀ hyH hGmemF hGf'
    exact (mem_relRestrict_iff' F seg hx hy).mpr
      ⟨memRelPair_of_y_eq (hG_eq.trans hw_eq.symm) hmemF, hbseg⟩
  · intro hp
    rcases (mem_relRestrict_iff F seg p).mp hp with ⟨hform, _⟩
    rcases (relRestrictFormulaFor_iff F seg p).mp hform with ⟨b, w, hx, hy, rfl, hFw, hbseg⟩
    have hbX : b ∈ X := initialSegment_subset prec X a b hbseg
    rcases wellOrderRecUnion_equation hsetlike hstrict hWF hG b hbX with ⟨w', hy', hRelF, hGmemF, hmemF⟩
    rcases heq b hbX with ⟨w₀, hy₀, hRelf, hGf, hfmem⟩
    have hFfun := wellOrderRecUnion_isFunctionFrom hsetlike hstrict hWF hG
    have hyU := mem_universe_of_pair_mem hFfun.toInto hx hy hFw
    let hwy := mem_implies_isElement w universeClass hyU
    let hy'Elem := mem_implies_isElement w' universeClass hy'
    have hw_eq := hFfun.2 hx hwy hy'Elem hFw hmemF
    have hrestrEq := ih b hbseg
    have hRelOnF := hrestrEq ▸ hRelf
    have hRelUniv := (mem_universeClass_iff_isElement _).mpr hRelOnF
    have hGfOnF := memRelPair_transport_fst hrestrEq hRelf hRelOnF
      (mem_implies_isElement w₀ universeClass hy₀) hGf
    have hG_eq := IsFunctionFromInto.unique_output hG hRelUniv hy' hy₀ hGmemF hGfOnF
    exact (mem_relRestrict_iff' f seg hx hy).mpr
      ⟨memRelPair_of_y_eq (hG_eq.symm.trans hw_eq.symm) hfmem, hbseg⟩

theorem wellOrderRecUnion_unique {prec X G f : Class}
    (hsetlike : IsSetLikeWellOrder prec X) (hstrict : IsStrictOrderingOn prec X)
    (hWF : IsWellFoundedOn prec X) (hG : IsFunctionFromInto G universeClass universeClass)
    (hf : IsFunctionFrom f X universeClass)
    (hdom : relationDomain f = X)
    (heq : ∀ a (_ha : a ∈ X),
      ∃ y, ∃ (hy : y ∈ universeClass),
        ∃ (hRel : IsElement (relRestrict f (initialSegment prec X a))),
          memRelPair G (relRestrict f (initialSegment prec X a)) y hRel
            (mem_implies_isElement y universeClass hy) ∧
          memRelPair f a y (mem_implies_isElement a X _ha) (mem_implies_isElement y universeClass hy)) :
    f = wellOrderRecUnion prec X G := by
  let F := wellOrderRecUnion prec X G
  have hF := wellOrderRecUnion_isFunctionFrom hsetlike hstrict hWF hG
  have restr_eq : ∀ a (haX : a ∈ X),
      relRestrict f (initialSegment prec X a) = relRestrict F (initialSegment prec X a) := by
    intro a haX
    exact wellFounded_induction hstrict hWF
      (P := fun a => relRestrict f (initialSegment prec X a) = relRestrict F (initialSegment prec X a))
      (fun z hz ih =>
        relRestrict_recursion_functions_eq hsetlike hstrict hWF hG hf hdom heq hz
          (fun b hb => ih b hb))
      a haX
  apply extensionality
  intro p
  constructor
  · intro hp
    rcases (mem_cartesianProduct_iff' X universeClass p).mp (hf.1 hp) with
      ⟨a, y, ha, hy, rfl, haX, hyU⟩
    rcases wellOrderRecUnion_equation hsetlike hstrict hWF hG a haX with ⟨yF, hyF, hRelF, hGmemF, hmemF⟩
    rcases heq a haX with ⟨y', hy', hRelf, hGf, hmemf⟩
    let hyElem := mem_implies_isElement y universeClass hyU
    let hy'Elem := mem_implies_isElement y' universeClass hy'
    have hy_eq := hf.2 ha hyElem hy'Elem hp hmemf
    have hRelfF := restr_eq a haX ▸ hRelf
    have hRelUniv := (mem_universeClass_iff_isElement _).mpr hRelfF
    have hGfF := memRelPair_transport_fst (restr_eq a haX) hRelf hRelfF
      (mem_implies_isElement y' universeClass hy') hGf
    have hG_eq := IsFunctionFromInto.unique_output hG hRelUniv hyF hy' hGmemF hGfF
    exact memRelPair_of_y_eq (hG_eq.trans hy_eq.symm) hmemF
  · intro hp
    rcases (mem_wellOrderRecUnion_iff prec X G p).mp hp with ⟨h, hIn, hp'⟩
    rcases (mem_wellOrderApproximationsClass_iff' prec X G h).mp hIn with ⟨happ, _⟩
    rcases (mem_cartesianProduct_iff' X universeClass p).mp (happ.1.1 hp') with
      ⟨a, y, ha, hy, rfl, haX, hyU⟩
    rcases heq a haX with ⟨y', hy', hRelf, hGf, hmemf⟩
    rcases wellOrderRecUnion_equation hsetlike hstrict hWF hG a haX with ⟨yF, hyF, hRelF, hGmemF, hmemF⟩
    let hyElem := mem_implies_isElement y universeClass hyU
    let hy'Elem := mem_implies_isElement y' universeClass hy'
    let hyFElem := mem_implies_isElement yF universeClass hyF
    have hyF_eq := hF.2 ha hyElem hyFElem (mem_wellOrderRecUnion_of_mem_approximation hIn hp') hmemF
    have hRelfF := restr_eq a haX ▸ hRelf
    have hRelUniv := (mem_universeClass_iff_isElement _).mpr hRelfF
    have hGfF := memRelPair_transport_fst (restr_eq a haX) hRelf hRelfF
      (mem_implies_isElement y' universeClass hy') hGf
    have hG_eq := IsFunctionFromInto.unique_output hG hRelUniv hyF hy' hGmemF hGfF
    exact memRelPair_of_y_eq (hyF_eq.trans hG_eq).symm hmemf

theorem wellOrderRecursion {prec X G : Class}
    (hsetlike : IsSetLikeWellOrder prec X) (hstrict : IsStrictOrderingOn prec X)
    (hWF : IsWellFoundedOn prec X) (hG : IsFunctionFromInto G universeClass universeClass) :
    IsFunctionFrom (wellOrderRecUnion prec X G) X universeClass ∧
      relationDomain (wellOrderRecUnion prec X G) = X ∧
    (∀ a (_ha : a ∈ X),
      ∃ y, ∃ (hy : y ∈ universeClass),
        ∃ (hRel : IsElement (relRestrict (wellOrderRecUnion prec X G) (initialSegment prec X a))),
          memRelPair G (relRestrict (wellOrderRecUnion prec X G) (initialSegment prec X a)) y hRel
            (mem_implies_isElement y universeClass hy) ∧
          memRelPair (wellOrderRecUnion prec X G) a y (mem_implies_isElement a X _ha)
            (mem_implies_isElement y universeClass hy)) ∧
    (∀ f, IsFunctionFrom f X universeClass → relationDomain f = X →
      (∀ a (_ha : a ∈ X),
        ∃ y, ∃ (hy : y ∈ universeClass),
          ∃ (hRel : IsElement (relRestrict f (initialSegment prec X a))),
            memRelPair G (relRestrict f (initialSegment prec X a)) y hRel
              (mem_implies_isElement y universeClass hy) ∧
            memRelPair f a y (mem_implies_isElement a X _ha) (mem_implies_isElement y universeClass hy)) →
        f = wellOrderRecUnion prec X G) := by
  refine ⟨wellOrderRecUnion_isFunctionFrom hsetlike hstrict hWF hG, ?_⟩
  refine ⟨wellOrderRecUnion_domain_eq hsetlike hstrict hWF hG, ?_⟩
  refine ⟨fun a ha => wellOrderRecUnion_equation hsetlike hstrict hWF hG a ha, ?_⟩
  intro f hf hdom heq'
  exact wellOrderRecUnion_unique hsetlike hstrict hWF hG hf hdom heq'

end MkLib
