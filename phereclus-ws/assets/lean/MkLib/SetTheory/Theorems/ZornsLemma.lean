/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/X_R_6_6cuCwqEBTNT4TE6
  Structure (Hartogs exhaustion):
  * strictUpperBoundsOf R P C — b ∈ P \ C that R-dominate every member of C
  * zornStep — W-minimum of that class (sentinel P when empty)
  * if a stage has empty strict upper bounds, any upper bound of the range is maximal
  * otherwise the enumeration injects Hartogs(P) into P — contradiction

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.CartesianProduct
import MkLib.Class.Chain
import MkLib.SetTheory.Definitions.Classes.Complement
import MkLib.SetTheory.Definitions.Classes.EmptyClass
import MkLib.SetTheory.Definitions.Functions.EmbedsInto
import MkLib.SetTheory.Definitions.Functions.Function
import MkLib.SetTheory.Definitions.Functions.FunctionFrom
import MkLib.SetTheory.Definitions.Functions.FunctionFromInto
import MkLib.SetTheory.Definitions.Functions.FunctionValue
import MkLib.SetTheory.Definitions.Orderings.InitialSegment
import MkLib.SetTheory.Definitions.Functions.Injective
import MkLib.Class.MaximalElement
import MkLib.SetTheory.Definitions.PairsAndProducts.MemRelPair
import MkLib.SetTheory.Definitions.Relations.MembershipRelationOn
import MkLib.SetTheory.Definitions.Orderings.Minimum
import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Definitions.Orderings.Ordering
import MkLib.SetTheory.Definitions.Orderings.OrderingInduced
import MkLib.SetTheory.Definitions.PairsAndProducts.PairClass
import MkLib.SetTheory.Definitions.Classes.PowerClass
import MkLib.SetTheory.Definitions.Relations.RelationDomain
import MkLib.SetTheory.Definitions.Relations.RelationRange
import MkLib.SetTheory.Definitions.Orderings.TotalOrdering
import MkLib.SetTheory.Definitions.Classes.UniversalClass
import MkLib.Class.UpperBound
import MkLib.SetTheory.Definitions.Orderings.WellOrdering
import MkLib.MemImpliesIsElement
import MkLib.SetTheory.Axioms.Extensionality
import MkLib.SetTheory.Axioms.SchemaOfClassComprehension
import MkLib.SetTheory.Definitions.Numbers.NaturalNumber
import MkLib.SetTheory.Definitions.Ordinals.OrdinalNumber
import MkLib.SetTheory.Definitions.Relations.RelationRestrictionToSubclass
import MkLib.SetTheory.Theorems.HartogsSet
import MkLib.SetTheory.Theorems.OrderedPairCharacterization
import MkLib.SetTheory.Theorems.OrderedPairIsElement
import MkLib.SetTheory.Theorems.OrdinalsClassWellFounded
import MkLib.SetTheory.Theorems.Replacement
import MkLib.SetTheory.Theorems.SubclassInheritsWellOrdering
import MkLib.SetTheory.Theorems.SubsetOfElement
import MkLib.SetTheory.Theorems.TotalOrderingMinimalsUnique
import MkLib.SetTheory.Theorems.TransfiniteRecursion
import MkLib.SetTheory.Theorems.WellOrderPowerSetFromWellOrderedSet

namespace MkLib

/-! ### Strict upper bounds -/

def strictUpperBoundsOfFormula (R P C : Class) (v : Fin 1 → Class) : Prop :=
  v 0 ∈ P ∧ v 0 ∉ C ∧
    ∀ y, y ∈ C →
      ∀ (hy : IsElement y) (hb : IsElement (v 0)),
        orderedPair y (v 0) hy hb ∈ R

theorem strictUpperBoundsOfFormula_iff (R P C b : Class) :
    strictUpperBoundsOfFormula R P C (Fin.cases b Fin.elim0) ↔
      b ∈ P ∧ b ∉ C ∧
        ∀ y, y ∈ C →
          ∀ (hy : IsElement y) (hb : IsElement b),
            orderedPair y b hy hb ∈ R := by
  simp [strictUpperBoundsOfFormula]

noncomputable def strictUpperBoundsOf (R P C : Class) : Class :=
  Classical.choose
    (schemaOfClassComprehension (n := 0) (strictUpperBoundsOfFormula R P C) Fin.elim0)

theorem mem_strictUpperBoundsOf_iff (R P C b : Class) :
    b ∈ strictUpperBoundsOf R P C ↔
      strictUpperBoundsOfFormula R P C (Fin.cases b Fin.elim0) ∧ IsElement b :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0) (strictUpperBoundsOfFormula R P C) Fin.elim0) b

theorem mem_strictUpperBoundsOf_iff' (R P C b : Class) :
    b ∈ strictUpperBoundsOf R P C ↔
      b ∈ P ∧ b ∉ C ∧
        ∀ y, y ∈ C →
          ∀ (hy : IsElement y) (hb : IsElement b),
            orderedPair y b hy hb ∈ R := by
  rw [mem_strictUpperBoundsOf_iff, strictUpperBoundsOfFormula_iff]
  refine Iff.intro (fun h => h.1) (fun h => ⟨h, mem_implies_isElement b P h.1⟩)

theorem strictUpperBoundsOf_subset (R P C : Class) :
    strictUpperBoundsOf R P C ⊆ P := by
  intro b hb
  exact (mem_strictUpperBoundsOf_iff' R P C b).mp hb |>.1

theorem isElement_strictUpperBoundsOf {R P C : Class} (hP : IsElement P) :
    IsElement (strictUpperBoundsOf R P C) :=
  subset_of_element hP (strictUpperBoundsOf_subset R P C)

/-! ### Maximal from empty strict upper bounds -/

theorem isMaximal_of_upper_bound_no_strict
    {R P C b : Class} (hord : IsOrderingOn R P)
    (hUB : IsUpperBoundOf R P C b)
    (hnone : ∀ x, x ∉ strictUpperBoundsOf R P C) :
    IsMaximalIn R P b := by
  rcases hUB with ⟨hbP, hbDom⟩
  refine ⟨hbP, ?_⟩
  intro x hxP hstrict
  have hsp := (mem_orderingStrictPart_iff' R P hbP hxP).mp hstrict
  have hne : b ≠ x := hsp.2
  have hxR : orderedPair b x (mem_implies_isElement b P hbP)
      (mem_implies_isElement x P hxP) ∈ R := hsp.1
  have hxSub : x ∈ strictUpperBoundsOf R P C := by
    refine (mem_strictUpperBoundsOf_iff' R P C x).mpr ⟨hxP, ?_, ?_⟩
    · intro hxC
      have hxbC : orderedPair x b (mem_implies_isElement x C hxC)
          (mem_implies_isElement b P hbP) ∈ R := hbDom hxC
      have hxbP : orderedPair x b (mem_implies_isElement x P hxP)
          (mem_implies_isElement b P hbP) ∈ R := hxbC
      have heq : x = b := hord.2 hxP hbP hxbP hxR
      exact hne heq.symm
    · intro y hyC hy hb
      have hyb : orderedPair y b (mem_implies_isElement y C hyC)
          (mem_implies_isElement b P hbP) ∈ R := hbDom hyC
      have hyb' : orderedPair y b hy (mem_implies_isElement b P hbP) ∈ R := hyb
      exact hord.1.2.2 hy (mem_implies_isElement b P hbP) hb hyb' hxR
  exact hnone x hxSub

/-! ### Step function: W-minimum of strict upper bounds -/

noncomputable def zornStepValue (R P W p : Class) (hW : IsWellOrderingOn W P)
    (_hP : IsElement P) : Class :=
  @dite _ (∃ x, x ∈ strictUpperBoundsOf R P (relationRange p)) (Classical.propDecidable _)
    (fun h =>
      Classical.choose
        (hW.2.2 (strictUpperBoundsOf_subset R P (relationRange p)) h))
    (fun _ => P)

theorem isElement_zornStepValue (R P W p : Class) (hW : IsWellOrderingOn W P)
    (hP : IsElement P) : IsElement (zornStepValue R P W p hW hP) := by
  dsimp [zornStepValue]
  by_cases h : ∃ x, x ∈ strictUpperBoundsOf R P (relationRange p)
  · haveI := Classical.propDecidable (∃ x, x ∈ strictUpperBoundsOf R P (relationRange p))
    rw [dif_pos h]
    exact mem_implies_isElement _
      (strictUpperBoundsOf R P (relationRange p))
      (Classical.choose_spec
        (hW.2.2 (strictUpperBoundsOf_subset R P (relationRange p)) h)).1
  · haveI := Classical.propDecidable (∃ x, x ∈ strictUpperBoundsOf R P (relationRange p))
    rw [dif_neg h]
    exact hP

theorem zornStepValue_mem_strict_of_nonempty (R P W p : Class)
    (hW : IsWellOrderingOn W P) (hP : IsElement P)
    (hne : ∃ x, x ∈ strictUpperBoundsOf R P (relationRange p)) :
    zornStepValue R P W p hW hP ∈ strictUpperBoundsOf R P (relationRange p) := by
  dsimp [zornStepValue]
  haveI := Classical.propDecidable (∃ x, x ∈ strictUpperBoundsOf R P (relationRange p))
  rw [dif_pos hne]
  exact (Classical.choose_spec
    (hW.2.2 (strictUpperBoundsOf_subset R P (relationRange p)) hne)).1

def zornStepFormula (R P W : Class) (hW : IsWellOrderingOn W P) (hP : IsElement P)
    (v : Fin 1 → Class) : Prop :=
  ∃ p, ∃ (hp : IsElement p),
    ∃ (hs : IsElement (zornStepValue R P W p hW hP)),
      v 0 = orderedPair p (zornStepValue R P W p hW hP) hp hs

theorem zornStepFormula_iff (R P W : Class) (hW : IsWellOrderingOn W P) (hP : IsElement P)
    (q : Class) :
    zornStepFormula R P W hW hP (Fin.cases q Fin.elim0) ↔
      ∃ p, ∃ (hp : IsElement p),
        ∃ (hs : IsElement (zornStepValue R P W p hW hP)),
          q = orderedPair p (zornStepValue R P W p hW hP) hp hs := by
  simp [zornStepFormula]

noncomputable def zornStepGraph (R P W : Class) (hW : IsWellOrderingOn W P)
    (hP : IsElement P) : Class :=
  Classical.choose
    (schemaOfClassComprehension (n := 0) (zornStepFormula R P W hW hP) Fin.elim0)

theorem mem_zornStepGraph_iff (R P W : Class) (hW : IsWellOrderingOn W P)
    (hP : IsElement P) (q : Class) :
    q ∈ zornStepGraph R P W hW hP ↔
      zornStepFormula R P W hW hP (Fin.cases q Fin.elim0) ∧ IsElement q :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0) (zornStepFormula R P W hW hP) Fin.elim0) q

theorem mem_zornStepGraph_iff' (R P W : Class) (hW : IsWellOrderingOn W P)
    (hP : IsElement P) (q : Class) :
    q ∈ zornStepGraph R P W hW hP ↔
      ∃ p, ∃ (hp : IsElement p),
        ∃ (hs : IsElement (zornStepValue R P W p hW hP)),
          q = orderedPair p (zornStepValue R P W p hW hP) hp hs := by
  rw [mem_zornStepGraph_iff, zornStepFormula_iff]
  refine Iff.intro (fun h => h.1) (fun ⟨p, hp, hs, heq⟩ => ?_)
  subst heq
  exact ⟨⟨p, hp, hs, rfl⟩,
    isElement_orderedPair p (zornStepValue R P W p hW hP) hp hs⟩

theorem isFunctionFromInto_zornStepGraph (R P W : Class)
    (hW : IsWellOrderingOn W P) (hP : IsElement P) :
    IsFunctionFromInto (zornStepGraph R P W hW hP) universeClass universeClass := by
  refine ⟨fun q hq => ?_, fun p hp => ?_⟩
  · rcases (mem_zornStepGraph_iff' R P W hW hP q).mp hq with ⟨p₀, hp₀, hs, heq⟩
    subst heq
    exact ⟨p₀, zornStepValue R P W p₀ hW hP, hp₀, hs, rfl,
      (mem_universeClass_iff_isElement p₀).mpr hp₀,
      (mem_universeClass_iff_isElement _).mpr hs⟩
  · have hpElem : IsElement p := (mem_universeClass_iff_isElement p).mp hp
    have hs := isElement_zornStepValue R P W p hW hP
    refine ⟨zornStepValue R P W p hW hP, (mem_universeClass_iff_isElement _).mpr hs, ?_, ?_⟩
    · dsimp [memRelPair]
      exact (mem_zornStepGraph_iff' R P W hW hP _).mpr ⟨p, hpElem, hs, rfl⟩
    · intro y' hy' hmem'
      have hy'Elem : IsElement y' := (mem_universeClass_iff_isElement y').mp hy'
      rcases (mem_zornStepGraph_iff' R P W hW hP _).mp hmem' with ⟨p₀, hp₀, hs₀, heq⟩
      obtain ⟨heq_p, heq_y⟩ := (orderedPair_eq_iff hpElem hy'Elem hp₀ hs₀).mp heq
      subst heq_p
      exact heq_y

noncomputable def zornEnum (R P W : Class) (hW : IsWellOrderingOn W P)
    (hP : IsElement P) : Class :=
  transfiniteRecUnion (zornStepGraph R P W hW hP)

theorem zornEnum_spec (R P W : Class) (hW : IsWellOrderingOn W P) (hP : IsElement P) :
    IsFunctionFrom (zornEnum R P W hW hP) ordinals universeClass ∧
      relationDomain (zornEnum R P W hW hP) = ordinals :=
  let h := transfiniteRecursion (zornStepGraph R P W hW hP)
    (isFunctionFromInto_zornStepGraph R P W hW hP)
  ⟨h.1, h.2.1⟩

noncomputable def zornEnumRestr (R P W : Class) (hW : IsWellOrderingOn W P)
    (hP : IsElement P) (α : Class) : Class :=
  relRestrict (zornEnum R P W hW hP) α

theorem zorn_enum_restr_domain (R P W : Class) (hW : IsWellOrderingOn W P)
    (hP : IsElement P) (α : Class) (hα : α ∈ ordinals) :
    relationDomain (zornEnumRestr R P W hW hP α) = α :=
  relationDomain_relRestrict (zornEnum_spec R P W hW hP).2
    (fun β hβ => ordinals_isTransitiveClass α hα β hβ)

/-- Exhausted: no strict upper bound of the range so far. -/
def IsZornExhausted (R P W : Class) (hW : IsWellOrderingOn W P) (hP : IsElement P)
    (α : Class) (_hα : α ∈ ordinals) : Prop :=
  ∀ x, x ∉ strictUpperBoundsOf R P (relationRange (zornEnumRestr R P W hW hP α))

theorem zorn_enum_value (R P W : Class) (hW : IsWellOrderingOn W P) (hP : IsElement P)
    (α : Class) (hα : α ∈ ordinals) :
    functionValue (zornEnum R P W hW hP) α
        (mem_implies_isElement α ordinals hα)
        (zornEnum_spec R P W hW hP).1.2
        ((zornEnum_spec R P W hW hP).2.symm ▸ hα) =
      zornStepValue R P W
        (relRestrict (zornEnum R P W hW hP)
          (initialSegment (membershipRelationOn ordinals) ordinals α)) hW hP := by
  have hrec :=
    (transfiniteRecursion (zornStepGraph R P W hW hP)
      (isFunctionFromInto_zornStepGraph R P W hW hP)).2.2.1 α hα
  rcases hrec with ⟨y, hy, hRel, hG, hF⟩
  have hyEq : y = zornStepValue R P W
      (relRestrict (zornEnum R P W hW hP)
        (initialSegment (membershipRelationOn ordinals) ordinals α)) hW hP := by
    simp only [zornEnum, transfiniteRecUnion] at hG hRel hF ⊢
    rcases (mem_zornStepGraph_iff' R P W hW hP _).mp hG with ⟨p, hp, hs, heq⟩
    obtain ⟨heq_p, heq_y⟩ :=
      (orderedPair_eq_iff hRel (mem_implies_isElement y universeClass hy) hp hs).mp heq
    exact heq_p ▸ heq_y
  have hdom := (zornEnum_spec R P W hW hP).2
  have hfun : IsFunction (zornEnum R P W hW hP) := (zornEnum_spec R P W hW hP).1.2
  have hy' := mem_implies_isElement y universeClass hy
  exact (functionValue_eq_of_mem (zornEnum R P W hW hP) α y
    (mem_implies_isElement α ordinals hα) hy' hfun (hdom.symm ▸ hα) hF).trans hyEq

private theorem mem_ordinals_of_mem_ordinal (α β : Class)
    (hα : α ∈ ordinals) (hβα : β ∈ α) : β ∈ ordinals :=
  ordinals_isTransitiveClass α hα β hβα

theorem zorn_range_eq_restr_range (R P W : Class) (hW : IsWellOrderingOn W P)
    (hP : IsElement P) (α : Class) (hα : α ∈ ordinals) :
    relationRange (relRestrict (zornEnum R P W hW hP)
      (initialSegment (membershipRelationOn ordinals) ordinals α)) =
      relationRange (zornEnumRestr R P W hW hP α) := by
  simp only [zornEnumRestr, initialSegment_membershipOn_ordinals_eq hα]

theorem zorn_enum_mem_P_of_not_exhausted (R P W : Class)
    (hW : IsWellOrderingOn W P) (hP : IsElement P)
    (α : Class) (hα : α ∈ ordinals)
    (hnot : ¬ IsZornExhausted R P W hW hP α hα) :
    functionValue (zornEnum R P W hW hP) α
        (mem_implies_isElement α ordinals hα)
        (zornEnum_spec R P W hW hP).1.2
        ((zornEnum_spec R P W hW hP).2.symm ▸ hα) ∈ P ∧
      functionValue (zornEnum R P W hW hP) α
        (mem_implies_isElement α ordinals hα)
        (zornEnum_spec R P W hW hP).1.2
        ((zornEnum_spec R P W hW hP).2.symm ▸ hα) ∉
          relationRange (zornEnumRestr R P W hW hP α) := by
  have hne : ∃ x, x ∈ strictUpperBoundsOf R P
      (relationRange (zornEnumRestr R P W hW hP α)) := by
    refine Classical.byContradiction fun hnone => hnot ?_
    intro x hx
    exact hnone ⟨x, hx⟩
  have hval := zorn_enum_value R P W hW hP α hα
  have hseg := initialSegment_membershipOn_ordinals_eq hα
  have hne' : ∃ x, x ∈ strictUpperBoundsOf R P
      (relationRange (relRestrict (zornEnum R P W hW hP)
        (initialSegment (membershipRelationOn ordinals) ordinals α))) := by
    simpa [zorn_range_eq_restr_range R P W hW hP α hα] using hne
  have hmem := zornStepValue_mem_strict_of_nonempty R P W
    (relRestrict (zornEnum R P W hW hP)
      (initialSegment (membershipRelationOn ordinals) ordinals α)) hW hP hne'
  rw [hval]
  have hmem' := (mem_strictUpperBoundsOf_iff' R P
    (relationRange (relRestrict (zornEnum R P W hW hP)
      (initialSegment (membershipRelationOn ordinals) ordinals α))) _).mp hmem
  refine ⟨hmem'.1, ?_⟩
  simpa [zorn_range_eq_restr_range R P W hW hP α hα] using hmem'.2.1

theorem zorn_enum_inj_before_exhausted (R P W : Class)
    (hW : IsWellOrderingOn W P) (hP : IsElement P)
    (α : Class) (hα : α ∈ ordinals)
    (hleast : ∀ β (_hβ : β ∈ α),
      ¬ IsZornExhausted R P W hW hP β (mem_ordinals_of_mem_ordinal α β hα _hβ)) :
    IsInjective (zornEnumRestr R P W hW hP α) := by
  intro β₁ β₂ y hβ₁ hβ₂ hy hmem₁ hmem₂
  have hβ₁α : β₁ ∈ α := (mem_relRestrict_iff' (zornEnum R P W hW hP) α hβ₁ hy).mp hmem₁ |>.2
  have hβ₂α : β₂ ∈ α := (mem_relRestrict_iff' (zornEnum R P W hW hP) α hβ₂ hy).mp hmem₂ |>.2
  have hpair₁ : orderedPair β₁ y hβ₁ hy ∈ zornEnum R P W hW hP :=
    (mem_relRestrict_iff' (zornEnum R P W hW hP) α hβ₁ hy).mp hmem₁ |>.1
  have hpair₂ : orderedPair β₂ y hβ₂ hy ∈ zornEnum R P W hW hP :=
    (mem_relRestrict_iff' (zornEnum R P W hW hP) α hβ₂ hy).mp hmem₂ |>.1
  refine Classical.byContradiction fun hne => ?_
  have hβ₁Ord : β₁ ∈ ordinals := mem_ordinals_of_mem_ordinal α β₁ hα hβ₁α
  have hβ₂Ord : β₂ ∈ ordinals := mem_ordinals_of_mem_ordinal α β₂ hα hβ₂α
  rcases ordinals_are_comparable β₁ ((mem_ordinals_iff' β₁).mp hβ₁Ord)
      β₂ ((mem_ordinals_iff' β₂).mp hβ₂Ord) with h12 | heq | h21
  · have hnot₂ := hleast β₂ hβ₂α
    have hmemS := zorn_enum_mem_P_of_not_exhausted R P W hW hP β₂ hβ₂Ord hnot₂
    have hyEq₂ : y = functionValue (zornEnum R P W hW hP) β₂ hβ₂
        (zornEnum_spec R P W hW hP).1.2
        ((zornEnum_spec R P W hW hP).2.symm ▸ hβ₂Ord) :=
      (functionValue_eq_of_mem (zornEnum R P W hW hP) β₂ y hβ₂ hy
        (zornEnum_spec R P W hW hP).1.2
        ((zornEnum_spec R P W hW hP).2.symm ▸ hβ₂Ord) hpair₂).symm
    have hyRan : y ∈ relationRange (zornEnumRestr R P W hW hP β₂) := by
      refine (mem_relationRange_iff' (zornEnumRestr R P W hW hP β₂) y).mpr
        ⟨β₁, hβ₁, hy, ?_⟩
      exact (mem_relRestrict_iff' (zornEnum R P W hW hP) β₂ hβ₁ hy).mpr ⟨hpair₁, h12⟩
    exact hmemS.2 (hyEq₂ ▸ hyRan)
  · exact hne heq
  · have hnot₁ := hleast β₁ hβ₁α
    have hmemS := zorn_enum_mem_P_of_not_exhausted R P W hW hP β₁ hβ₁Ord hnot₁
    have hyEq₁ : y = functionValue (zornEnum R P W hW hP) β₁ hβ₁
        (zornEnum_spec R P W hW hP).1.2
        ((zornEnum_spec R P W hW hP).2.symm ▸ hβ₁Ord) :=
      (functionValue_eq_of_mem (zornEnum R P W hW hP) β₁ y hβ₁ hy
        (zornEnum_spec R P W hW hP).1.2
        ((zornEnum_spec R P W hW hP).2.symm ▸ hβ₁Ord) hpair₁).symm
    have hyRan : y ∈ relationRange (zornEnumRestr R P W hW hP β₁) := by
      refine (mem_relationRange_iff' (zornEnumRestr R P W hW hP β₁) y).mpr
        ⟨β₂, hβ₂, hy, ?_⟩
      exact (mem_relRestrict_iff' (zornEnum R P W hW hP) β₁ hβ₂ hy).mpr ⟨hpair₂, h21⟩
    exact hmemS.2 (hyEq₁ ▸ hyRan)

theorem zorn_enum_restr_to_P (R P W : Class)
    (hW : IsWellOrderingOn W P) (hP : IsElement P)
    (α : Class) (hα : α ∈ ordinals)
    (hleast : ∀ β (_hβ : β ∈ α),
      ¬ IsZornExhausted R P W hW hP β (mem_ordinals_of_mem_ordinal α β hα _hβ)) :
    IsFunctionFrom (zornEnumRestr R P W hW hP α) α P := by
  refine ⟨fun p hp => ?_,
    (isFunctionFrom_relRestrict (zornEnum_spec R P W hW hP).1
      (fun β hβ => ordinals_isTransitiveClass α hα β hβ)
      (zornEnum_spec R P W hW hP).2).2,
    (isFunctionFrom_relRestrict (zornEnum_spec R P W hW hP).1
      (fun β hβ => ordinals_isTransitiveClass α hα β hβ)
      (zornEnum_spec R P W hW hP).2).domain_eq⟩
  rcases (mem_relRestrict_iff (zornEnum R P W hW hP) α p).mp hp with ⟨hform, _⟩
  rcases hform with ⟨β, y, hβ, hy, rfl, hpair, hβα⟩
  have hβOrd : β ∈ ordinals := mem_ordinals_of_mem_ordinal α β hα hβα
  have hnot := hleast β hβα
  have hyEq : y = functionValue (zornEnum R P W hW hP) β hβ
      (zornEnum_spec R P W hW hP).1.2
      ((zornEnum_spec R P W hW hP).2.symm ▸ hβOrd) :=
    (functionValue_eq_of_mem (zornEnum R P W hW hP) β y hβ hy
      (zornEnum_spec R P W hW hP).1.2
      ((zornEnum_spec R P W hW hP).2.symm ▸ hβOrd) hpair).symm
  have hyP := (zorn_enum_mem_P_of_not_exhausted R P W hW hP β hβOrd hnot).1
  exact (mem_cartesianProduct_iff' α P _).mpr
    ⟨β, y, hβ, hy, rfl, hβα, hyEq ▸ hyP⟩

theorem isElement_zorn_range (R P W : Class)
    (hW : IsWellOrderingOn W P) (hP : IsElement P)
    (α : Class) (hα : α ∈ ordinals) :
    IsElement (relationRange (zornEnumRestr R P W hW hP α)) := by
  have hdom : relationDomain (zornEnumRestr R P W hW hP α) = α :=
    zorn_enum_restr_domain R P W hW hP α hα
  have hfun : IsFunction (zornEnumRestr R P W hW hP α) :=
    (isFunctionFrom_relRestrict (zornEnum_spec R P W hW hP).1
      (fun β hβ => ordinals_isTransitiveClass α hα β hβ)
      (zornEnum_spec R P W hW hP).2).2
  have hαset : IsElement α := mem_implies_isElement α ordinals hα
  have hdomSet : IsElement (relationDomain (zornEnumRestr R P W hW hP α)) :=
    hdom.symm ▸ hαset
  exact replacement hfun hdomSet

theorem zorn_enum_strict_ub_of_not_exhausted (R P W : Class)
    (hW : IsWellOrderingOn W P) (hP : IsElement P)
    (α : Class) (hα : α ∈ ordinals)
    (hnot : ¬ IsZornExhausted R P W hW hP α hα) :
    functionValue (zornEnum R P W hW hP) α
        (mem_implies_isElement α ordinals hα)
        (zornEnum_spec R P W hW hP).1.2
        ((zornEnum_spec R P W hW hP).2.symm ▸ hα) ∈
      strictUpperBoundsOf R P (relationRange (zornEnumRestr R P W hW hP α)) := by
  have hne : ∃ x, x ∈ strictUpperBoundsOf R P
      (relationRange (zornEnumRestr R P W hW hP α)) := by
    refine Classical.byContradiction fun hnone => hnot ?_
    intro x hx
    exact hnone ⟨x, hx⟩
  have hval := zorn_enum_value R P W hW hP α hα
  have hne' : ∃ x, x ∈ strictUpperBoundsOf R P
      (relationRange (relRestrict (zornEnum R P W hW hP)
        (initialSegment (membershipRelationOn ordinals) ordinals α))) := by
    simpa [zorn_range_eq_restr_range R P W hW hP α hα] using hne
  have hmem := zornStepValue_mem_strict_of_nonempty R P W
    (relRestrict (zornEnum R P W hW hP)
      (initialSegment (membershipRelationOn ordinals) ordinals α)) hW hP hne'
  rw [hval]
  simpa [zorn_range_eq_restr_range R P W hW hP α hα] using hmem

/-- Restriction of an ordering to a subclass is an ordering. -/
theorem isOrderingOn_relCapSquare {R P C : Class}
    (hC : C ⊆ P) (hord : IsOrderingOn R P) :
    IsOrderingOn (relCapSquare R C) C := by
  refine ⟨⟨isRelationFrom_relCapSquare, ?_, ?_⟩, ?_⟩
  · intro x hxC
    exact (mem_relCapSquare_iff' R C
      (mem_implies_isElement x C hxC) (mem_implies_isElement x C hxC)).mpr
      ⟨hord.1.2.1 (hC x hxC), hxC, hxC⟩
  · intro x y z hx hy hz hxy hyz
    rcases (mem_relCapSquare_iff' R C hx hy).mp hxy with ⟨hxyR, hxC, hyC⟩
    rcases (mem_relCapSquare_iff' R C hy hz).mp hyz with ⟨hyzR, _, hzC⟩
    exact (mem_relCapSquare_iff' R C hx hz).mpr
      ⟨hord.1.2.2 hx hy hz hxyR hyzR, hxC, hzC⟩
  · exact fun x y hxC hyC hxy hyx => by
      rcases (mem_relCapSquare_iff' R C
          (mem_implies_isElement x C hxC) (mem_implies_isElement y C hyC)).mp hxy with
        ⟨hxyR, _, _⟩
      rcases (mem_relCapSquare_iff' R C
          (mem_implies_isElement y C hyC) (mem_implies_isElement x C hxC)).mp hyx with
        ⟨hyxR, _, _⟩
      exact hord.2 (hC x hxC) (hC y hyC) hxyR hyxR

theorem zorn_enum_compares {R P W : Class}
    (hW : IsWellOrderingOn W P) (hP : IsElement P)
    (α : Class) (hα : α ∈ ordinals)
    (hleast : ∀ β (_hβ : β ∈ α),
      ¬ IsZornExhausted R P W hW hP β (mem_ordinals_of_mem_ordinal α β hα _hβ))
    {β γ : Class} (hβα : β ∈ α) (hγα : γ ∈ α) (hβγ : β ∈ γ) :
    let hβOrd := mem_ordinals_of_mem_ordinal α β hα hβα
    let hγOrd := mem_ordinals_of_mem_ordinal α γ hα hγα
    let fβ := functionValue (zornEnum R P W hW hP) β
      (mem_implies_isElement β ordinals hβOrd)
      (zornEnum_spec R P W hW hP).1.2
      ((zornEnum_spec R P W hW hP).2.symm ▸ hβOrd)
    let fγ := functionValue (zornEnum R P W hW hP) γ
      (mem_implies_isElement γ ordinals hγOrd)
      (zornEnum_spec R P W hW hP).1.2
      ((zornEnum_spec R P W hW hP).2.symm ▸ hγOrd)
    orderedPair fβ fγ
      (mem_implies_isElement fβ P
        (zorn_enum_mem_P_of_not_exhausted R P W hW hP β hβOrd (hleast β hβα)).1)
      (mem_implies_isElement fγ P
        (zorn_enum_mem_P_of_not_exhausted R P W hW hP γ hγOrd (hleast γ hγα)).1) ∈ R := by
  intro hβOrd hγOrd fβ fγ
  have hnotγ := hleast γ hγα
  have hstrict := zorn_enum_strict_ub_of_not_exhausted R P W hW hP γ hγOrd hnotγ
  have hfβRan : fβ ∈ relationRange (zornEnumRestr R P W hW hP γ) := by
    refine (mem_relationRange_iff' (zornEnumRestr R P W hW hP γ) fβ).mpr
      ⟨β, mem_implies_isElement β ordinals hβOrd,
        mem_implies_isElement fβ P
          (zorn_enum_mem_P_of_not_exhausted R P W hW hP β hβOrd (hleast β hβα)).1, ?_⟩
    exact (mem_relRestrict_iff' (zornEnum R P W hW hP) γ
      (mem_implies_isElement β ordinals hβOrd)
      (mem_implies_isElement fβ P
        (zorn_enum_mem_P_of_not_exhausted R P W hW hP β hβOrd (hleast β hβα)).1)).mpr
      ⟨(mem_functionValue_iff (zornEnum R P W hW hP) β
          (mem_implies_isElement β ordinals hβOrd)
          (zornEnum_spec R P W hW hP).1.2
          ((zornEnum_spec R P W hW hP).2.symm ▸ hβOrd)).2, hβγ⟩
  have hdom := (mem_strictUpperBoundsOf_iff' R P
    (relationRange (zornEnumRestr R P W hW hP γ)) fγ).mp hstrict
  exact hdom.2.2 fβ hfβRan
    (mem_implies_isElement fβ P
      (zorn_enum_mem_P_of_not_exhausted R P W hW hP β hβOrd (hleast β hβα)).1)
    (mem_implies_isElement fγ P
      (zorn_enum_mem_P_of_not_exhausted R P W hW hP γ hγOrd (hleast γ hγα)).1)

/-- Range of the enumeration up to α is a chain. -/
theorem zorn_range_is_chain (R P W : Class)
    (hW : IsWellOrderingOn W P) (hP : IsElement P) (hord : IsOrderingOn R P)
    (α : Class) (hα : α ∈ ordinals)
    (hleast : ∀ β (_hβ : β ∈ α),
      ¬ IsZornExhausted R P W hW hP β (mem_ordinals_of_mem_ordinal α β hα _hβ)) :
    IsChainIn R P (relationRange (zornEnumRestr R P W hW hP α)) := by
  let C := relationRange (zornEnumRestr R P W hW hP α)
  have hCsub : C ⊆ P := by
    intro x hx
    rcases (mem_relationRange_iff' (zornEnumRestr R P W hW hP α) x).mp hx with
      ⟨β, hβ, hx', hpair⟩
    have hβα : β ∈ α := (mem_relRestrict_iff' (zornEnum R P W hW hP) α hβ hx').mp hpair |>.2
    have hβOrd := mem_ordinals_of_mem_ordinal α β hα hβα
    have hfun := zorn_enum_restr_to_P R P W hW hP α hα hleast
    rcases (mem_cartesianProduct_iff' α P _).mp (hfun.1 hpair) with
      ⟨β', x', hβ', hx'', heq, _, hxP⟩
    obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hβ hx' hβ' hx'').mp heq
    exact hxP
  have hordC : IsOrderingOn (relCapSquare R C) C :=
    isOrderingOn_relCapSquare hCsub hord
  have hconn : IsConnectedOn (relCapSquare R C) C := by
    intro x y hxC hyC hne
    rcases (mem_relationRange_iff' (zornEnumRestr R P W hW hP α) x).mp hxC with
      ⟨β, hβ, hx', hpairx⟩
    rcases (mem_relationRange_iff' (zornEnumRestr R P W hW hP α) y).mp hyC with
      ⟨γ, hγ, hy', hpairy⟩
    have hβα : β ∈ α := (mem_relRestrict_iff' (zornEnum R P W hW hP) α hβ hx').mp hpairx |>.2
    have hγα : γ ∈ α := (mem_relRestrict_iff' (zornEnum R P W hW hP) α hγ hy').mp hpairy |>.2
    have hβOrd := mem_ordinals_of_mem_ordinal α β hα hβα
    have hγOrd := mem_ordinals_of_mem_ordinal α γ hα hγα
    have hxEq : x = functionValue (zornEnum R P W hW hP) β hβ
        (zornEnum_spec R P W hW hP).1.2
        ((zornEnum_spec R P W hW hP).2.symm ▸ hβOrd) :=
      (functionValue_eq_of_mem (zornEnum R P W hW hP) β x hβ hx'
        (zornEnum_spec R P W hW hP).1.2
        ((zornEnum_spec R P W hW hP).2.symm ▸ hβOrd)
        ((mem_relRestrict_iff' (zornEnum R P W hW hP) α hβ hx').mp hpairx |>.1)).symm
    have hyEq : y = functionValue (zornEnum R P W hW hP) γ hγ
        (zornEnum_spec R P W hW hP).1.2
        ((zornEnum_spec R P W hW hP).2.symm ▸ hγOrd) :=
      (functionValue_eq_of_mem (zornEnum R P W hW hP) γ y hγ hy'
        (zornEnum_spec R P W hW hP).1.2
        ((zornEnum_spec R P W hW hP).2.symm ▸ hγOrd)
        ((mem_relRestrict_iff' (zornEnum R P W hW hP) α hγ hy').mp hpairy |>.1)).symm
    rcases ordinals_are_comparable β ((mem_ordinals_iff' β).mp hβOrd)
        γ ((mem_ordinals_iff' γ).mp hγOrd) with h12 | heq | h21
    · have hR := zorn_enum_compares hW hP α hα hleast hβα hγα h12
      have hxElem := mem_implies_isElement x C hxC
      have hyElem := mem_implies_isElement y C hyC
      refine Or.inl ((mem_relCapSquare_iff' R C hxElem hyElem).mpr ⟨?_, hxC, hyC⟩)
      simpa [hxEq, hyEq] using hR
    · exact absurd (hxEq.trans (heq ▸ hyEq.symm)) hne
    · have hR := zorn_enum_compares hW hP α hα hleast hγα hβα h21
      have hxElem := mem_implies_isElement x C hxC
      have hyElem := mem_implies_isElement y C hyC
      refine Or.inr ((mem_relCapSquare_iff' R C hyElem hxElem).mpr ⟨?_, hyC, hxC⟩)
      simpa [hxEq, hyEq] using hR
  exact ⟨hCsub, ⟨hordC, hconn⟩⟩

def zornExhaustedInHartogsFormula (R P W : Class) (hW : IsWellOrderingOn W P)
    (hP : IsElement P) (v : Fin 1 → Class) : Prop :=
  ∃ (hα : v 0 ∈ ordinals),
    v 0 ∈ hartogs P ∧ IsZornExhausted R P W hW hP (v 0) hα

theorem zornExhaustedInHartogsFormula_iff (R P W : Class) (hW : IsWellOrderingOn W P)
    (hP : IsElement P) (α : Class) :
    zornExhaustedInHartogsFormula R P W hW hP (Fin.cases α Fin.elim0) ↔
      ∃ (hα : α ∈ ordinals),
        α ∈ hartogs P ∧ IsZornExhausted R P W hW hP α hα := by
  simp [zornExhaustedInHartogsFormula]

noncomputable def zornExhaustedInHartogs (R P W : Class) (hW : IsWellOrderingOn W P)
    (hP : IsElement P) : Class :=
  Classical.choose
    (schemaOfClassComprehension (n := 0)
      (zornExhaustedInHartogsFormula R P W hW hP) Fin.elim0)

theorem mem_zornExhaustedInHartogs_iff (R P W : Class) (hW : IsWellOrderingOn W P)
    (hP : IsElement P) (α : Class) :
    α ∈ zornExhaustedInHartogs R P W hW hP ↔
      zornExhaustedInHartogsFormula R P W hW hP (Fin.cases α Fin.elim0) ∧ IsElement α :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0)
      (zornExhaustedInHartogsFormula R P W hW hP) Fin.elim0) α

theorem mem_zornExhaustedInHartogs_iff' (R P W : Class) (hW : IsWellOrderingOn W P)
    (hP : IsElement P) (α : Class) :
    α ∈ zornExhaustedInHartogs R P W hW hP ↔
      ∃ (hα : α ∈ ordinals),
        α ∈ hartogs P ∧ IsZornExhausted R P W hW hP α hα := by
  rw [mem_zornExhaustedInHartogs_iff, zornExhaustedInHartogsFormula_iff]
  refine Iff.intro (fun h => h.1) (fun ⟨hα, hH, hexh⟩ =>
    ⟨⟨hα, hH, hexh⟩, mem_implies_isElement α ordinals hα⟩)

theorem zornExhaustedInHartogs_subset_ordinals (R P W : Class)
    (hW : IsWellOrderingOn W P) (hP : IsElement P) :
    zornExhaustedInHartogs R P W hW hP ⊆ ordinals := by
  intro α hα
  rcases (mem_zornExhaustedInHartogs_iff' R P W hW hP α).mp hα with ⟨hOrd, _, _⟩
  exact hOrd

theorem exists_zorn_exhausted_in_hartogs (R P W : Class)
    (hW : IsWellOrderingOn W P) (hP : IsElement P) :
    ∃ α, α ∈ zornExhaustedInHartogs R P W hW hP := by
  refine Classical.byContradiction fun hnone => ?_
  have hnone' : ∀ α, α ∉ zornExhaustedInHartogs R P W hW hP :=
    fun α hα => hnone ⟨α, hα⟩
  have hHOrd := hartogs_isOrdinal hP
  have hHmem : hartogs P ∈ ordinals := (mem_ordinals_iff' (hartogs P)).mpr hHOrd
  have hnotExh : ∀ β (_hβ : β ∈ hartogs P),
      ¬ IsZornExhausted R P W hW hP β ((mem_hartogs_iff' P β).mp _hβ |>.1) := by
    intro β hβH hexh
    have hβOrd := (mem_hartogs_iff' P β).mp hβH |>.1
    exact hnone' β ((mem_zornExhaustedInHartogs_iff' R P W hW hP β).mpr
      ⟨hβOrd, hβH, hexh⟩)
  have hinj : IsInjective (zornEnumRestr R P W hW hP (hartogs P)) :=
    zorn_enum_inj_before_exhausted R P W hW hP (hartogs P) hHmem
      (fun β hβH => hnotExh β hβH)
  have hfun : IsFunctionFrom (zornEnumRestr R P W hW hP (hartogs P))
      (hartogs P) P :=
    zorn_enum_restr_to_P R P W hW hP (hartogs P) hHmem
      (fun β hβH => hnotExh β hβH)
  have hemb : embedsInto (hartogs P) P :=
    ⟨zornEnumRestr R P W hW hP (hartogs P), hfun, hinj⟩
  exact hartogs_not_embeds_into_self hP hemb

/-- Main theorem: well-orderable ordered set with chain upper bounds has a maximal element. -/
theorem zorns_lemma {P R : Class} (hP : IsElement P)
    (hWO : ∃ W, IsWellOrderingOn W P) (hord : IsOrderingOn R P)
    (hUB : ∀ C, IsChainIn R P C → IsElement C → ∃ b, IsUpperBoundOf R P C b) :
    ∃ m, IsMaximalIn R P m := by
  rcases hWO with ⟨W, hW⟩
  rcases exists_zorn_exhausted_in_hartogs R P W hW hP with ⟨α₀, hα₀⟩
  have hsub := zornExhaustedInHartogs_subset_ordinals R P W hW hP
  rcases ordinals_class_wellFounded hsub ⟨α₀, hα₀⟩ with ⟨α, hαExh, hmin⟩
  rcases (mem_zornExhaustedInHartogs_iff' R P W hW hP α).mp hαExh with ⟨hαOrd, hαH, hexh⟩
  have hαIsOrd : IsOrdinal α := (mem_ordinals_iff' α).mp hαOrd
  have hleast : ∀ β (_hβ : β ∈ α),
      ¬ IsZornExhausted R P W hW hP β (mem_ordinals_of_mem_ordinal α β hαOrd _hβ) := by
    intro β hβα hexhβ
    have hβOrd := mem_ordinals_of_mem_ordinal α β hαOrd hβα
    have hβH : β ∈ hartogs P := hartogs_isTransitive P α hαH β hβα
    have hβExhMem : β ∈ zornExhaustedInHartogs R P W hW hP :=
      (mem_zornExhaustedInHartogs_iff' R P W hW hP β).mpr ⟨hβOrd, hβH, hexhβ⟩
    rcases hmin hβExhMem with hαβ | heq
    · exact not_mem_of_mem_isOrdinal hαIsOrd hβα hαβ
    · exact not_mem_self_of_isOrdinal hαIsOrd (heq ▸ hβα)
  have hchain := zorn_range_is_chain R P W hW hP hord α hαOrd hleast
  have hCset := isElement_zorn_range R P W hW hP α hαOrd
  rcases hUB _ hchain hCset with ⟨b, hb⟩
  exact ⟨b, isMaximal_of_upper_bound_no_strict hord hb hexh⟩

end MkLib
