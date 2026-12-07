/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/HwDdMJHyRy4D6_x8LZiZ_

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Classes.EmptyClass
import MkLib.SetTheory.Definitions.Functions.Function
import MkLib.SetTheory.Definitions.Functions.FunctionFrom
import MkLib.SetTheory.Definitions.Functions.FunctionValue
import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Definitions.Classes.PowerClass
import MkLib.SetTheory.Definitions.Relations.RelationDomain
import MkLib.SetTheory.Definitions.Relations.RelationRange
import MkLib.SetTheory.Definitions.Classes.UniversalClass
import MkLib.MemImpliesIsElement
import MkLib.SetTheory.Axioms.Extensionality
import MkLib.SetTheory.Axioms.Foundation
import MkLib.SetTheory.Axioms.SchemaOfClassComprehension
import MkLib.SetTheory.Definitions.Ordinals.OrdinalNumber
import MkLib.SetTheory.Definitions.Ordinals.SuccessorAndLimitOrdinal
import MkLib.SetTheory.Definitions.Recursion.SuccessorFunction
import MkLib.SetTheory.Definitions.Ordinals.VonNeumannHierarchy
import MkLib.SetTheory.Theorems.ClassOfOrdinalsIsTransitive
import MkLib.SetTheory.Theorems.NoOrdinalContainsItself
import MkLib.SetTheory.Theorems.OrderedPairCharacterization
import MkLib.SetTheory.Theorems.OrderedPairIsElement
import MkLib.SetTheory.Theorems.OrdinalMembershipHelpers
import MkLib.SetTheory.Theorems.OrdinalsAreComparable
import MkLib.SetTheory.Theorems.OrdinalsClassWellFounded
import MkLib.SetTheory.Theorems.Replacement
import MkLib.SetTheory.Theorems.SubsetOfElement

namespace MkLib

theorem emptyClass_mem_ordinals : (∅ : Class) ∈ ordinals :=
  (mem_ordinals_iff' ∅).mpr emptyClass_isOrdinal

theorem succMk_mem_ordinals {β : Class} (hβ : β ∈ ordinals) :
    succMk β (mem_implies_isElement β ordinals hβ) ∈ ordinals :=
  (mem_ordinals_iff' _).mpr
    (succMk_isOrdinal_of_isOrdinal ((mem_ordinals_iff' β).mp hβ))

theorem mem_succMk_self {β : Class} (hβ : IsElement β) :
    β ∈ succMk β hβ :=
  (mem_succMk_iff β β hβ).mpr (Or.inr rfl)

/-- Chosen rank of a member: some ordinal $\beta$ with $w \in \vonNeumann_\beta$. -/
noncomputable def chosenRankOfMem (z w : Class) (_hw : w ∈ z)
    (h : ∃ β, ∃ (hβ : β ∈ ordinals), w ∈ vonNeumannLevel β hβ) : Class :=
  Classical.choose h

theorem chosenRankOfMem_mem_ordinals (z w : Class) (_hw : w ∈ z)
    (h : ∃ β, ∃ (hβ : β ∈ ordinals), w ∈ vonNeumannLevel β hβ) :
    chosenRankOfMem z w _hw h ∈ ordinals :=
  (Classical.choose_spec h).1

theorem chosenRankOfMem_mem_level (z w : Class) (_hw : w ∈ z)
    (h : ∃ β, ∃ (hβ : β ∈ ordinals), w ∈ vonNeumannLevel β hβ) :
    w ∈ vonNeumannLevel (chosenRankOfMem z w _hw h)
      (chosenRankOfMem_mem_ordinals z w _hw h) :=
  (Classical.choose_spec h).2

/-- Successor of the chosen rank. -/
noncomputable def chosenSuccRank (z w : Class) (hw : w ∈ z)
    (h : ∃ β, ∃ (hβ : β ∈ ordinals), w ∈ vonNeumannLevel β hβ) : Class :=
  succMk (chosenRankOfMem z w hw h)
    (mem_implies_isElement _ ordinals (chosenRankOfMem_mem_ordinals z w hw h))

theorem chosenSuccRank_mem_ordinals (z w : Class) (hw : w ∈ z)
    (h : ∃ β, ∃ (hβ : β ∈ ordinals), w ∈ vonNeumannLevel β hβ) :
    chosenSuccRank z w hw h ∈ ordinals :=
  succMk_mem_ordinals (chosenRankOfMem_mem_ordinals z w hw h)

theorem chosenRank_mem_chosenSuccRank (z w : Class) (hw : w ∈ z)
    (h : ∃ β, ∃ (hβ : β ∈ ordinals), w ∈ vonNeumannLevel β hβ) :
    chosenRankOfMem z w hw h ∈ chosenSuccRank z w hw h :=
  mem_succMk_self _

/-! ### Graph $w \mapsto \successor(\beta_w)$ -/

def succRankGraphFormula (z : Class)
    (hind : ∀ w, w ∈ z → ∃ β, ∃ (hβ : β ∈ ordinals), w ∈ vonNeumannLevel β hβ)
    (v : Fin 1 → Class) : Prop :=
  ∃ w, ∃ (hw : w ∈ z), ∃ (hwElem : IsElement w),
    ∃ (hσ : IsElement (chosenSuccRank z w hw (hind w hw))),
      v 0 = orderedPair w (chosenSuccRank z w hw (hind w hw)) hwElem hσ

theorem succRankGraphFormula_iff (z : Class)
    (hind : ∀ w, w ∈ z → ∃ β, ∃ (hβ : β ∈ ordinals), w ∈ vonNeumannLevel β hβ)
    (p : Class) :
    succRankGraphFormula z hind (Fin.cases p Fin.elim0) ↔
      ∃ w, ∃ (hw : w ∈ z), ∃ (hwElem : IsElement w),
        ∃ (hσ : IsElement (chosenSuccRank z w hw (hind w hw))),
          p = orderedPair w (chosenSuccRank z w hw (hind w hw)) hwElem hσ := by
  simp [succRankGraphFormula]

noncomputable def succRankGraph (z : Class)
    (hind : ∀ w, w ∈ z → ∃ β, ∃ (hβ : β ∈ ordinals), w ∈ vonNeumannLevel β hβ) : Class :=
  Classical.choose (schemaOfClassComprehension (n := 0) (succRankGraphFormula z hind) Fin.elim0)

theorem mem_succRankGraph_iff (z : Class)
    (hind : ∀ w, w ∈ z → ∃ β, ∃ (hβ : β ∈ ordinals), w ∈ vonNeumannLevel β hβ)
    (p : Class) :
    p ∈ succRankGraph z hind ↔
      succRankGraphFormula z hind (Fin.cases p Fin.elim0) ∧ IsElement p :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0) (succRankGraphFormula z hind) Fin.elim0) p

theorem mem_succRankGraph_iff' (z : Class)
    (hind : ∀ w, w ∈ z → ∃ β, ∃ (hβ : β ∈ ordinals), w ∈ vonNeumannLevel β hβ)
    (p : Class) :
    p ∈ succRankGraph z hind ↔
      ∃ w, ∃ (hw : w ∈ z), ∃ (hwElem : IsElement w),
        ∃ (hσ : IsElement (chosenSuccRank z w hw (hind w hw))),
          p = orderedPair w (chosenSuccRank z w hw (hind w hw)) hwElem hσ ∧
            IsElement p := by
  rw [mem_succRankGraph_iff, succRankGraphFormula_iff]
  constructor
  · rintro ⟨⟨w, hw, hwElem, hσ, heq⟩, hp⟩
    exact ⟨w, hw, hwElem, hσ, heq, hp⟩
  · rintro ⟨w, hw, hwElem, hσ, heq, hp⟩
    exact ⟨⟨w, hw, hwElem, hσ, heq⟩, hp⟩

theorem isFunction_succRankGraph (z : Class)
    (hind : ∀ w, w ∈ z → ∃ β, ∃ (hβ : β ∈ ordinals), w ∈ vonNeumannLevel β hβ) :
    IsFunction (succRankGraph z hind) := by
  intro x y y' hx hy hy' hxy hxy'
  rcases (mem_succRankGraph_iff' z hind (orderedPair x y hx hy)).mp hxy with
    ⟨w₁, hw₁, hw₁Elem, hσ₁, heq₁, _⟩
  rcases (mem_succRankGraph_iff' z hind (orderedPair x y' hx hy')).mp hxy' with
    ⟨w₂, hw₂, hw₂Elem, hσ₂, heq₂, _⟩
  have ⟨hx1, hy1⟩ := orderedPair_eq_components hx hy hw₁Elem hσ₁ heq₁
  have ⟨hx2, hy2⟩ := orderedPair_eq_components hx hy' hw₂Elem hσ₂ heq₂
  have hw12 : w₁ = w₂ := hx1.symm.trans hx2
  subst hw12
  exact hy1.trans hy2.symm

theorem relationDomain_succRankGraph_eq (z : Class)
    (hind : ∀ w, w ∈ z → ∃ β, ∃ (hβ : β ∈ ordinals), w ∈ vonNeumannLevel β hβ) :
    relationDomain (succRankGraph z hind) = z := by
  apply extensionality
  intro x
  constructor
  · intro hxdom
    rcases (mem_relationDomain_iff' (succRankGraph z hind) x).mp hxdom with ⟨y, hx, hy, hxy⟩
    rcases (mem_succRankGraph_iff' z hind (orderedPair x y hx hy)).mp hxy with
      ⟨w, hw, hwElem, hσ, heq, _⟩
    have ⟨rfl, _⟩ := (orderedPair_eq_iff hx hy hwElem hσ).mp heq
    exact hw
  · intro hx
    have hxElem : IsElement x := mem_implies_isElement x z hx
    have hσOrd := chosenSuccRank_mem_ordinals z x hx (hind x hx)
    have hσElem : IsElement (chosenSuccRank z x hx (hind x hx)) :=
      mem_implies_isElement _ ordinals hσOrd
    have hmem :
        orderedPair x (chosenSuccRank z x hx (hind x hx)) hxElem hσElem ∈
          succRankGraph z hind :=
      (mem_succRankGraph_iff' z hind _).mpr
        ⟨x, hx, hxElem, hσElem, rfl, isElement_orderedPair _ _ hxElem hσElem⟩
    exact (mem_relationDomain_iff' _ _).mpr
      ⟨chosenSuccRank z x hx (hind x hx), hxElem, hσElem, hmem⟩

theorem isElement_relationDomain_succRankGraph {z : Class} (hz : IsElement z)
    (hind : ∀ w, w ∈ z → ∃ β, ∃ (hβ : β ∈ ordinals), w ∈ vonNeumannLevel β hβ) :
    IsElement (relationDomain (succRankGraph z hind)) := by
  rw [relationDomain_succRankGraph_eq z hind]
  exact hz

theorem isElement_relationRange_succRankGraph {z : Class} (hz : IsElement z)
    (hind : ∀ w, w ∈ z → ∃ β, ∃ (hβ : β ∈ ordinals), w ∈ vonNeumannLevel β hβ) :
    IsElement (relationRange (succRankGraph z hind)) :=
  replacement (isFunction_succRankGraph z hind)
    (isElement_relationDomain_succRankGraph hz hind)

theorem mem_relationRange_succRankGraph_iff' (z : Class)
    (hind : ∀ w, w ∈ z → ∃ β, ∃ (hβ : β ∈ ordinals), w ∈ vonNeumannLevel β hβ)
    (σ : Class) :
    σ ∈ relationRange (succRankGraph z hind) ↔
      ∃ w, ∃ (hw : w ∈ z), σ = chosenSuccRank z w hw (hind w hw) := by
  constructor
  · intro hσ
    rcases (mem_relationRange_iff' (succRankGraph z hind) σ).mp hσ with ⟨w, hwElem, hσElem, hmem⟩
    rcases (mem_succRankGraph_iff' z hind (orderedPair w σ hwElem hσElem)).mp hmem with
      ⟨w', hw', hw'Elem, hσ', heq, _⟩
    have ⟨_hwEq, hσEq⟩ := (orderedPair_eq_iff hwElem hσElem hw'Elem hσ').mp heq
    exact ⟨w', hw', hσEq⟩
  · rintro ⟨w, hw, rfl⟩
    have hwElem : IsElement w := mem_implies_isElement w z hw
    have hσOrd := chosenSuccRank_mem_ordinals z w hw (hind w hw)
    have hσElem : IsElement (chosenSuccRank z w hw (hind w hw)) :=
      mem_implies_isElement _ ordinals hσOrd
    refine (mem_relationRange_iff' _ _).mpr ⟨w, hwElem, hσElem, ?_⟩
    exact (mem_succRankGraph_iff' z hind _).mpr
      ⟨w, hw, hwElem, hσElem, rfl, isElement_orderedPair _ _ hwElem hσElem⟩

/-- Supremum of successor-ranks of members of $z$. -/
noncomputable def rankSup (z : Class)
    (hind : ∀ w, w ∈ z → ∃ β, ∃ (hβ : β ∈ ordinals), w ∈ vonNeumannLevel β hβ) : Class :=
  classUnion (relationRange (succRankGraph z hind))

theorem rankSup_subset_ordinals (z : Class)
    (hind : ∀ w, w ∈ z → ∃ β, ∃ (hβ : β ∈ ordinals), w ∈ vonNeumannLevel β hβ) :
    rankSup z hind ⊆ ordinals := by
  intro α hα
  rcases (mem_classUnion_iff (relationRange (succRankGraph z hind)) α).mp hα with ⟨σ, hσRan, hασ⟩
  rcases (mem_relationRange_succRankGraph_iff' z hind σ).mp hσRan with ⟨w, hw, rfl⟩
  have hσOrd := chosenSuccRank_mem_ordinals z w hw (hind w hw)
  exact ordinals_isTransitiveClass _ hσOrd _ hασ

theorem isElement_rankSup {z : Class} (hz : IsElement z)
    (hind : ∀ w, w ∈ z → ∃ β, ∃ (hβ : β ∈ ordinals), w ∈ vonNeumannLevel β hβ) :
    IsElement (rankSup z hind) :=
  isElement_classUnion _ (isElement_relationRange_succRankGraph hz hind)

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
    (hY : IsElement Y) (hYtr : IsTransitiveClass Y) (hYsub : Y ⊆ ordinals) :
    IsOrdinal Y :=
  ⟨hY, hYtr, isWellOrderedByMembershipOn_of_subset hYsub ordinals_isWellOrderedByMembershipOn⟩

theorem rankSup_isTransitive (z : Class)
    (hind : ∀ w, w ∈ z → ∃ β, ∃ (hβ : β ∈ ordinals), w ∈ vonNeumannLevel β hβ) :
    IsTransitiveClass (rankSup z hind) := by
  intro α hα β hβα
  rcases (mem_classUnion_iff (relationRange (succRankGraph z hind)) α).mp hα with ⟨σ, hσRan, hασ⟩
  rcases (mem_relationRange_succRankGraph_iff' z hind σ).mp hσRan with ⟨w, hw, rfl⟩
  have hσOrd := chosenSuccRank_mem_ordinals z w hw (hind w hw)
  have hσTr : IsTransitiveClass (chosenSuccRank z w hw (hind w hw)) :=
    ((mem_ordinals_iff' _).mp hσOrd).2.1
  have hβσ : β ∈ chosenSuccRank z w hw (hind w hw) := hσTr α hασ β hβα
  exact (mem_classUnion_iff _ _).mpr ⟨chosenSuccRank z w hw (hind w hw), hσRan, hβσ⟩

theorem rankSup_mem_ordinals {z : Class} (hz : IsElement z)
    (hind : ∀ w, w ∈ z → ∃ β, ∃ (hβ : β ∈ ordinals), w ∈ vonNeumannLevel β hβ) :
    rankSup z hind ∈ ordinals :=
  (mem_ordinals_iff' _).mpr
    (isOrdinal_of_transitive_members_ordinals (isElement_rankSup hz hind)
      (rankSup_isTransitive z hind) (rankSup_subset_ordinals z hind))

theorem chosenRank_mem_rankSup (z : Class)
    (hind : ∀ w, w ∈ z → ∃ β, ∃ (hβ : β ∈ ordinals), w ∈ vonNeumannLevel β hβ)
    (w : Class) (hw : w ∈ z) :
    chosenRankOfMem z w hw (hind w hw) ∈ rankSup z hind := by
  have hσRan :
      chosenSuccRank z w hw (hind w hw) ∈ relationRange (succRankGraph z hind) :=
    (mem_relationRange_succRankGraph_iff' z hind _).mpr ⟨w, hw, rfl⟩
  exact (mem_classUnion_iff _ _).mpr
    ⟨chosenSuccRank z w hw (hind w hw), hσRan, chosenRank_mem_chosenSuccRank z w hw (hind w hw)⟩

theorem mem_vonNeumannLevel_of_mem_z_hind (z : Class)
    (hind : ∀ w, w ∈ z → ∃ β, ∃ (hβ : β ∈ ordinals), w ∈ vonNeumannLevel β hβ)
    (w : Class) (hw : w ∈ z) (hα : rankSup z hind ∈ ordinals) :
    w ∈ vonNeumannLevel (rankSup z hind) hα := by
  have hβ := chosenRankOfMem_mem_ordinals z w hw (hind w hw)
  have hwβ := chosenRankOfMem_mem_level z w hw (hind w hw)
  have hβα : chosenRankOfMem z w hw (hind w hw) ∈ rankSup z hind :=
    chosenRank_mem_rankSup z hind w hw
  exact vonNeumannLevel_mono hβ hα hβα w hwβ

theorem subset_vonNeumannLevel_rankSup {z : Class} (hz : IsElement z)
    (hind : ∀ w, w ∈ z → ∃ β, ∃ (hβ : β ∈ ordinals), w ∈ vonNeumannLevel β hβ) :
    z ⊆ vonNeumannLevel (rankSup z hind) (rankSup_mem_ordinals hz hind) := by
  intro w hw
  exact mem_vonNeumannLevel_of_mem_z_hind z hind w hw (rankSup_mem_ordinals hz hind)

theorem mem_vonNeumannUniverse_of_hind {z : Class} (hz : IsElement z)
    (hind : ∀ w, w ∈ z → ∃ β, ∃ (hβ : β ∈ ordinals), w ∈ vonNeumannLevel β hβ) :
    z ∈ vonNeumannUniverse := by
  have hα := rankSup_mem_ordinals hz hind
  have hzSub := subset_vonNeumannLevel_rankSup hz hind
  have hzSucc := mem_vonNeumannLevel_succ_of_subset hα hz hzSub
  refine (mem_vonNeumannUniverse_iff' z).mpr
    ⟨succMk (rankSup z hind) (mem_implies_isElement _ ordinals hα),
      succMk_mem_ordinals hα, hzSucc⟩

/-- Under $\in$-induction, every element lies in the von Neumann universe. -/
theorem universe_subset_vonNeumannUniverse : universeClass ⊆ vonNeumannUniverse := by
  intro z hzU
  have hz : IsElement z := (mem_universeClass_iff_isElement z).mp hzU
  exact epsilon_induction
    (φ := fun t => t ∈ vonNeumannUniverse)
    (fun u hu hind =>
      mem_vonNeumannUniverse_of_hind hu fun w hw =>
        (mem_vonNeumannUniverse_iff' w).mp (hind w hw))
    z hz

theorem vonNeumannUniverse_eq_universe : vonNeumannUniverse = universeClass := by
  apply extensionality
  intro z
  constructor
  · intro hz
    exact vonNeumannUniverse_subset_universe z hz
  · intro hz
    exact universe_subset_vonNeumannUniverse z hz

/-! ### Converse: $\vonNeumann = \universe$ implies Foundation -/

def ranksOfMembersFormula (x : Class) (v : Fin 1 → Class) : Prop :=
  ∃ y, ∃ (_hy : y ∈ x), ∃ (hβ : v 0 ∈ ordinals), y ∈ vonNeumannLevel (v 0) hβ

theorem ranksOfMembersFormula_iff (x β : Class) :
    ranksOfMembersFormula x (Fin.cases β Fin.elim0) ↔
      ∃ y, ∃ (_hy : y ∈ x), ∃ (hβ : β ∈ ordinals), y ∈ vonNeumannLevel β hβ := by
  simp [ranksOfMembersFormula]

noncomputable def ranksOfMembers (x : Class) : Class :=
  Classical.choose (schemaOfClassComprehension (n := 0) (ranksOfMembersFormula x) Fin.elim0)

theorem mem_ranksOfMembers_iff (x β : Class) :
    β ∈ ranksOfMembers x ↔
      ranksOfMembersFormula x (Fin.cases β Fin.elim0) ∧ IsElement β :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0) (ranksOfMembersFormula x) Fin.elim0) β

theorem mem_ranksOfMembers_iff' (x β : Class) :
    β ∈ ranksOfMembers x ↔
      ∃ y, ∃ (_hy : y ∈ x), ∃ (hβ : β ∈ ordinals), y ∈ vonNeumannLevel β hβ := by
  rw [mem_ranksOfMembers_iff, ranksOfMembersFormula_iff]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ?_⟩
    rcases h with ⟨_, _, hβ, _⟩
    exact mem_implies_isElement β ordinals hβ

theorem ranksOfMembers_subset_ordinals (x : Class) : ranksOfMembers x ⊆ ordinals := by
  intro β hβ
  rcases (mem_ranksOfMembers_iff' x β).mp hβ with ⟨_, _, hOrd, _⟩
  exact hOrd

theorem ranksOfMembers_nonempty_of_mem_vonNeumannUniverse {x a : Class}
    (ha : a ∈ x) (haV : a ∈ vonNeumannUniverse) :
    ∃ β, β ∈ ranksOfMembers x := by
  rcases (mem_vonNeumannUniverse_iff' a).mp haV with ⟨β, hβ, haβ⟩
  exact ⟨β, (mem_ranksOfMembers_iff' x β).mpr ⟨a, ha, hβ, haβ⟩⟩

theorem foundation_of_vonNeumannUniverse_eq_universe
    (hVU : vonNeumannUniverse = universeClass) :
    ∀ x : Class, x ≠ emptyClass → ∃ y, y ∈ x ∧ ∀ w, w ∈ y → w ∉ x := by
  intro x hxne
  rcases Classical.em (ClassHasNoMembers x) with hempty | hne
  · exact absurd (eq_emptyClass_iff_classHasNoMembers.mpr hempty) hxne
  · rcases Classical.not_forall.mp hne with ⟨a, ha⟩
    have ha' : a ∈ x := Classical.not_not.mp ha
    have haElem : IsElement a := mem_implies_isElement a x ha'
    have haU : a ∈ universeClass := (mem_universeClass_iff_isElement a).mpr haElem
    have haV : a ∈ vonNeumannUniverse := by rw [hVU]; exact haU
    have hneR : ∃ β, β ∈ ranksOfMembers x :=
      ranksOfMembers_nonempty_of_mem_vonNeumannUniverse ha' haV
    rcases ordinals_class_wellFounded (ranksOfMembers_subset_ordinals x) hneR with
      ⟨β, hβR, hβmin⟩
    rcases (mem_ranksOfMembers_iff' x β).mp hβR with ⟨y, hy, hβ, hyβ⟩
    refine ⟨y, hy, fun w hw => ?_⟩
    intro hyw
    rcases exists_level_subset_of_mem_vonNeumannLevel hβ hyβ with ⟨α, hα, hαβ, hySub⟩
    have hwα : w ∈ vonNeumannLevel α hα := hySub w hw
    have hαR : α ∈ ranksOfMembers x :=
      (mem_ranksOfMembers_iff' x α).mpr ⟨w, hyw, hα, hwα⟩
    rcases hβmin hαR with hβα | heq
    · exact not_mem_of_mem_isOrdinal ((mem_ordinals_iff' β).mp hβ) hαβ hβα
    · have hαα : α ∈ α := heq ▸ hαβ
      exact not_mem_self_of_isOrdinal ((mem_ordinals_iff' α).mp hα) hαα

theorem von_neumann_eq_universe_iff_foundation :
    vonNeumannUniverse = universeClass ↔
      (∀ x : Class, x ≠ emptyClass → ∃ y, y ∈ x ∧ ∀ w, w ∈ y → w ∉ x) := by
  constructor
  · exact foundation_of_vonNeumannUniverse_eq_universe
  · intro _hFound
    exact vonNeumannUniverse_eq_universe

end MkLib
