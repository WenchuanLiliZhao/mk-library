/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/J27aGCyrBhZtlIsox0r7E

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.CartesianProduct
import MkLib.SetTheory.Definitions.Classes.EmptyClass
import MkLib.SetTheory.Definitions.Relations.MembershipRelationOn
import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Definitions.Relations.RelationFrom
import MkLib.SetTheory.Definitions.Classes.UniversalClass
import MkLib.SetTheory.Definitions.Orderings.WellFounded
import MkLib.SetTheory.Definitions.Orderings.WellOrdering
import MkLib.MemImpliesIsElement
import MkLib.SetTheory.Axioms.Extensionality
import MkLib.SetTheory.Axioms.SchemaOfClassComprehension
import MkLib.SetTheory.Definitions.GlobalChoiceFunction
import MkLib.SetTheory.Definitions.Ordinals.OrdinalNumber
import MkLib.SetTheory.Definitions.Ordinals.VonNeumannHierarchy
import MkLib.SetTheory.Theorems.NoOrdinalContainsItself
import MkLib.SetTheory.Theorems.OrderedPairCharacterization
import MkLib.SetTheory.Theorems.OrderedPairIsElement
import MkLib.SetTheory.Theorems.OrdinalMembershipHelpers
import MkLib.SetTheory.Theorems.OrdinalsAreComparable
import MkLib.SetTheory.Theorems.OrdinalsClassWellFounded
import MkLib.SetTheory.Theorems.VonNeumannCoversUniverse
import MkLib.SetTheory.Theorems.VonNeumannLevelsWellOrdered
import MkLib.SetTheory.Theorems.WellOrderingTheorem
import MkLib.SetTheory.Theorems.ClassOfOrdinalsIsTransitive

namespace MkLib

/-! ### Rank of a set: least ordinal α with x ∈ V_α -/

def ranksOfFormula (x : Class) (v : Fin 1 → Class) : Prop :=
  ∃ (hα : v 0 ∈ ordinals), x ∈ vonNeumannLevel (v 0) hα

theorem ranksOfFormula_iff (x α : Class) :
    ranksOfFormula x (Fin.cases α Fin.elim0) ↔
      ∃ (hα : α ∈ ordinals), x ∈ vonNeumannLevel α hα := by
  simp [ranksOfFormula]

noncomputable def ranksOf (x : Class) : Class :=
  Classical.choose (schemaOfClassComprehension (n := 0) (ranksOfFormula x) Fin.elim0)

theorem mem_ranksOf_iff (x α : Class) :
    α ∈ ranksOf x ↔ ranksOfFormula x (Fin.cases α Fin.elim0) ∧ IsElement α :=
  Classical.choose_spec (schemaOfClassComprehension (n := 0) (ranksOfFormula x) Fin.elim0) α

theorem mem_ranksOf_iff' (x α : Class) :
    α ∈ ranksOf x ↔ ∃ (hα : α ∈ ordinals), x ∈ vonNeumannLevel α hα := by
  rw [mem_ranksOf_iff, ranksOfFormula_iff]
  refine Iff.intro (fun h => h.1) (fun ⟨hα, hx⟩ =>
    ⟨⟨hα, hx⟩, mem_implies_isElement α ordinals hα⟩)

theorem ranksOf_subset_ordinals (x : Class) : ranksOf x ⊆ ordinals := by
  intro α hα
  rcases (mem_ranksOf_iff' x α).mp hα with ⟨hOrd, _⟩
  exact hOrd

theorem ranksOf_nonempty_of_mem_universe {x : Class} (hx : x ∈ universeClass) :
    ∃ α, α ∈ ranksOf x := by
  have hxV : x ∈ vonNeumannUniverse :=
    vonNeumannUniverse_eq_universe ▸ hx
  rcases (mem_vonNeumannUniverse_iff' x).mp hxV with ⟨α, hα, hxα⟩
  exact ⟨α, (mem_ranksOf_iff' x α).mpr ⟨hα, hxα⟩⟩

/-- Least von Neumann rank of `x ∈ U`. -/
noncomputable def leastRank (x : Class) (hx : x ∈ universeClass) : Class :=
  Classical.choose
    (ordinals_class_wellFounded (ranksOf_subset_ordinals x)
      (ranksOf_nonempty_of_mem_universe hx))

theorem leastRank_mem_ranksOf (x : Class) (hx : x ∈ universeClass) :
    leastRank x hx ∈ ranksOf x :=
  (Classical.choose_spec
    (ordinals_class_wellFounded (ranksOf_subset_ordinals x)
      (ranksOf_nonempty_of_mem_universe hx))).1

theorem leastRank_is_least (x : Class) (hx : x ∈ universeClass) :
    ∀ ⦃β⦄ (_ : β ∈ ranksOf x),
      leastRank x hx ∈ β ∨ leastRank x hx = β :=
  (Classical.choose_spec
    (ordinals_class_wellFounded (ranksOf_subset_ordinals x)
      (ranksOf_nonempty_of_mem_universe hx))).2

theorem leastRank_mem_ordinals (x : Class) (hx : x ∈ universeClass) :
    leastRank x hx ∈ ordinals :=
  ranksOf_subset_ordinals x (leastRank x hx) (leastRank_mem_ranksOf x hx)

theorem mem_level_of_leastRank (x : Class) (hx : x ∈ universeClass) :
    x ∈ vonNeumannLevel (leastRank x hx) (leastRank_mem_ordinals x hx) :=
  (mem_ranksOf_iff' x (leastRank x hx)).mp (leastRank_mem_ranksOf x hx) |>.2

theorem mem_level_of_leastRank_eq (x : Class) (hx : x ∈ universeClass)
    {α : Class} (hα : α ∈ ordinals) (heq : leastRank x hx = α) :
    x ∈ vonNeumannLevel α hα := by
  have hx0 := mem_level_of_leastRank x hx
  subst heq
  exact hx0

/-! ### Chosen well-ordering on each von Neumann level -/

noncomputable def chosenLevelWO (ε : Class) (hε : IsGlobalChoiceFunction ε)
    (α : Class) (hα : α ∈ ordinals) : Class :=
  Classical.choose (von_neumann_levels_well_ordered_by_global_choice hε α hα)

theorem isWellOrderingOn_chosenLevelWO (ε : Class) (hε : IsGlobalChoiceFunction ε)
    (α : Class) (hα : α ∈ ordinals) :
    IsWellOrderingOn (chosenLevelWO ε hε α hα) (vonNeumannLevel α hα) :=
  Classical.choose_spec (von_neumann_levels_well_ordered_by_global_choice hε α hα)

/-- Transport level WO along equality of the ordinal argument (proof IR). -/
theorem chosenLevelWO_eq_of_eq (ε : Class) (hε : IsGlobalChoiceFunction ε)
    {α β : Class} (hα : α ∈ ordinals) (hβ : β ∈ ordinals) (heq : α = β) :
    chosenLevelWO ε hε α hα = chosenLevelWO ε hε β hβ := by
  subst heq
  rfl

/-! ### Global well-ordering on the universe -/

/--
  `x ⪯ y` iff `rank(x) ∈ rank(y)`, or ranks equal and `x ⪯_rank y` in the level WO.
-/
def globalWOFormula (ε : Class) (hε : IsGlobalChoiceFunction ε) (v : Fin 1 → Class) : Prop :=
  ∃ x y, ∃ (hx : x ∈ universeClass) (hy : y ∈ universeClass),
    v 0 = orderedPair x y (mem_implies_isElement x universeClass hx)
      (mem_implies_isElement y universeClass hy) ∧
    (let rx := leastRank x hx
     let ry := leastRank y hy
     let hrx := leastRank_mem_ordinals x hx
     rx ∈ ry ∨
       (rx = ry ∧
         orderedPair x y (mem_implies_isElement x universeClass hx)
           (mem_implies_isElement y universeClass hy) ∈
             chosenLevelWO ε hε rx hrx))

theorem globalWOFormula_iff (ε : Class) (hε : IsGlobalChoiceFunction ε) (p : Class) :
    globalWOFormula ε hε (Fin.cases p Fin.elim0) ↔
      ∃ x y, ∃ (hx : x ∈ universeClass) (hy : y ∈ universeClass),
        p = orderedPair x y (mem_implies_isElement x universeClass hx)
          (mem_implies_isElement y universeClass hy) ∧
        (leastRank x hx ∈ leastRank y hy ∨
          (leastRank x hx = leastRank y hy ∧
            orderedPair x y (mem_implies_isElement x universeClass hx)
              (mem_implies_isElement y universeClass hy) ∈
                chosenLevelWO ε hε (leastRank x hx) (leastRank_mem_ordinals x hx))) := by
  simp [globalWOFormula]

noncomputable def globalWO (ε : Class) (hε : IsGlobalChoiceFunction ε) : Class :=
  Classical.choose
    (schemaOfClassComprehension (n := 0) (globalWOFormula ε hε) Fin.elim0)

theorem mem_globalWO_iff (ε : Class) (hε : IsGlobalChoiceFunction ε) (p : Class) :
    p ∈ globalWO ε hε ↔
      globalWOFormula ε hε (Fin.cases p Fin.elim0) ∧ IsElement p :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0) (globalWOFormula ε hε) Fin.elim0) p

theorem mem_globalWO_iff' (ε : Class) (hε : IsGlobalChoiceFunction ε)
    {x y : Class} (hx : x ∈ universeClass) (hy : y ∈ universeClass) :
    orderedPair x y (mem_implies_isElement x universeClass hx)
        (mem_implies_isElement y universeClass hy) ∈ globalWO ε hε ↔
      leastRank x hx ∈ leastRank y hy ∨
        (leastRank x hx = leastRank y hy ∧
          orderedPair x y (mem_implies_isElement x universeClass hx)
            (mem_implies_isElement y universeClass hy) ∈
              chosenLevelWO ε hε (leastRank x hx) (leastRank_mem_ordinals x hx)) := by
  rw [mem_globalWO_iff, globalWOFormula_iff]
  refine Iff.intro (fun h => ?_) (fun h => ?_)
  · rcases h.1 with ⟨x', y', hx', hy', heq, hord⟩
    obtain ⟨rfl, rfl⟩ :=
      (orderedPair_eq_iff (mem_implies_isElement x universeClass hx)
        (mem_implies_isElement y universeClass hy)
        (mem_implies_isElement x' universeClass hx')
        (mem_implies_isElement y' universeClass hy')).mp heq
    exact hord
  · exact ⟨⟨x, y, hx, hy, rfl, h⟩,
      isElement_orderedPair x y (mem_implies_isElement x universeClass hx)
        (mem_implies_isElement y universeClass hy)⟩

theorem isRelationFrom_globalWO (ε : Class) (hε : IsGlobalChoiceFunction ε) :
    IsRelationFrom (globalWO ε hε) universeClass universeClass := by
  intro p hp
  rcases (mem_globalWO_iff ε hε p).mp hp with ⟨hform, _⟩
  rcases (globalWOFormula_iff ε hε p).mp hform with ⟨x, y, hx, hy, heq, _⟩
  rw [heq]
  exact (mem_cartesianProduct_iff' universeClass universeClass _).mpr
    ⟨x, y, mem_implies_isElement x universeClass hx,
      mem_implies_isElement y universeClass hy, rfl, hx, hy⟩

theorem isReflexiveOn_globalWO (ε : Class) (hε : IsGlobalChoiceFunction ε) :
    IsReflexiveOn (globalWO ε hε) universeClass := by
  intro x hx
  have hrx := leastRank_mem_ordinals x hx
  have hxLev := mem_level_of_leastRank x hx
  have hWO := isWellOrderingOn_chosenLevelWO ε hε (leastRank x hx) hrx
  have hrefl := hWO.1.1.1.2.1 hxLev
  exact (mem_globalWO_iff' ε hε hx hx).mpr (Or.inr ⟨rfl, hrefl⟩)

theorem mem_universe_of_mem_globalWO_left (ε : Class) (hε : IsGlobalChoiceFunction ε)
    {x y : Class} (hx : IsElement x) (hy : IsElement y)
    (hxy : orderedPair x y hx hy ∈ globalWO ε hε) : x ∈ universeClass := by
  rcases (mem_cartesianProduct_iff' universeClass universeClass _).mp
      (isRelationFrom_globalWO ε hε hxy) with ⟨_, _, _, _, heq, hxU, _⟩
  obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hx hy _ _).mp heq
  exact hxU

theorem mem_universe_of_mem_globalWO_right (ε : Class) (hε : IsGlobalChoiceFunction ε)
    {x y : Class} (hx : IsElement x) (hy : IsElement y)
    (hxy : orderedPair x y hx hy ∈ globalWO ε hε) : y ∈ universeClass := by
  rcases (mem_cartesianProduct_iff' universeClass universeClass _).mp
      (isRelationFrom_globalWO ε hε hxy) with ⟨_, _, _, _, heq, _, hyU⟩
  obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hx hy _ _).mp heq
  exact hyU

theorem isAntisymmetricOn_globalWO (ε : Class) (hε : IsGlobalChoiceFunction ε) :
    IsAntisymmetricOn (globalWO ε hε) universeClass := by
  intro x y hxU hyU hx hy hxy hyx
  rcases (mem_globalWO_iff' ε hε hxU hyU).mp hxy with hlt | ⟨heq, hlev⟩
  · rcases (mem_globalWO_iff' ε hε hyU hxU).mp hyx with hlt' | ⟨heq', _⟩
    · exact False.elim (not_mem_of_mem_isOrdinal
        ((mem_ordinals_iff' (leastRank x hxU)).mp (leastRank_mem_ordinals x hxU))
        hlt' hlt)
    · exact False.elim (not_mem_self_of_isOrdinal
        ((mem_ordinals_iff' (leastRank x hxU)).mp (leastRank_mem_ordinals x hxU))
        (heq' ▸ hlt))
  · rcases (mem_globalWO_iff' ε hε hyU hxU).mp hyx with hlt' | ⟨_, hlev'⟩
    · exact False.elim (not_mem_self_of_isOrdinal
        ((mem_ordinals_iff' (leastRank y hyU)).mp (leastRank_mem_ordinals y hyU))
        (heq.symm ▸ hlt'))
    · have hrx := leastRank_mem_ordinals x hxU
      have hWO := isWellOrderingOn_chosenLevelWO ε hε (leastRank x hxU) hrx
      have hxLev := mem_level_of_leastRank x hxU
      have hyLev := mem_level_of_leastRank_eq y hyU hrx heq.symm
      have hWOeq := chosenLevelWO_eq_of_eq ε hε hrx (leastRank_mem_ordinals y hyU) heq
      exact hWO.1.1.2 hxLev hyLev hlev (hWOeq.symm ▸ hlev')

theorem isTransitive_globalWO (ε : Class) (hε : IsGlobalChoiceFunction ε) :
    IsTransitive (globalWO ε hε) := by
  intro x y z hx hy hz hxy hyz
  have hxU := mem_universe_of_mem_globalWO_left ε hε hx hy hxy
  have hyU := mem_universe_of_mem_globalWO_right ε hε hx hy hxy
  have hzU := mem_universe_of_mem_globalWO_right ε hε hy hz hyz
  have hxy' : orderedPair x y (mem_implies_isElement x universeClass hxU)
      (mem_implies_isElement y universeClass hyU) ∈ globalWO ε hε := hxy
  have hyz' : orderedPair y z (mem_implies_isElement y universeClass hyU)
      (mem_implies_isElement z universeClass hzU) ∈ globalWO ε hε := hyz
  rcases (mem_globalWO_iff' ε hε hxU hyU).mp hxy' with hltxy | ⟨heqxy, hlevxy⟩
  · rcases (mem_globalWO_iff' ε hε hyU hzU).mp hyz' with hltyz | ⟨heqyz, _⟩
    · have hrz := leastRank_mem_ordinals z hzU
      have htrans := ((mem_ordinals_iff' (leastRank z hzU)).mp hrz).2.1
      exact (mem_globalWO_iff' ε hε hxU hzU).mpr
        (Or.inl (htrans (leastRank y hyU) hltyz (leastRank x hxU) hltxy))
    · exact (mem_globalWO_iff' ε hε hxU hzU).mpr (Or.inl (heqyz ▸ hltxy))
  · rcases (mem_globalWO_iff' ε hε hyU hzU).mp hyz' with hltyz | ⟨heqyz, hlevyz⟩
    · exact (mem_globalWO_iff' ε hε hxU hzU).mpr (Or.inl (heqxy.symm ▸ hltyz))
    · have heqxz : leastRank x hxU = leastRank z hzU := heqxy.trans heqyz
      have hrx := leastRank_mem_ordinals x hxU
      have hWO := isWellOrderingOn_chosenLevelWO ε hε (leastRank x hxU) hrx
      have hxLev := mem_level_of_leastRank x hxU
      have hyLev := mem_level_of_leastRank_eq y hyU hrx heqxy.symm
      have hzLev := mem_level_of_leastRank_eq z hzU hrx heqxz.symm
      have hWOy := chosenLevelWO_eq_of_eq ε hε hrx (leastRank_mem_ordinals y hyU) heqxy
      have hlevyz' : orderedPair y z (mem_implies_isElement y universeClass hyU)
          (mem_implies_isElement z universeClass hzU) ∈
          chosenLevelWO ε hε (leastRank x hxU) hrx :=
        hWOy.symm ▸ hlevyz
      have hlevxz := hWO.1.1.1.2.2 hx hy hz hlevxy hlevyz'
      exact (mem_globalWO_iff' ε hε hxU hzU).mpr (Or.inr ⟨heqxz, hlevxz⟩)

theorem isConnectedOn_globalWO (ε : Class) (hε : IsGlobalChoiceFunction ε) :
    IsConnectedOn (globalWO ε hε) universeClass := by
  intro x y hx hy hne
  have hrx := leastRank_mem_ordinals x hx
  have hry := leastRank_mem_ordinals y hy
  rcases ordinals_are_comparable (leastRank x hx) ((mem_ordinals_iff' _).mp hrx)
      (leastRank y hy) ((mem_ordinals_iff' _).mp hry) with hlt | heq | hgt
  · exact Or.inl ((mem_globalWO_iff' ε hε hx hy).mpr (Or.inl hlt))
  · have hWO := isWellOrderingOn_chosenLevelWO ε hε (leastRank x hx) hrx
    have hxLev := mem_level_of_leastRank x hx
    have hyLev := mem_level_of_leastRank_eq y hy hrx heq.symm
    rcases hWO.1.2 hxLev hyLev hne with hxy | hyx
    · exact Or.inl ((mem_globalWO_iff' ε hε hx hy).mpr (Or.inr ⟨heq, hxy⟩))
    · have hWOeq := chosenLevelWO_eq_of_eq ε hε hrx hry heq
      exact Or.inr ((mem_globalWO_iff' ε hε hy hx).mpr
        (Or.inr ⟨heq.symm, hWOeq ▸ hyx⟩))
  · exact Or.inr ((mem_globalWO_iff' ε hε hy hx).mpr (Or.inl hgt))
/-- Ranks of members of a nonempty subclass of the universe. -/
def ranksOfClassFormula (Y : Class) (v : Fin 1 → Class) : Prop :=
  ∃ x, ∃ (_hxY : x ∈ Y), ∃ (hxU : x ∈ universeClass), v 0 = leastRank x hxU

theorem ranksOfClassFormula_iff (Y α : Class) :
    ranksOfClassFormula Y (Fin.cases α Fin.elim0) ↔
      ∃ x, ∃ (_hxY : x ∈ Y), ∃ (hxU : x ∈ universeClass), α = leastRank x hxU := by
  simp [ranksOfClassFormula]

noncomputable def ranksOfClass (Y : Class) : Class :=
  Classical.choose
    (schemaOfClassComprehension (n := 0) (ranksOfClassFormula Y) Fin.elim0)

theorem mem_ranksOfClass_iff (Y α : Class) :
    α ∈ ranksOfClass Y ↔
      ranksOfClassFormula Y (Fin.cases α Fin.elim0) ∧ IsElement α :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0) (ranksOfClassFormula Y) Fin.elim0) α

theorem mem_ranksOfClass_iff' (Y α : Class) :
    α ∈ ranksOfClass Y ↔
      ∃ x, ∃ (_hxY : x ∈ Y), ∃ (hxU : x ∈ universeClass), α = leastRank x hxU := by
  rw [mem_ranksOfClass_iff, ranksOfClassFormula_iff]
  refine Iff.intro (fun h => h.1) (fun ⟨x, hxY, hxU, heq⟩ =>
    ⟨⟨x, hxY, hxU, heq⟩, heq ▸ mem_implies_isElement _ ordinals (leastRank_mem_ordinals x hxU)⟩)

theorem ranksOfClass_subset_ordinals (Y : Class) : ranksOfClass Y ⊆ ordinals := by
  intro α hα
  rcases (mem_ranksOfClass_iff' Y α).mp hα with ⟨x, _, hxU, heq⟩
  exact heq ▸ leastRank_mem_ordinals x hxU

theorem ranksOfClass_nonempty {Y : Class} (hY : Y ⊆ universeClass) (hne : ∃ x, x ∈ Y) :
    ∃ α, α ∈ ranksOfClass Y := by
  rcases hne with ⟨x, hxY⟩
  have hxU := hY x hxY
  exact ⟨leastRank x hxU, (mem_ranksOfClass_iff' Y _).mpr ⟨x, hxY, hxU, rfl⟩⟩

/-- Slice of `Y` at a fixed rank `α`. -/
def levelSliceFormula (Y α : Class) (v : Fin 1 → Class) : Prop :=
  v 0 ∈ Y ∧ ∃ (hxU : v 0 ∈ universeClass), leastRank (v 0) hxU = α

theorem levelSliceFormula_iff (Y α x : Class) :
    levelSliceFormula Y α (Fin.cases x Fin.elim0) ↔
      x ∈ Y ∧ ∃ (hxU : x ∈ universeClass), leastRank x hxU = α := by
  simp [levelSliceFormula]

noncomputable def levelSlice (Y α : Class) : Class :=
  Classical.choose
    (schemaOfClassComprehension (n := 0) (levelSliceFormula Y α) Fin.elim0)

theorem mem_levelSlice_iff (Y α x : Class) :
    x ∈ levelSlice Y α ↔
      levelSliceFormula Y α (Fin.cases x Fin.elim0) ∧ IsElement x :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0) (levelSliceFormula Y α) Fin.elim0) x

theorem mem_levelSlice_iff' (Y α x : Class) :
    x ∈ levelSlice Y α ↔
      x ∈ Y ∧ ∃ (hxU : x ∈ universeClass), leastRank x hxU = α := by
  rw [mem_levelSlice_iff, levelSliceFormula_iff]
  refine Iff.intro (fun h => h.1) (fun ⟨hxY, hxU, heq⟩ =>
    ⟨⟨hxY, hxU, heq⟩, mem_implies_isElement x universeClass hxU⟩)

theorem levelSlice_subset_level (Y α : Class) (hα : α ∈ ordinals) :
    levelSlice Y α ⊆ vonNeumannLevel α hα := by
  intro x hx
  rcases (mem_levelSlice_iff' Y α x).mp hx with ⟨_, hxU, heq⟩
  exact heq ▸ mem_level_of_leastRank x hxU

theorem levelSlice_nonempty_of_rank {Y α : Class}
    (hαR : α ∈ ranksOfClass Y) : ∃ x, x ∈ levelSlice Y α := by
  rcases (mem_ranksOfClass_iff' Y α).mp hαR with ⟨x, hxY, hxU, heq⟩
  exact ⟨x, (mem_levelSlice_iff' Y α x).mpr ⟨hxY, hxU, heq.symm⟩⟩

theorem isWellFoundedOn_globalWO (ε : Class) (hε : IsGlobalChoiceFunction ε) :
    IsWellFoundedOn (globalWO ε hε) universeClass := by
  refine ⟨isRelationFrom_globalWO ε hε, ?_⟩
  intro Y hYsub hne
  rcases ordinals_class_wellFounded (ranksOfClass_subset_ordinals Y)
      (ranksOfClass_nonempty hYsub hne) with ⟨α, hαR, hαmin⟩
  have hαOrd : α ∈ ordinals := ranksOfClass_subset_ordinals Y α hαR
  have hWO := isWellOrderingOn_chosenLevelWO ε hε α hαOrd
  have hSliceSub := levelSlice_subset_level Y α hαOrd
  have hSliceNe := levelSlice_nonempty_of_rank hαR
  rcases hWO.2.2 hSliceSub hSliceNe with ⟨m, hmSlice, hmin⟩
  have hmY : m ∈ Y := (mem_levelSlice_iff' Y α m).mp hmSlice |>.1
  have hmU : m ∈ universeClass := hYsub m hmY
  refine ⟨m, hmY, fun z hzY => ?_⟩
  have hzU : z ∈ universeClass := hYsub z hzY
  have hmRank : leastRank m hmU = α :=
    (mem_levelSlice_iff' Y α m).mp hmSlice |>.2.2
  have hzRankMem : leastRank z hzU ∈ ranksOfClass Y :=
    (mem_ranksOfClass_iff' Y _).mpr ⟨z, hzY, hzU, rfl⟩
  rcases hαmin hzRankMem with hαlt | hαeq
  · exact Or.inl ((mem_globalWO_iff' ε hε hmU hzU).mpr
      (Or.inl (hmRank ▸ hαlt)))
  · have hzSlice : z ∈ levelSlice Y α :=
      (mem_levelSlice_iff' Y α z).mpr ⟨hzY, hzU, hαeq.symm⟩
    rcases hmin hzSlice with hlev | heqmz
    · refine Or.inl ((mem_globalWO_iff' ε hε hmU hzU).mpr (Or.inr ⟨hmRank.trans hαeq, ?_⟩))
      have hrm := leastRank_mem_ordinals m hmU
      have hWOeq := chosenLevelWO_eq_of_eq ε hε hαOrd hrm hmRank.symm
      -- `orderedPair` ignores `IsElement` proofs, so the pair from the level WF
      -- coincides with the pair used by `mem_globalWO_iff'`.
      exact hWOeq ▸ hlev
    · exact Or.inr heqmz

theorem isWellOrderingOn_globalWO (ε : Class) (hε : IsGlobalChoiceFunction ε) :
    IsWellOrderingOn (globalWO ε hε) universeClass :=
  ⟨⟨⟨⟨isRelationFrom_globalWO ε hε, isReflexiveOn_globalWO ε hε,
        isTransitive_globalWO ε hε⟩,
      isAntisymmetricOn_globalWO ε hε⟩,
    isConnectedOn_globalWO ε hε⟩,
    isWellFoundedOn_globalWO ε hε⟩

theorem global_choice_implies_universe_well_ordered
    {ε : Class} (hε : IsGlobalChoiceFunction ε) :
    UniverseWellOrdered :=
  ⟨globalWO ε hε, isWellOrderingOn_globalWO ε hε⟩

theorem global_choice_implies_well_ordering_theorem
    {ε : Class} (hε : IsGlobalChoiceFunction ε) (Y : Class) :
    ∃ R, IsWellOrderingOn R Y :=
  well_ordering_theorem (global_choice_implies_universe_well_ordered hε)

end MkLib
