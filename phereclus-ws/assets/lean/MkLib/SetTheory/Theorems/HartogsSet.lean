/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/HYLGQzL643InzGQj7yX1b

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Functions.Bijective
import MkLib.SetTheory.Definitions.PairsAndProducts.CartesianProduct
import MkLib.SetTheory.Definitions.Functions.EmbedsInto
import MkLib.SetTheory.Definitions.Classes.EmptyClass
import MkLib.SetTheory.Definitions.Functions.Function
import MkLib.SetTheory.Definitions.Functions.FunctionFrom
import MkLib.SetTheory.Definitions.Functions.FunctionFromInto
import MkLib.SetTheory.Definitions.Functions.FunctionValue
import MkLib.SetTheory.Definitions.Functions.Injective
import MkLib.SetTheory.Definitions.Relations.MembershipRelationOn
import MkLib.SetTheory.Definitions.Orderings.OrderIsomorphism
import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Definitions.Orderings.Ordering
import MkLib.SetTheory.Definitions.Orderings.OrderingInduced
import MkLib.SetTheory.Definitions.Classes.PowerClass
import MkLib.SetTheory.Definitions.Orderings.Preorder
import MkLib.SetTheory.Definitions.Relations.RelationCompose
import MkLib.SetTheory.Definitions.Relations.RelationDomain
import MkLib.SetTheory.Definitions.Relations.RelationInverse
import MkLib.SetTheory.Definitions.Relations.RelationRange
import MkLib.SetTheory.Definitions.Orderings.TotalOrdering
import MkLib.SetTheory.Definitions.Orderings.TransitiveClass
import MkLib.SetTheory.Definitions.Classes.UniversalClass
import MkLib.SetTheory.Definitions.Orderings.WellFounded
import MkLib.SetTheory.Definitions.Orderings.WellOrdering
import MkLib.MemImpliesIsElement
import MkLib.SetTheory.Axioms.Extensionality
import MkLib.SetTheory.Axioms.PowerSet
import MkLib.SetTheory.Axioms.SchemaOfClassComprehension
import MkLib.SetTheory.Definitions.Ordinals.OrdinalNumber
import MkLib.SetTheory.Theorems.BuraliForti
import MkLib.SetTheory.Theorems.CartesianProductIsElement
import MkLib.SetTheory.Theorems.ClassOfOrdinalsIsTransitive
import MkLib.SetTheory.Theorems.DedekindInfiniteIffCountableEmbedding
import MkLib.SetTheory.Theorems.EmbedsIntoTransitive
import MkLib.SetTheory.Theorems.NoOrdinalContainsItself
import MkLib.SetTheory.Theorems.OrderIsomorphismProperties
import MkLib.SetTheory.Theorems.OrderedPairCharacterization
import MkLib.SetTheory.Theorems.OrderedPairIsElement
import MkLib.SetTheory.Theorems.OrdinalMembershipHelpers
import MkLib.SetTheory.Theorems.OrdinalsAreComparable
import MkLib.SetTheory.Theorems.OrdinalsClassWellFounded
import MkLib.SetTheory.Theorems.Replacement
import MkLib.SetTheory.Theorems.RepresentationTheoremWellOrderedSets
import MkLib.SetTheory.Theorems.SubsetOfElement

namespace MkLib

/-! ### Hartogs class -/

def hartogsFormula (A : Class) (v : Fin 1 → Class) : Prop :=
  v 0 ∈ ordinals ∧ embedsInto (v 0) A

theorem hartogsFormula_iff (A α : Class) :
    hartogsFormula A (Fin.cases α Fin.elim0) ↔ α ∈ ordinals ∧ embedsInto α A := by
  simp [hartogsFormula]

noncomputable def hartogs (A : Class) : Class :=
  Classical.choose (schemaOfClassComprehension (n := 0) (hartogsFormula A) Fin.elim0)

theorem mem_hartogs_iff (A α : Class) :
    α ∈ hartogs A ↔ hartogsFormula A (Fin.cases α Fin.elim0) ∧ IsElement α :=
  Classical.choose_spec (schemaOfClassComprehension (n := 0) (hartogsFormula A) Fin.elim0) α

theorem mem_hartogs_iff' (A α : Class) :
    α ∈ hartogs A ↔ α ∈ ordinals ∧ embedsInto α A := by
  rw [mem_hartogs_iff, hartogsFormula_iff]
  refine Iff.intro (fun h => h.1) (fun h => ?_)
  exact ⟨h, (mem_ordinals_iff' α).mp h.1 |>.1⟩

theorem hartogs_subset_ordinals (A : Class) : hartogs A ⊆ ordinals :=
  fun α hα => (mem_hartogs_iff' A α).mp hα |>.1

/-! ### Inclusion embeddings -/

theorem relationDomain_diagonalOn (S : Class) : relationDomain (diagonalOn S) = S := by
  apply extensionality
  intro z
  constructor
  · intro hz
    rw [mem_relationDomain_iff'] at hz
    obtain ⟨y, hx, hy, hxy⟩ := hz
    rcases (mem_diagonalOn_iff S (orderedPair z y hx hy)).mp hxy with ⟨⟨x, hx', hS, heq⟩, _⟩
    obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hx hy hx' hx').mp heq
    exact hS
  · intro hz
    rw [mem_relationDomain_iff']
    let hz' := mem_implies_isElement z S hz
    exact ⟨z, hz', hz', mem_diagonalOn_pair hz' hz⟩

theorem embedsInto_of_subset {X Y : Class} (hY : IsElement Y) (hXY : X ⊆ Y) :
    embedsInto X Y := by
  have hinj : IsInjectionFromInto (diagonalOn X) X Y :=
    isInjectionFromInto_diagonalOn hY hXY
  exact embedsInto_of_isInjectionFromInto hinj

theorem embedsInto_of_mem_isOrdinal {α β : Class} (hα : IsOrdinal α) (hβα : β ∈ α) :
    embedsInto β α :=
  embedsInto_of_subset hα.1 (subset_of_mem_isTransitiveClass hβα hα.2.1)

/-! ### Transitivity of Hartogs -/

theorem hartogs_isTransitive (A : Class) : IsTransitiveClass (hartogs A) := by
  intro α hα β hβα
  rcases (mem_hartogs_iff' A α).mp hα with ⟨hαOrd, hαemb⟩
  have hαIsOrd : IsOrdinal α := (mem_ordinals_iff' α).mp hαOrd
  have hβembα : embedsInto β α := embedsInto_of_mem_isOrdinal hαIsOrd hβα
  have hβembA : embedsInto β A := embedsInto_trans hβembα hαemb
  have hβOrd : β ∈ ordinals := ordinals_isTransitiveClass α hαOrd β hβα
  exact (mem_hartogs_iff' A β).mpr ⟨hβOrd, hβembA⟩

theorem eq_ordinals_of_transitive_proper_subclass {H : Class}
    (hHsub : H ⊆ ordinals) (hHtr : IsTransitiveClass H) (hHne : ¬IsElement H) :
    H = ordinals := by
  apply extensionality
  intro α
  constructor
  · exact fun hα => hHsub α hα
  · intro hαOrd
    by_cases hαH : α ∈ H
    · exact hαH
    · have hαIsOrd : IsOrdinal α := (mem_ordinals_iff' α).mp hαOrd
      have hHsubα : H ⊆ α := by
        intro β hβH
        have hβOrd : β ∈ ordinals := hHsub β hβH
        have hβIsOrd : IsOrdinal β := (mem_ordinals_iff' β).mp hβOrd
        rcases ordinals_are_comparable β hβIsOrd α hαIsOrd with hβα | heq | hαβ
        · exact hβα
        · subst heq
          exact absurd hβH hαH
        · exact absurd (hHtr β hβH α hαβ) hαH
      exact absurd (subset_of_element hαIsOrd.1 hHsubα) hHne

/-! ### Well-orderings of subsets of A (for set-hood) -/

def inducedWellOrderFormula (f : Class) (v : Fin 1 → Class) : Prop :=
  ∃ u w, ∃ (hu : IsElement u) (hw : IsElement w),
    v 0 = orderedPair u w hu hw ∧
      u ∈ relationRange f ∧ w ∈ relationRange f ∧
        (u = w ∨
          ∃ x y, ∃ (hx : IsElement x) (hy : IsElement y),
            orderedPair x u hx hu ∈ f ∧ orderedPair y w hy hw ∈ f ∧ x ∈ y)

theorem inducedWellOrderFormula_iff (f p : Class) :
    inducedWellOrderFormula f (Fin.cases p Fin.elim0) ↔
      ∃ u w, ∃ (hu : IsElement u) (hw : IsElement w),
        p = orderedPair u w hu hw ∧
          u ∈ relationRange f ∧ w ∈ relationRange f ∧
            (u = w ∨
              ∃ x y, ∃ (hx : IsElement x) (hy : IsElement y),
                orderedPair x u hx hu ∈ f ∧ orderedPair y w hy hw ∈ f ∧ x ∈ y) := by
  simp [inducedWellOrderFormula]

noncomputable def inducedWellOrder (f : Class) : Class :=
  Classical.choose
    (schemaOfClassComprehension (n := 0) (inducedWellOrderFormula f) Fin.elim0)

theorem mem_inducedWellOrder_iff (f p : Class) :
    p ∈ inducedWellOrder f ↔
      inducedWellOrderFormula f (Fin.cases p Fin.elim0) ∧ IsElement p :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0) (inducedWellOrderFormula f) Fin.elim0) p

theorem mem_inducedWellOrder_iff' (f p : Class) :
    p ∈ inducedWellOrder f ↔
      ∃ u w, ∃ (hu : IsElement u) (hw : IsElement w),
        p = orderedPair u w hu hw ∧
          u ∈ relationRange f ∧ w ∈ relationRange f ∧
            (u = w ∨
              ∃ x y, ∃ (hx : IsElement x) (hy : IsElement y),
                orderedPair x u hx hu ∈ f ∧ orderedPair y w hy hw ∈ f ∧ x ∈ y) := by
  rw [mem_inducedWellOrder_iff, inducedWellOrderFormula_iff]
  refine Iff.intro (fun ⟨hform, _⟩ => hform)
    (fun ⟨u, w, hu, hw, heq, huRan, hwRan, hord⟩ =>
      ⟨⟨u, w, hu, hw, heq, huRan, hwRan, hord⟩, heq ▸ isElement_orderedPair u w hu hw⟩)

theorem inducedWellOrder_subset_cartesianProduct_range (f : Class) :
    inducedWellOrder f ⊆ cartesianProduct (relationRange f) (relationRange f) := by
  intro p hp
  rcases (mem_inducedWellOrder_iff' f p).mp hp with ⟨u, w, hu, hw, heq, huRan, hwRan, _⟩
  rw [heq]
  exact (mem_cartesianProduct_iff' (relationRange f) (relationRange f) _).mpr
    ⟨u, w, hu, hw, rfl, huRan, hwRan⟩

theorem mem_inducedWellOrder_pair {f u w : Class} (hu : IsElement u) (hw : IsElement w)
    (huRan : u ∈ relationRange f) (hwRan : w ∈ relationRange f)
    (hord : u = w ∨
      ∃ x y, ∃ (hx : IsElement x) (hy : IsElement y),
        orderedPair x u hx hu ∈ f ∧ orderedPair y w hy hw ∈ f ∧ x ∈ y) :
    orderedPair u w hu hw ∈ inducedWellOrder f :=
  (mem_inducedWellOrder_iff' f _).mpr ⟨u, w, hu, hw, rfl, huRan, hwRan, hord⟩

theorem exists_preimage_of_mem_range {f α A u : Class}
    (_hf : IsFunctionFrom f α A) (hdom : relationDomain f = α)
    (huRan : u ∈ relationRange f) :
    ∃ x, ∃ (hx : IsElement x) (hu : IsElement u),
      x ∈ α ∧ orderedPair x u hx hu ∈ f := by
  rcases (mem_relationRange_iff' f u).mp huRan with ⟨x, hx, hu, hxu⟩
  have hxdom : x ∈ relationDomain f := (mem_relationDomain_iff' f x).mpr ⟨u, hx, hu, hxu⟩
  exact ⟨x, hx, hu, hdom.symm ▸ hxdom, hxu⟩

private theorem pair_mem_congr {f x u : Class} (hx : IsElement x) (hu hu' : IsElement u)
    (h : orderedPair x u hx hu ∈ f) : orderedPair x u hx hu' ∈ f := by
  simpa [orderedPair] using h

theorem isRelationFrom_inducedWellOrder (f : Class) :
    IsRelationFrom (inducedWellOrder f) (relationRange f) (relationRange f) := by
  intro p hp
  exact inducedWellOrder_subset_cartesianProduct_range f p hp

theorem isReflexiveOn_inducedWellOrder (f : Class) :
    IsReflexiveOn (inducedWellOrder f) (relationRange f) := by
  intro u huRan
  let hu := mem_implies_isElement u (relationRange f) huRan
  exact mem_inducedWellOrder_pair hu hu huRan huRan (Or.inl rfl)

theorem isAntisymmetricOn_inducedWellOrder {f α A : Class}
    (hα : IsOrdinal α) (_hf : IsFunctionFrom f α A) (hinj : IsInjective f)
    (hdom : relationDomain f = α) :
    IsAntisymmetricOn (inducedWellOrder f) (relationRange f) := by
  intro u w huRan hwRan hu hw huw hwu
  rcases (mem_inducedWellOrder_iff' f _).mp huw with ⟨u₁, w₁, hu₁, hw₁, heq₁, _, _, hord₁⟩
  obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hu hw hu₁ hw₁).mp heq₁
  rcases hord₁ with heq | ⟨x, y, hx, hy, hxu, hyw, hxy⟩
  · exact heq
  · rcases (mem_inducedWellOrder_iff' f _).mp hwu with ⟨w₂, u₂, hw₂, hu₂, heq₂, _, _, hord₂⟩
    obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hw hu hw₂ hu₂).mp heq₂
    rcases hord₂ with heq' | ⟨y', x', hy', hx', hyw', hxu', hyx⟩
    · exact heq'.symm
    · have hy_eq : y = y' := hinj hy hy' hw hyw hyw'
      have hx_eq : x = x' := hinj hx hx' hu hxu hxu'
      subst hy_eq hx_eq
      have hyα : y ∈ α := by
        have hydom : y ∈ relationDomain f :=
          (mem_relationDomain_iff' f y).mpr ⟨w, hy, hw, hyw⟩
        exact hdom.symm ▸ hydom
      have hyOrd : IsOrdinal y :=
        (mem_ordinals_iff' y).mp (ordinals_isTransitiveClass α ((mem_ordinals_iff' α).mpr hα) y hyα)
      exact False.elim (not_mem_of_mem_isOrdinal hyOrd hxy hyx)

theorem isTransitive_inducedWellOrder {f α A : Class}
    (hα : IsOrdinal α) (hf : IsFunctionFrom f α A) (hinj : IsInjective f)
    (hdom : relationDomain f = α) :
    IsTransitive (inducedWellOrder f) := by
  intro u w z hu hw hz huw hwz
  have huRan : u ∈ relationRange f := by
    rcases (mem_cartesianProduct_iff' (relationRange f) (relationRange f) _).mp
      (inducedWellOrder_subset_cartesianProduct_range f _ huw) with ⟨_, _, _, _, heq, huR, _⟩
    obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hu hw _ _).mp heq
    exact huR
  have hwRan : w ∈ relationRange f := by
    rcases (mem_cartesianProduct_iff' (relationRange f) (relationRange f) _).mp
      (inducedWellOrder_subset_cartesianProduct_range f _ huw) with ⟨_, _, _, _, heq, _, hwR⟩
    obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hu hw _ _).mp heq
    exact hwR
  have hzRan : z ∈ relationRange f := by
    rcases (mem_cartesianProduct_iff' (relationRange f) (relationRange f) _).mp
      (inducedWellOrder_subset_cartesianProduct_range f _ hwz) with ⟨_, _, _, _, heq, _, hzR⟩
    obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hw hz _ _).mp heq
    exact hzR
  rcases (mem_inducedWellOrder_iff' f _).mp huw with ⟨u₁, w₁, hu₁, hw₁, heq₁, _, _, hord₁⟩
  obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hu hw hu₁ hw₁).mp heq₁
  rcases (mem_inducedWellOrder_iff' f _).mp hwz with ⟨w₂, z₂, hw₂, hz₂, heq₂, _, _, hord₂⟩
  obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hw hz hw₂ hz₂).mp heq₂
  rcases hord₁ with heqUW | ⟨x, y, hx, hy, hxu, hyw, hxy⟩
  · subst heqUW
    exact hwz
  · rcases hord₂ with heqWZ | ⟨y', z', hy', hz', hyw', hzz, hyz⟩
    · subst heqWZ
      exact huw
    · have hy_eq : y = y' := hinj hy hy' hw hyw hyw'
      subst hy_eq
      have hxα : x ∈ α := hdom.symm ▸
        (mem_relationDomain_iff' f x).mpr ⟨u, hx, hu, hxu⟩
      have hyα : y ∈ α := hdom.symm ▸
        (mem_relationDomain_iff' f y).mpr ⟨w, hy, hw, hyw⟩
      have hz'α : z' ∈ α := hdom.symm ▸
        (mem_relationDomain_iff' f z').mpr ⟨z, hz', hz, hzz⟩
      have hxz : x ∈ z' ∨ x = z' := by
        rcases Classical.em (x = z') with heq | hne
        · exact Or.inr heq
        · left
          exact mem_trans_of_isOrdinal hα hxα hyα hz'α hxy hyz
      refine mem_inducedWellOrder_pair hu hz huRan hzRan ?_
      rcases hxz with hlt | heq
      · exact Or.inr ⟨x, z', hx, hz', hxu, hzz, hlt⟩
      · subst heq
        have heqUZ : u = z := hf.2 hx hu hz hxu hzz
        exact Or.inl heqUZ

theorem isConnectedOn_inducedWellOrder {f α A : Class}
    (hα : IsOrdinal α) (hf : IsFunctionFrom f α A) (_hinj : IsInjective f)
    (hdom : relationDomain f = α) :
    IsConnectedOn (inducedWellOrder f) (relationRange f) := by
  intro u w huRan hwRan hne
  let hu := mem_implies_isElement u (relationRange f) huRan
  let hw := mem_implies_isElement w (relationRange f) hwRan
  rcases exists_preimage_of_mem_range hf hdom huRan with ⟨x, hx, hu', hxα, hxu⟩
  rcases exists_preimage_of_mem_range hf hdom hwRan with ⟨y, hy, hw', hyα, hyw⟩
  have hxu' : orderedPair x u hx hu ∈ f := by simpa [orderedPair] using hxu
  have hyw' : orderedPair y w hy hw ∈ f := by simpa [orderedPair] using hyw
  rcases ordinals_are_comparable x
      ((mem_ordinals_iff' x).mp (ordinals_isTransitiveClass α ((mem_ordinals_iff' α).mpr hα) x hxα))
      y ((mem_ordinals_iff' y).mp (ordinals_isTransitiveClass α ((mem_ordinals_iff' α).mpr hα) y hyα)) with
    hxy | heq | hyx
  · exact Or.inl (mem_inducedWellOrder_pair hu hw huRan hwRan
      (Or.inr ⟨x, y, hx, hy, hxu', hyw', hxy⟩))
  · subst heq
    have heqUW : u = w := hf.2 hx hu hw hxu' hyw'
    exact absurd heqUW hne
  · exact Or.inr (mem_inducedWellOrder_pair hw hu hwRan huRan
      (Or.inr ⟨y, x, hy, hx, hyw', hxu', hyx⟩))

private def inducedPreimageFormula (f Y : Class) (v : Fin 1 → Class) : Prop :=
  ∃ u, ∃ (hx : IsElement (v 0)) (hu : IsElement u),
    u ∈ Y ∧ orderedPair (v 0) u hx hu ∈ f

private theorem inducedPreimageFormula_iff (f Y x : Class) :
    inducedPreimageFormula f Y (Fin.cases x Fin.elim0) ↔
      ∃ u, ∃ (hx : IsElement x) (hu : IsElement u),
        u ∈ Y ∧ orderedPair x u hx hu ∈ f := by
  simp [inducedPreimageFormula]

private noncomputable def inducedPreimage (f Y : Class) : Class :=
  Classical.choose
    (schemaOfClassComprehension (n := 0) (inducedPreimageFormula f Y) Fin.elim0)

private theorem mem_inducedPreimage_iff (f Y x : Class) :
    x ∈ inducedPreimage f Y ↔
      inducedPreimageFormula f Y (Fin.cases x Fin.elim0) ∧ IsElement x :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0) (inducedPreimageFormula f Y) Fin.elim0) x

private theorem mem_inducedPreimage_iff' (f Y x : Class) :
    x ∈ inducedPreimage f Y ↔
      ∃ u, ∃ (hx : IsElement x) (hu : IsElement u),
        u ∈ Y ∧ orderedPair x u hx hu ∈ f := by
  rw [mem_inducedPreimage_iff, inducedPreimageFormula_iff]
  refine Iff.intro (fun h => h.1) (fun ⟨u, hx, hu, hY, hpair⟩ =>
    ⟨⟨u, hx, hu, hY, hpair⟩, hx⟩)

theorem isWellFoundedOn_inducedWellOrder {f α A : Class}
    (hα : IsOrdinal α) (hf : IsFunctionFrom f α A) (_hinj : IsInjective f)
    (hdom : relationDomain f = α) :
    IsWellFoundedOn (inducedWellOrder f) (relationRange f) := by
  refine ⟨isRelationFrom_inducedWellOrder f, ?_⟩
  intro Y hYsub ⟨u₀, hu₀Y⟩
  have hu₀Ran : u₀ ∈ relationRange f := hYsub u₀ hu₀Y
  rcases exists_preimage_of_mem_range hf hdom hu₀Ran with ⟨x₀, hx₀, hu₀, hx₀α, hx₀u₀⟩
  have hx₀P : x₀ ∈ inducedPreimage f Y :=
    (mem_inducedPreimage_iff' f Y x₀).mpr ⟨u₀, hx₀, hu₀, hu₀Y, hx₀u₀⟩
  have hPsubα : inducedPreimage f Y ⊆ α := by
    intro x hxP
    rcases (mem_inducedPreimage_iff' f Y x).mp hxP with ⟨u, hx, hu, _, hxu⟩
    exact hdom.symm ▸ (mem_relationDomain_iff' f x).mpr ⟨u, hx, hu, hxu⟩
  have hPne : ∃ x, x ∈ inducedPreimage f Y := ⟨x₀, hx₀P⟩
  rcases hα.2.2.2.2 with ⟨_, hminα⟩
  obtain ⟨x, hxP, hxmin⟩ := hminα hPsubα hPne
  rcases (mem_inducedPreimage_iff' f Y x).mp hxP with ⟨u, hx, hu, huY, hxu⟩
  have huRan : u ∈ relationRange f := hYsub u huY
  refine ⟨u, huY, ?_⟩
  intro w hwY
  let hu' := mem_implies_isElement u (relationRange f) huRan
  let hw' := mem_implies_isElement w (relationRange f) (hYsub w hwY)
  have hwRan : w ∈ relationRange f := hYsub w hwY
  rcases exists_preimage_of_mem_range hf hdom hwRan with ⟨y, hy, hw'', hyα, hyw⟩
  have hyP : y ∈ inducedPreimage f Y :=
    (mem_inducedPreimage_iff' f Y y).mpr ⟨w, hy, hw'', hwY, hyw⟩
  have hxu' : orderedPair x u hx hu' ∈ f := by simpa [orderedPair] using hxu
  have hyw' : orderedPair y w hy hw' ∈ f := by simpa [orderedPair] using hyw
  rcases hxmin (y := y) hyP with hxy | heq
  · left
    exact mem_inducedWellOrder_pair hu' hw' huRan hwRan
      (Or.inr ⟨x, y, hx, hy, hxu', hyw',
        (mem_membershipRelationOn_iff' α (hPsubα x hxP) (hPsubα y hyP)).mp hxy⟩)
  · right
    exact hf.2 hx hu' hw' hxu' (heq ▸ hyw')

theorem isWellOrderingOn_inducedWellOrder {f α A : Class}
    (hα : IsOrdinal α) (hf : IsFunctionFrom f α A) (hinj : IsInjective f)
    (hdom : relationDomain f = α) :
    IsWellOrderingOn (inducedWellOrder f) (relationRange f) := by
  refine ⟨?_, isWellFoundedOn_inducedWellOrder hα hf hinj hdom⟩
  refine ⟨?_, isConnectedOn_inducedWellOrder hα hf hinj hdom⟩
  refine ⟨?_, isAntisymmetricOn_inducedWellOrder hα hf hinj hdom⟩
  exact ⟨isRelationFrom_inducedWellOrder f, isReflexiveOn_inducedWellOrder f,
    isTransitive_inducedWellOrder hα hf hinj hdom⟩

theorem isFunctionFrom_to_range {f α A : Class}
    (hf : IsFunctionFrom f α A) :
    IsFunctionFrom f α (relationRange f) := by
  refine ⟨fun p hp => ?_, hf.2, hf.domain_eq⟩
  rcases (mem_cartesianProduct_iff' α A p).mp (hf.1 hp) with ⟨x, y, hx, hy, heq, hxα, _⟩
  subst heq
  have hyRan : y ∈ relationRange f :=
    (mem_relationRange_iff' f y).mpr ⟨x, hx, hy, hp⟩
  exact (mem_cartesianProduct_iff' α (relationRange f) _).mpr
    ⟨x, y, hx, hy, rfl, hxα, hyRan⟩

theorem isSurjectiveOnto_range (f : Class) : IsSurjectiveOnto f (relationRange f) :=
  rfl

theorem isBijectiveFrom_to_range {f α A : Class}
    (hf : IsFunctionFrom f α A) (hinj : IsInjective f) :
    IsBijectiveFrom f α (relationRange f) :=
  ⟨isFunctionFrom_to_range hf, hinj, isSurjectiveOnto_range f⟩

private theorem orderedPair_mem_congr {R x y : Class} (hx hx' : IsElement x) (hy hy' : IsElement y) :
    orderedPair x y hx hy ∈ R ↔ orderedPair x y hx' hy' ∈ R := by
  constructor <;> intro h <;> simpa [orderedPair] using h

theorem orderIso_inducedWellOrder {f α A : Class}
    (hα : IsOrdinal α) (hf : IsFunctionFrom f α A) (hinj : IsInjective f)
    (hdom : relationDomain f = α) :
    IsOrderIsomorphismFrom f α (relationRange f)
      (membershipRelationOn α) (orderingStrictPart (inducedWellOrder f) (relationRange f)) := by
  refine ⟨isBijectiveFrom_to_range hf hinj, hdom, ?_⟩
  intro x y hxα hyα hx hy hxdom hydom fx fy hfx hfy
  have hfxRan : fx ∈ relationRange f :=
    functionValue_mem_codomain (isFunctionFrom_to_range hf) hxα hx hxdom
  have hfyRan : fy ∈ relationRange f :=
    functionValue_mem_codomain (isFunctionFrom_to_range hf) hyα hy hydom
  have hpairx : orderedPair x fx hx hfx ∈ f :=
    (mem_functionValue_iff f x hx (isBijectiveFrom_to_range hf hinj).1.2 hxdom).2
  have hpairy : orderedPair y fy hy hfy ∈ f :=
    (mem_functionValue_iff f y hy (isBijectiveFrom_to_range hf hinj).1.2 hydom).2
  let hfx' := mem_implies_isElement fx (relationRange f) hfxRan
  let hfy' := mem_implies_isElement fy (relationRange f) hfyRan
  constructor
  · intro hxy
    have hxymem : x ∈ y := (mem_membershipRelationOn_iff' α hxα hyα).mp hxy
    have hne : fx ≠ fy := by
      intro heq
      have hpairy' : orderedPair y fx hy hfx ∈ f := by
        have heqPair : orderedPair y fx hy hfx = orderedPair y fy hy hfy := by
          simp only [orderedPair, heq]
        exact heqPair ▸ hpairy
      have heqxy : x = y := hinj hx hy hfx hpairx hpairy'
      subst heqxy
      exact not_mem_self_of_isOrdinal
        ((mem_ordinals_iff' x).mp (ordinals_isTransitiveClass α ((mem_ordinals_iff' α).mpr hα) x hxα))
        hxymem
    have hord : orderedPair fx fy hfx' hfy' ∈ inducedWellOrder f :=
      mem_inducedWellOrder_pair hfx' hfy' hfxRan hfyRan
        (Or.inr ⟨x, y, hx, hy,
          (orderedPair_mem_congr hx hx hfx hfx').mp hpairx,
          (orderedPair_mem_congr hy hy hfy hfy').mp hpairy, hxymem⟩)
    have hstrict' :
        orderedPair fx fy hfx' hfy' ∈
          orderingStrictPart (inducedWellOrder f) (relationRange f) :=
      (mem_orderingStrictPart_iff' (inducedWellOrder f) (relationRange f) hfxRan hfyRan).mpr
        ⟨hord, hne⟩
    exact (orderedPair_mem_congr hfx' hfx hfy' hfy).mp hstrict'
  · intro hstrict
    have hstrict' :
        orderedPair fx fy hfx' hfy' ∈
          orderingStrictPart (inducedWellOrder f) (relationRange f) :=
      (orderedPair_mem_congr hfx hfx' hfy hfy').mp hstrict
    rcases (mem_orderingStrictPart_iff' (inducedWellOrder f) (relationRange f) hfxRan hfyRan).mp
      hstrict' with ⟨hord, hne⟩
    rcases (mem_inducedWellOrder_iff' f _).mp hord with ⟨u, w, hu, hw, heq, _, _, hcase⟩
    obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hfx' hfy' hu hw).mp heq
    rcases hcase with heqUW | ⟨x', y', hx', hy', hx'u, hy'w, hx'y'⟩
    · exact absurd heqUW hne
    · have hx_eq : x = x' :=
        hinj hx hx' hfx hpairx ((orderedPair_mem_congr hx' hx' hu hfx).mp hx'u)
      have hy_eq : y = y' :=
        hinj hy hy' hfy hpairy ((orderedPair_mem_congr hy' hy' hw hfy).mp hy'w)
      subst hx_eq hy_eq
      exact (mem_membershipRelationOn_iff' α hxα hyα).mpr hx'y'

/-! ### Order-type class of well-orderings on subsets -/

def wellOrderRelOnSubsetFormula (A : Class) (v : Fin 1 → Class) : Prop :=
  v 0 ∈ powerClass (cartesianProduct A A) ∧
    ∃ X, X ∈ powerClass A ∧ IsWellOrderingOn (v 0) X ∧
      v 0 ⊆ cartesianProduct X X

theorem wellOrderRelOnSubsetFormula_iff (A R : Class) :
    wellOrderRelOnSubsetFormula A (Fin.cases R Fin.elim0) ↔
      R ∈ powerClass (cartesianProduct A A) ∧
        ∃ X, X ∈ powerClass A ∧ IsWellOrderingOn R X ∧ R ⊆ cartesianProduct X X := by
  simp [wellOrderRelOnSubsetFormula]

noncomputable def wellOrderRelsOnSubsets (A : Class) : Class :=
  Classical.choose
    (schemaOfClassComprehension (n := 0) (wellOrderRelOnSubsetFormula A) Fin.elim0)

theorem mem_wellOrderRelsOnSubsets_iff (A R : Class) :
    R ∈ wellOrderRelsOnSubsets A ↔
      wellOrderRelOnSubsetFormula A (Fin.cases R Fin.elim0) ∧ IsElement R :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0) (wellOrderRelOnSubsetFormula A) Fin.elim0) R

theorem mem_wellOrderRelsOnSubsets_iff' (A R : Class) :
    R ∈ wellOrderRelsOnSubsets A ↔
      R ∈ powerClass (cartesianProduct A A) ∧
        ∃ X, X ∈ powerClass A ∧ IsWellOrderingOn R X ∧ R ⊆ cartesianProduct X X := by
  rw [mem_wellOrderRelsOnSubsets_iff, wellOrderRelOnSubsetFormula_iff]
  refine Iff.intro (fun h => h.1) (fun h => ?_)
  exact ⟨h, (mem_powerClass_iff' (cartesianProduct A A) R).mp h.1 |>.1⟩

theorem wellOrderRelsOnSubsets_subset_power (A : Class) :
    wellOrderRelsOnSubsets A ⊆ powerClass (cartesianProduct A A) :=
  fun R hR => (mem_wellOrderRelsOnSubsets_iff' A R).mp hR |>.1

theorem isElement_wellOrderRelsOnSubsets {A : Class} (hA : IsElement A) :
    IsElement (wellOrderRelsOnSubsets A) :=
  subset_of_element
    (isElement_powerClass (cartesianProduct A A) (isElement_cartesianProduct A A hA hA))
    (wellOrderRelsOnSubsets_subset_power A)

/-! ### Order-type graph via representation -/

theorem exists_order_type_of_wellOrderRel {A R : Class}
    (hR : R ∈ wellOrderRelsOnSubsets A) :
    ∃ α, ∃ (_ : IsOrdinal α), ∃ X, X ∈ powerClass A ∧ IsWellOrderingOn R X ∧
      ∃ f, IsOrderIsomorphismFrom f X α (orderingStrictPart R X) (membershipRelationOn α) := by
  rcases (mem_wellOrderRelsOnSubsets_iff' A R).mp hR with ⟨_, ⟨X, hXpow, hWO, _⟩⟩
  have hX : IsElement X := (mem_powerClass_iff' A X).mp hXpow |>.1
  rcases representation_theorem_well_ordered_set hX hWO with ⟨α, hαOrd, f, hf⟩
  exact ⟨α, hαOrd, X, hXpow, hWO, f, hf⟩

noncomputable def chosenOrderType (A R : Class) (hR : R ∈ wellOrderRelsOnSubsets A) : Class :=
  Classical.choose (exists_order_type_of_wellOrderRel hR)

theorem chosenOrderType_isOrdinal {A R : Class} (hR : R ∈ wellOrderRelsOnSubsets A) :
    IsOrdinal (chosenOrderType A R hR) :=
  (Classical.choose_spec (exists_order_type_of_wellOrderRel hR)).1

theorem chosenOrderType_spec {A R : Class} (hR : R ∈ wellOrderRelsOnSubsets A) :
    ∃ X, X ∈ powerClass A ∧ IsWellOrderingOn R X ∧
      ∃ f, IsOrderIsomorphismFrom f X (chosenOrderType A R hR)
        (orderingStrictPart R X) (membershipRelationOn (chosenOrderType A R hR)) :=
  (Classical.choose_spec (exists_order_type_of_wellOrderRel hR)).2

def orderTypeGraphFormula (A : Class) (v : Fin 1 → Class) : Prop :=
  ∃ R, ∃ (hR : R ∈ wellOrderRelsOnSubsets A),
    ∃ (hRel : IsElement R) (hα : IsElement (chosenOrderType A R hR)),
      v 0 = orderedPair R (chosenOrderType A R hR) hRel hα

theorem orderTypeGraphFormula_iff (A p : Class) :
    orderTypeGraphFormula A (Fin.cases p Fin.elim0) ↔
      ∃ R, ∃ (hR : R ∈ wellOrderRelsOnSubsets A),
        ∃ (hRel : IsElement R) (hα : IsElement (chosenOrderType A R hR)),
          p = orderedPair R (chosenOrderType A R hR) hRel hα := by
  simp [orderTypeGraphFormula]

noncomputable def orderTypeGraph (A : Class) : Class :=
  Classical.choose
    (schemaOfClassComprehension (n := 0) (orderTypeGraphFormula A) Fin.elim0)

theorem mem_orderTypeGraph_iff (A p : Class) :
    p ∈ orderTypeGraph A ↔
      orderTypeGraphFormula A (Fin.cases p Fin.elim0) ∧ IsElement p :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0) (orderTypeGraphFormula A) Fin.elim0) p

theorem mem_orderTypeGraph_iff' (A p : Class) :
    p ∈ orderTypeGraph A ↔
      ∃ R, ∃ (hR : R ∈ wellOrderRelsOnSubsets A),
        ∃ (hRel : IsElement R) (hα : IsElement (chosenOrderType A R hR)),
          p = orderedPair R (chosenOrderType A R hR) hRel hα := by
  rw [mem_orderTypeGraph_iff, orderTypeGraphFormula_iff]
  refine Iff.intro (fun ⟨hform, _⟩ => hform)
    (fun ⟨R, hR, hRel, hα, heq⟩ =>
      ⟨⟨R, hR, hRel, hα, heq⟩, heq ▸ isElement_orderedPair R _ hRel hα⟩)

theorem isFunction_orderTypeGraph (A : Class) : IsFunction (orderTypeGraph A) := by
  intro R α β hR hα hβ hRα hRβ
  rcases (mem_orderTypeGraph_iff' A _).mp hRα with ⟨R₁, hR₁, hRel₁, hα₁, heq₁⟩
  obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hR hα hRel₁ hα₁).mp heq₁
  rcases (mem_orderTypeGraph_iff' A _).mp hRβ with ⟨R₂, hR₂, hRel₂, hβ₁, heq₂⟩
  obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hR hβ hRel₂ hβ₁).mp heq₂
  rfl

theorem relationDomain_orderTypeGraph_eq {A : Class} (_hA : IsElement A) :
    relationDomain (orderTypeGraph A) = wellOrderRelsOnSubsets A := by
  apply extensionality
  intro R
  constructor
  · intro hRdom
    rw [mem_relationDomain_iff'] at hRdom
    obtain ⟨α, hR, hα, hpair⟩ := hRdom
    rcases (mem_orderTypeGraph_iff' A _).mp hpair with ⟨R', hR', hRel, hα', heq⟩
    obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hR hα hRel hα').mp heq
    exact hR'
  · intro hRmem
    rw [mem_relationDomain_iff']
    let hRel := (mem_powerClass_iff' (cartesianProduct A A) R).mp
      ((mem_wellOrderRelsOnSubsets_iff' A R).mp hRmem |>.1) |>.1
    let hα := (chosenOrderType_isOrdinal hRmem).1
    refine ⟨chosenOrderType A R hRmem, hRel, hα, ?_⟩
    exact (mem_orderTypeGraph_iff' A _).mpr ⟨R, hRmem, hRel, hα, rfl⟩

theorem range_subset_of_embedsInto {f α A : Class}
    (hf : IsFunctionFrom f α A) : relationRange f ⊆ A := by
  intro y hy
  rcases (mem_relationRange_iff' f y).mp hy with ⟨x, hx, hy', hxy⟩
  rcases (mem_cartesianProduct_iff' α A _).mp (hf.1 hxy) with ⟨x', y', hx', hy'', heq, _, hyA⟩
  obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hx hy' hx' hy'').mp heq
  exact hyA

private theorem field_eq_of_wellOrderings {R X Y : Class}
    (hWOX : IsWellOrderingOn R X) (hWOY : IsWellOrderingOn R Y) : X = Y := by
  apply extensionality
  intro z
  constructor
  · intro hzX
    have hz := mem_implies_isElement z X hzX
    have hzz := hWOX.1.1.1.2.1 hzX
    rcases (mem_cartesianProduct_iff' Y Y _).mp (hWOY.1.1.1.1 hzz) with
      ⟨z₁, z₂, hz₁, hz₂, heq, hzY, _⟩
    obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hz hz hz₁ hz₂).mp heq
    exact hzY
  · intro hzY
    have hz := mem_implies_isElement z Y hzY
    have hzz := hWOY.1.1.1.2.1 hzY
    rcases (mem_cartesianProduct_iff' X X _).mp (hWOX.1.1.1.1 hzz) with
      ⟨z₁, z₂, hz₁, hz₂, heq, hzX, _⟩
    obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hz hz hz₁ hz₂).mp heq
    exact hzX

theorem hartogs_subset_relationRange_orderTypeGraph {A : Class} (hA : IsElement A) :
    hartogs A ⊆ relationRange (orderTypeGraph A) := by
  intro α hαH
  rcases (mem_hartogs_iff' A α).mp hαH with ⟨hαOrd, ⟨f, hf, hinj⟩⟩
  have hdom : relationDomain f = α := hf.domain_eq
  have hαIsOrd : IsOrdinal α := (mem_ordinals_iff' α).mp hαOrd
  let X := relationRange f
  have hXsubA : X ⊆ A := range_subset_of_embedsInto hf
  have hXelem : IsElement X := subset_of_element hA hXsubA
  have hXpow : X ∈ powerClass A := (mem_powerClass_iff' A X).mpr ⟨hXelem, hXsubA⟩
  have hWO : IsWellOrderingOn (inducedWellOrder f) X :=
    isWellOrderingOn_inducedWellOrder hαIsOrd hf hinj hdom
  have hRsub : inducedWellOrder f ⊆ cartesianProduct X X :=
    inducedWellOrder_subset_cartesianProduct_range f
  have hRsubAA : inducedWellOrder f ⊆ cartesianProduct A A := by
    intro p hp
    rcases (mem_cartesianProduct_iff' X X _).mp (hRsub p hp) with ⟨u, w, hu, hw, heq, huX, hwX⟩
    rw [heq]
    exact (mem_cartesianProduct_iff' A A _).mpr ⟨u, w, hu, hw, rfl, hXsubA u huX, hXsubA w hwX⟩
  have hRelem : IsElement (inducedWellOrder f) :=
    subset_of_element (isElement_cartesianProduct A A hA hA) hRsubAA
  have hRpow : inducedWellOrder f ∈ powerClass (cartesianProduct A A) :=
    (mem_powerClass_iff' (cartesianProduct A A) _).mpr ⟨hRelem, hRsubAA⟩
  have hRmem : inducedWellOrder f ∈ wellOrderRelsOnSubsets A :=
    (mem_wellOrderRelsOnSubsets_iff' A _).mpr ⟨hRpow, X, hXpow, hWO, hRsub⟩
  have hisoαX := orderIso_inducedWellOrder hαIsOrd hf hinj hdom
  have hisoXα := orderIso_inverse hisoαX
  rcases chosenOrderType_spec hRmem with ⟨X', hX'pow, hWO', ⟨g, hg⟩⟩
  have hXeq : X' = X := field_eq_of_wellOrderings hWO' hWO
  subst hXeq
  have hαeq : chosenOrderType A (inducedWellOrder f) hRmem = α :=
    representation_theorem_well_ordered_set_unique hXelem hWO
      (chosenOrderType A (inducedWellOrder f) hRmem) α
      (chosenOrderType_isOrdinal hRmem) hαIsOrd g (relationInverse f) hg hisoXα
  have hRel := hRelem
  have hαelem : IsElement α := hαIsOrd.1
  have hpair : orderedPair (inducedWellOrder f) α hRel hαelem ∈ orderTypeGraph A := by
    have hαchosen := chosenOrderType_isOrdinal hRmem
    have heqPair :
        orderedPair (inducedWellOrder f) α hRel hαelem =
          orderedPair (inducedWellOrder f) (chosenOrderType A (inducedWellOrder f) hRmem)
            hRel hαchosen.1 := by
      simp only [orderedPair, hαeq]
    have hmem := (mem_orderTypeGraph_iff' A _).mpr
      ⟨inducedWellOrder f, hRmem, hRel, hαchosen.1, rfl⟩
    exact heqPair ▸ hmem
  exact (mem_relationRange_iff' (orderTypeGraph A) α).mpr
    ⟨inducedWellOrder f, hRel, hαelem, hpair⟩

theorem isElement_hartogs {A : Class} (hA : IsElement A) : IsElement (hartogs A) := by
  have hdom := relationDomain_orderTypeGraph_eq hA
  have hran := replacement (isFunction_orderTypeGraph A)
    (hdom.symm ▸ isElement_wellOrderRelsOnSubsets hA)
  exact subset_of_element hran (hartogs_subset_relationRange_orderTypeGraph hA)

/-! ### Hartogs is an ordinal -/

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

theorem hartogs_isOrdinal {A : Class} (hA : IsElement A) : IsOrdinal (hartogs A) :=
  isOrdinal_of_transitive_members_ordinals (isElement_hartogs hA) (hartogs_isTransitive A)
    (hartogs_subset_ordinals A)

theorem hartogs_set {A : Class} (hA : IsElement A) :
    IsOrdinal (hartogs A) ∧ IsElement (hartogs A) :=
  ⟨hartogs_isOrdinal hA, isElement_hartogs hA⟩

end MkLib
