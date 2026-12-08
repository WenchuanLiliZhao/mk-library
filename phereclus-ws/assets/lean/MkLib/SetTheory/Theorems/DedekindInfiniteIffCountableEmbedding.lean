/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/J2qyrm4ur4_19mgj8bb4t

  Coverage failed. The theorem assumes A is an element. The node states the equivalence for
  every class. The coverage review is stale: the statement, the linked module changed since the
  review.
-/

import MkLib.SetTheory.Axioms.Extensionality
import MkLib.SetTheory.Axioms.Foundation
import MkLib.SetTheory.Axioms.Pairing
import MkLib.SetTheory.Axioms.SchemaOfClassComprehension
import MkLib.SetTheory.Axioms.Union
import MkLib.SetTheory.Definitions.PairsAndProducts.CartesianProduct
import MkLib.SetTheory.Definitions.Classes.ClassUnion
import MkLib.SetTheory.Definitions.Classes.Complement
import MkLib.SetTheory.Definitions.Functions.EmbedsInto
import MkLib.SetTheory.Definitions.Classes.EmptyClass
import MkLib.SetTheory.Definitions.Functions.FunctionFrom
import MkLib.SetTheory.Definitions.Functions.FunctionFromInto
import MkLib.SetTheory.Definitions.Classes.ArbitraryIntersection
import MkLib.SetTheory.Definitions.Functions.Injective
import MkLib.SetTheory.Definitions.Relations.RelationCompose
import MkLib.SetTheory.Definitions.Relations.RelationDomain
import MkLib.SetTheory.Definitions.Relations.RelationImage
import MkLib.SetTheory.Definitions.Relations.RelationInverse
import MkLib.SetTheory.Definitions.Relations.RelationRange
import MkLib.SetTheory.Definitions.Functions.Surjective
import MkLib.SetTheory.Definitions.Classes.UniversalClass
import MkLib.SetTheory.Definitions.Numbers.DedekindInfinite
import MkLib.SetTheory.Definitions.Numbers.NaturalNumber
import MkLib.SetTheory.Definitions.Recursion.SuccessorFunction
import MkLib.SetTheory.Theorems.CartesianProductIsElement
import MkLib.SetTheory.Theorems.FunctionOnSetIsElement
import MkLib.SetTheory.Theorems.CorollaryProperRestrictionOrderIsomorphism
import MkLib.SetTheory.Theorems.OrderedPairCharacterization
import MkLib.SetTheory.Theorems.OrderedPairIsElement
import MkLib.SetTheory.Theorems.RelationComposeInjective
import MkLib.SetTheory.Theorems.RecursiveFunctionFromInjectionIsInjective
import MkLib.SetTheory.Theorems.SubsetOfElement
import MkLib.SetTheory.Theorems.SuccessorInjectiveOnNaturalNumbers
import MkLib.SetTheory.Theorems.ZeroIsNotASuccessor

namespace MkLib

abbrev IsInjectionFromInto (f X Y : Class) : Prop :=
  IsFunctionFromInto f X Y ∧ IsInjective f

/-! ### Bridges -/

theorem isInjectionFromInto_of_embedsInto {X Y : Class} (h : embedsInto X Y) :
    ∃ f, IsInjectionFromInto f X Y := by
  obtain ⟨f, hff, hinj⟩ := h
  exact ⟨f, ⟨isFunctionFromInto_of_isFunctionFrom hff, hinj⟩⟩

theorem embedsInto_of_isInjectionFromInto {f X Y : Class} (hf : IsInjectionFromInto f X Y) :
    embedsInto X Y :=
  ⟨f, isFunctionFrom_of_isFunctionFromInto hf.1, hf.2⟩

/-! ### Hilbert-hotel helpers -/

def diagonalOnFormula (S : Class) (v : Fin 1 → Class) : Prop :=
  ∃ x, ∃ (hx : IsElement x), x ∈ S ∧ v 0 = orderedPair x x hx hx

theorem diagonalOnFormula_iff (S p : Class) :
    diagonalOnFormula S (Fin.cases p Fin.elim0) ↔
      ∃ x, ∃ (hx : IsElement x), x ∈ S ∧ p = orderedPair x x hx hx := by
  simp [diagonalOnFormula]

noncomputable def diagonalOn (S : Class) : Class :=
  Classical.choose (schemaOfClassComprehension (n := 0) (diagonalOnFormula S) Fin.elim0)

theorem mem_diagonalOn_iff (S p : Class) :
    p ∈ diagonalOn S ↔ diagonalOnFormula S (Fin.cases p Fin.elim0) ∧ IsElement p :=
  Classical.choose_spec (schemaOfClassComprehension (n := 0) (diagonalOnFormula S) Fin.elim0) p

theorem mem_diagonalOn_iff' (S : Class) {x : Class} (hx : IsElement x) :
    orderedPair x x hx hx ∈ diagonalOn S ↔ x ∈ S := by
  rw [mem_diagonalOn_iff, diagonalOnFormula_iff]
  refine Iff.intro (fun h => ?_) (fun h => ?_)
  · obtain ⟨x', hx', hS', heq⟩ := h.1
    obtain ⟨rfl, _⟩ := (orderedPair_eq_iff hx hx hx' hx').mp heq
    exact hS'
  · exact ⟨⟨x, hx, h, rfl⟩, isElement_orderedPair x x hx hx⟩

theorem mem_diagonalOn_pair {S : Class} {x : Class} (hx : IsElement x) (hS : x ∈ S) :
    orderedPair x x hx hx ∈ diagonalOn S :=
  (mem_diagonalOn_iff' S hx).mpr hS

theorem diagonalOn_subset_cartesianProduct (S : Class) :
    diagonalOn S ⊆ cartesianProduct S S := by
  intro p hp
  rcases (mem_diagonalOn_iff S p).mp hp with ⟨hform, _⟩
  rcases hform with ⟨x, hx, hS, heq⟩
  have rfl_eq : p = orderedPair x x hx hx := by simpa [Fin.cases, diagonalOnFormula] using heq
  rw [rfl_eq]
  exact (mem_cartesianProduct_iff' S S _).mpr ⟨x, x, hx, hx, rfl, hS, hS⟩

theorem isElement_diagonalOn (S : Class) (hS : IsElement S) : IsElement (diagonalOn S) :=
  subset_of_element (isElement_cartesianProduct S S hS hS) (diagonalOn_subset_cartesianProduct S)

theorem isFunctionFromInto_diagonalOn {S A : Class} (_hA : IsElement A) (hSA : S ⊆ A) :
    IsFunctionFromInto (diagonalOn S) S A := by
  constructor
  · intro p hp
    rw [mem_diagonalOn_iff] at hp
    obtain ⟨⟨x, hx, hS, rfl⟩, _⟩ := hp
    exact ⟨x, x, hx, hx, rfl, hS, hSA x hS⟩
  · intro x hX
    let hxS := mem_implies_isElement x S hX
    have hxA : x ∈ A := hSA x hX
    refine ⟨x, hxA, mem_diagonalOn_pair hxS hX, ?_⟩
    intro y' hY' hmem'
    change orderedPair x y' (mem_implies_isElement x S hX) (mem_implies_isElement y' A hY') ∈ diagonalOn S at hmem'
    rw [mem_diagonalOn_iff] at hmem'
    obtain ⟨⟨x₂, hx₂, _, heq⟩, _⟩ := hmem'
    have ⟨ex, ey⟩ := orderedPair_eq_components hxS (mem_implies_isElement y' A hY') hx₂ hx₂ heq
    subst ex
    exact ey

theorem isInjectionFromInto_diagonalOn {S A : Class} (hA : IsElement A) (hSA : S ⊆ A) :
    IsInjectionFromInto (diagonalOn S) S A := by
  refine ⟨isFunctionFromInto_diagonalOn hA hSA, ?_⟩
  intro x x' y hx hx' hy hmem hmem'
  change orderedPair x y hx hy ∈ diagonalOn S at hmem
  change orderedPair x' y hx' hy ∈ diagonalOn S at hmem'
  rw [mem_diagonalOn_iff] at hmem hmem'
  obtain ⟨⟨x₁, hx₁, _, heq₁⟩, _⟩ := hmem
  obtain ⟨⟨x₂, hx₂, _, heq₂⟩, _⟩ := hmem'
  have ⟨ex₁, ey₁⟩ := orderedPair_eq_components hx hy hx₁ hx₁ heq₁
  have ⟨ex₂, ey₂⟩ := orderedPair_eq_components hx' hy hx₂ hx₂ heq₂
  have hx₁₂ : x₁ = x₂ := ey₁.symm.trans ey₂
  exact ex₁.trans (hx₁₂.trans ex₂.symm)

theorem relationImage_diagonalOn_eq {S A : Class} (_hA : IsElement A) (hSA : S ⊆ A) :
    relationImage (diagonalOn S) S = S := by
  apply extensionality
  intro z
  constructor
  · intro hz
    rw [mem_relationImage_iff'] at hz
    obtain ⟨x, hx, hz', hS, hmem⟩ := hz
    rw [mem_diagonalOn_iff] at hmem
    obtain ⟨⟨x', hx', hS', heq⟩, _⟩ := hmem
    have ⟨_, ez⟩ := orderedPair_eq_components hx hz' hx' hx' heq
    exact ez.symm ▸ hS'
  · intro hz
    have hzA : z ∈ A := hSA z hz
    rw [mem_relationImage_iff']
    refine ⟨z, mem_implies_isElement z S hz, mem_implies_isElement z A hzA, hz, ?_⟩
    exact mem_diagonalOn_pair (mem_implies_isElement z S hz) hz

theorem relationImage_subset_codomain {f X Y : Class} (hf : IsFunctionFromInto f X Y) :
    relationImage f X ⊆ Y := by
  intro y hy
  rw [mem_relationImage_iff'] at hy
  obtain ⟨x, hx, hy', hX, hxy⟩ := hy
  obtain ⟨x₁, y₁, hx₁, hy₁, heq, _, hY⟩ := hf.1 (orderedPair x y hx hy') hxy
  obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hx hy' hx₁ hy₁).mp heq
  exact hY

theorem mem_relationImage_of_memRel {f A x y : Class} (hX : x ∈ A) (hx : IsElement x) (hy : IsElement y)
    (h : memRelPair f x y hx hy) : y ∈ relationImage f A := by
  rw [mem_relationImage_iff']
  exact ⟨x, hx, hy, hX, h⟩

theorem dom_mem_of_memRelPair {f X Y : Class} (hf : IsFunctionFromInto f X Y)
    {x y : Class} (hx : IsElement x) (hy : IsElement y) (h : memRelPair f x y hx hy) : x ∈ X := by
  obtain ⟨x₁, y₁, hx₁, hy₁, heq, hX, _⟩ := hf.1 (orderedPair x y hx hy) h
  obtain ⟨rfl, _⟩ := orderedPair_eq_components hx hy hx₁ hy₁ heq
  exact hX

theorem memRelPair_relationInverse_of_memRelPair {f x y : Class} (hx : IsElement x) (hy : IsElement y)
    (h : memRelPair f x y hx hy) : memRelPair (relationInverse f) y x hy hx :=
  (mem_relationInverse_iff'' f hy hx).mpr h

theorem memRelPair_of_memRelPair_relationInverse {f y x : Class} (hy : IsElement y) (hx : IsElement x)
    (h : memRelPair (relationInverse f) y x hy hx) : memRelPair f x y hx hy := by
  exact (mem_relationInverse_iff'' f hy hx).mp h

theorem memRelPair_of_mem_relRestrict {f S x y : Class} (hx : IsElement x) (hy : IsElement y)
    (h : memRelPair (relRestrict f S) x y hx hy) : memRelPair f x y hx hy := by
  rcases (mem_relRestrict_iff' f S hx hy).mp h with ⟨hxy, _⟩
  exact hxy

theorem relation_sub_cartesianProduct {f X Y : Class} (hf : IsFunctionFromInto f X Y) :
    f ⊆ cartesianProduct X Y := by
  intro p hp
  obtain ⟨x, y, hx, hy, heq, hX, hY⟩ := hf.1 p hp
  rw [heq]
  exact (mem_cartesianProduct_iff' X Y _).mpr ⟨x, y, hx, hy, rfl, hX, hY⟩

theorem relRestrict_subset_relation {f S : Class} :
    relRestrict f S ⊆ f := by
  intro p hp
  rcases (mem_relRestrict_iff f S p).mp hp with ⟨hform, _⟩
  rcases hform with ⟨x, y, hx, hy, rfl, hmem, _⟩
  exact hmem

theorem isElement_relRestrict {f X Y S : Class} (hf : IsFunctionFromInto f X Y)
    (hX : IsElement X) : IsElement (relRestrict f S) := by
  have hFrom : IsFunctionFrom (relRestrict f S) (relationDomain (relRestrict f S)) Y := by
    refine ⟨?_, ?_, rfl⟩
    · intro p hp
      rcases (mem_relRestrict_iff f S p).mp hp with ⟨hform, _⟩
      rcases hform with ⟨x, y, hx, hy, rfl, hxy, _⟩
      have hxD : x ∈ relationDomain (relRestrict f S) :=
        (mem_relationDomain_iff' _ x).mpr ⟨y, hx, hy, hp⟩
      obtain ⟨x₁, y₁, hx₁, hy₁, heq, _, hY⟩ := hf.1 (orderedPair x y hx hy) hxy
      obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hx hy hx₁ hy₁).mp heq
      exact (mem_cartesianProduct_iff' _ Y _).mpr ⟨x, y, hx, hy, rfl, hxD, hY⟩
    · intro x y y' hx hy hy' hmem hmem'
      rcases (mem_relRestrict_iff' f S hx hy).mp hmem with ⟨hxy, _⟩
      rcases (mem_relRestrict_iff' f S hx hy').mp hmem' with ⟨hxy', _⟩
      exact (isFunction_of_isFunctionFromInto hf) hx hy hy' hxy hxy'
  have hDsub : relationDomain (relRestrict f S) ⊆ X := by
    intro x hx
    rcases (mem_relationDomain_iff' _ x).mp hx with ⟨y, hx', hy, hxy⟩
    rcases (mem_relRestrict_iff' f S hx' hy).mp hxy with ⟨hxyf, _⟩
    exact dom_mem_of_memRelPair hf hx' hy hxyf
  exact isElement_of_isFunctionFrom hFrom (subset_of_element hX hDsub)

theorem relationInverse_subset_cartesianProduct {f X Y : Class} (hf : IsFunctionFromInto f X Y) :
    relationInverse f ⊆ cartesianProduct Y X := by
  intro p hp
  obtain ⟨x, y, hx, hy, heq, hxy⟩ := (mem_relationInverse_iff' f p).mp hp
  rw [heq]
  obtain ⟨x₁, y₁, hx₁, hy₁, heqf, hX, hY⟩ := hf.1 (orderedPair x y hx hy) hxy
  obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hx hy hx₁ hy₁).mp heqf
  exact (mem_cartesianProduct_iff' Y X _).mpr ⟨y, x, hy, hx, rfl, hY, hX⟩

theorem isElement_relationInverse {f X Y : Class} (hf : IsFunctionFromInto f X Y)
    (hX : IsElement X) (hY : IsElement Y) : IsElement (relationInverse f) :=
  subset_of_element (isElement_cartesianProduct Y X hY hX) (relationInverse_subset_cartesianProduct hf)

theorem isFunctionFromInto_relationCompose {f g X Y Z : Class}
    (hf : IsFunctionFromInto f X Y) (hg : IsFunctionFromInto g Y Z) :
    IsFunctionFromInto (relationCompose f g) X Z := by
  constructor
  · intro p hp
    rcases (mem_relationCompose_iff' f g p).mp hp with
      ⟨x, z, hx, hz, hp_eq, y, hy, hRf, hSg⟩
    rw [hp_eq]
    obtain ⟨x₁, y₁, hx₁, hy₁, hpeq, hXmem, _⟩ :=
      hf.1 (orderedPair x y hx hy) hRf
    obtain ⟨eqx, eqy⟩ := orderedPair_eq_components hx hy hx₁ hy₁ hpeq
    subst eqx eqy
    obtain ⟨y₂, z₂, hy₂, hz₂, hpeq', _, hZmem⟩ :=
      hg.1 (orderedPair y z hy hz) hSg
    obtain ⟨eqy', eqz⟩ := orderedPair_eq_components hy hz hy₂ hz₂ hpeq'
    subst eqy' eqz
    exact ⟨x, z, hx, hz, rfl, hXmem, hZmem⟩
  · intro x hX
    let hx := mem_implies_isElement x X hX
    obtain ⟨y, hY, hpairf, hfuniq⟩ := hf.2 x hX
    have hyR : memRelPair f x y hx (mem_implies_isElement y Y hY) := hpairf
    obtain ⟨z, hZ, hpairg, hguniq⟩ := hg.2 y hY
    have hzS : memRelPair g y z (mem_implies_isElement y Y hY) (mem_implies_isElement z Z hZ) := hpairg
    refine ⟨z, hZ, ?_, ?_⟩
    · exact (mem_relationCompose_iff'' f g hx (mem_implies_isElement z Z hZ)).mpr
        ⟨y, mem_implies_isElement y Y hY, hyR, hzS⟩
    · intro z' hZ' hmem'
      rcases (mem_relationCompose_iff'' f g hx (mem_implies_isElement z' Z hZ')).mp hmem' with
          ⟨y', hy', hRf', hSg'⟩
      have hY' : y' ∈ Y := by
        obtain ⟨x₁, y₁, hx₁, hy₁, heq₁, _, hY⟩ := hf.1 (orderedPair x y' hx hy') hRf'
        obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hx hy' hx₁ hy₁).mp heq₁
        exact hY
      have yy' := IsFunctionFromInto.unique_output hf hX hY hY' hyR hRf'
      subst yy'
      exact IsFunctionFromInto.unique_output hg hY hZ' hZ hSg' hzS

theorem isElement_relationCompose {f g X Y Z : Class}
    (hf : IsFunctionFromInto f X Y) (hg : IsFunctionFromInto g Y Z)
    (hX : IsElement X) : IsElement (relationCompose f g) :=
  isElement_of_isFunctionFrom
    (isFunctionFrom_of_isFunctionFromInto (isFunctionFromInto_relationCompose hf hg)) hX

theorem isInjectionFromInto_relationCompose {X Y Z f g : Class}
    (hf : IsInjectionFromInto f X Y) (hg : IsInjectionFromInto g Y Z) :
    IsInjectionFromInto (relationCompose f g) X Z := by
  refine ⟨isFunctionFromInto_relationCompose hf.1 hg.1, ?_⟩
  intro x x' z hx hx' hz hmem hmem'
  rcases (mem_relationCompose_iff'' f g hx hz).mp hmem with ⟨y, hy, hxy, hyz⟩
  rcases (mem_relationCompose_iff'' f g hx' hz).mp hmem' with ⟨y', hy', hxy', hyz'⟩
  have hy_eq : y = y' := hg.2 hy hy' hz hyz hyz'
  subst hy_eq
  exact hf.2 hx hx' hy hxy hxy'

theorem isFunctionFromInto_relRestrict_same_codomain {f X Y S : Class}
    (hf : IsFunctionFromInto f X Y) (hS : S ⊆ X) :
    IsFunctionFromInto (relRestrict f S) S Y := by
  constructor
  · intro p hp
    rcases (mem_relRestrict_iff f S p).mp hp with ⟨hform, _⟩
    rcases hform with ⟨x, y, hx, hy, rfl, hmem, hSx⟩
    obtain ⟨x₂, y₂, hx₂, hy₂, heq, _, hYmem⟩ := hf.1 (orderedPair x y hx hy) hmem
    obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hx hy hx₂ hy₂).mp heq
    exact ⟨x, y, hx, hy, rfl, hSx, hYmem⟩
  · intro x hX
    obtain ⟨y, hY, hmem, huniq⟩ := hf.2 x (hS x hX)
    refine ⟨y, hY, ?_, ?_⟩
    · exact (mem_relRestrict_iff' f S (mem_implies_isElement x S hX) (mem_implies_isElement y Y hY)).mpr
        ⟨hmem, hX⟩
    · intro y' hY' hmem'
      exact huniq y' hY' (memRelPair_of_mem_relRestrict _ _ hmem')

theorem isInjectionFromInto_relRestrict_same_codomain {f X Y S : Class}
    (hf : IsInjectionFromInto f X Y) (hS : S ⊆ X) :
    IsInjectionFromInto (relRestrict f S) S Y := by
  refine ⟨isFunctionFromInto_relRestrict_same_codomain hf.1 hS, ?_⟩
  intro x x' y hx hx' hy hmem hmem'
  exact hf.2 hx hx' hy (memRelPair_of_mem_relRestrict hx hy hmem) (memRelPair_of_mem_relRestrict hx' hy hmem')

theorem isFunctionFromInto_relRestrict_to_image {f X Y S : Class}
    (hf : IsFunctionFromInto f X Y) (hS : S ⊆ X) :
    IsFunctionFromInto (relRestrict f S) S (relationImage f S) := by
  constructor
  · intro p hp
    rcases (mem_relRestrict_iff f S p).mp hp with ⟨hform, _⟩
    rcases hform with ⟨x, y, hx, hy, rfl, hmem, hSx⟩
    have hyIm : y ∈ relationImage f S :=
      mem_relationImage_of_memRel hSx hx hy hmem
    obtain ⟨x₂, y₂, hx₂, hy₂, heq, _, _⟩ := hf.1 (orderedPair x y hx hy) hmem
    obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hx hy hx₂ hy₂).mp heq
    exact ⟨x, y, hx, hy, rfl, hSx, hyIm⟩
  · intro x hX
    let hx := mem_implies_isElement x S hX
    obtain ⟨y, hY, hmem, huniq⟩ := hf.2 x (hS x hX)
    have hmemR : memRelPair (relRestrict f S) x y hx (mem_implies_isElement y Y hY) :=
      (mem_relRestrict_iff' f S hx (mem_implies_isElement y Y hY)).mpr ⟨hmem, hX⟩
    have hyIm : y ∈ relationImage f S :=
      mem_relationImage_of_memRel hX hx (mem_implies_isElement y Y hY) hmem
    refine ⟨y, hyIm, hmemR, ?_⟩
    intro y' hY' hmem'
    let hy'elem := mem_implies_isElement y' (relationImage f S) hY'
    have hmemF := memRelPair_of_mem_relRestrict hx hy'elem hmem'
    obtain ⟨x₁, y₁, hx₁, hy₁, heq, hX₁, hy'Y⟩ := hf.1 (orderedPair x y' hx hy'elem) hmemF
    obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hx hy'elem hx₁ hy₁).mp heq
    exact huniq y' hy'Y (memRelPair_of_mem_relRestrict hx (mem_implies_isElement y' Y hy'Y) hmem')

theorem isInjectionFromInto_relRestrict_to_image {f X Y S : Class}
    (hf : IsInjectionFromInto f X Y) (hS : S ⊆ X) :
    IsInjectionFromInto (relRestrict f S) S (relationImage f S) := by
  refine ⟨isFunctionFromInto_relRestrict_to_image hf.1 hS, ?_⟩
  intro x x' y hx hx' hy hmem hmem'
  have hf1 := memRelPair_of_mem_relRestrict hx hy hmem
  have hf2 := memRelPair_of_mem_relRestrict hx' hy hmem'
  exact hf.2 hx hx' hy hf1 hf2

theorem isInjectionFromInto_relationInverse_of_injection {g B A : Class}
    (hg : IsInjectionFromInto g B A) :
    IsInjectionFromInto (relationInverse g) (relationImage g B) B := by
  obtain ⟨hfun, ginj⟩ := hg
  have hinv : IsFunctionFromInto (relationInverse g) (relationImage g B) B := by
    constructor
    · intro p hp
      obtain ⟨x, y, hx, hy, rfl, hxy⟩ := (mem_relationInverse_iff' g p).mp hp
      obtain ⟨x₂, y₂, hx₂, hy₂, heq, hB₂, _⟩ := hfun.1 (orderedPair x y hx hy) hxy
      obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hx hy hx₂ hy₂).mp heq
      refine ⟨y, x, hy, hx, rfl, ?_, hB₂⟩
      exact mem_relationImage_of_memRel hB₂ hx hy hxy
    · intro a haIm
      rw [mem_relationImage_iff'] at haIm
      obtain ⟨b, hb, ha, hB, hmem⟩ := haIm
      refine ⟨b, hB, memRelPair_relationInverse_of_memRelPair hb ha hmem, ?_⟩
      intro b' hB' hmem'
      have haA : a ∈ A := relationImage_subset_codomain hfun a haIm
      have hg₁ := memRelPair_of_memRelPair_relationInverse (mem_implies_isElement a (relationImage g B) haIm)
        (mem_implies_isElement b' B hB') hmem'
      exact ginj (mem_implies_isElement b' B hB') (mem_implies_isElement b B hB) (mem_implies_isElement a A haA) hg₁ hmem
  refine ⟨hinv, ?_⟩
  intro a a' b ha ha' hb hmem hmem'
  have haIm : a ∈ relationImage g B := dom_mem_of_memRelPair hinv ha hb hmem
  have haIm' : a' ∈ relationImage g B := dom_mem_of_memRelPair hinv ha' hb hmem'
  obtain ⟨a₁, b₁, ha₁, hb₁, heq, hIm₁, hbmem⟩ := hinv.1 (orderedPair a b ha hb) hmem
  obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff ha hb ha₁ hb₁).mp heq
  have hg₁ := memRelPair_of_memRelPair_relationInverse ha hb hmem
  have hg₂ := memRelPair_of_memRelPair_relationInverse ha' hb hmem'
  exact IsFunctionFromInto.unique_output hfun hbmem
    (relationImage_subset_codomain hfun a haIm)
    (relationImage_subset_codomain hfun a' haIm')
    hg₁ hg₂

theorem false_of_mem_binaryIntersection_empty {U V y : Class} (h : binaryIntersection U V = emptyClass)
    (hUe : IsElement U) (hVe : IsElement V) (hyU : y ∈ U) (hyV : y ∈ V) : False := by
  have hi : y ∈ binaryIntersection U V := (mem_binaryIntersection_iff U V y hUe hVe).mpr ⟨hyU, hyV⟩
  rw [h] at hi
  rcases (mem_emptyClass_iff y).1 hi with ⟨hne, _⟩
  exact hne rfl

theorem isInjectionFromInto_binaryUnion_disjoint {A B C f g : Class}
    (hdisj : binaryIntersection A B = emptyClass)
    (hf : IsInjectionFromInto f A C) (hg : IsInjectionFromInto g B C)
    (hIm : binaryIntersection (relationImage f A) (relationImage g B) = emptyClass)
    (hAe : IsElement A) (hBe : IsElement B) (hCe : IsElement C) (hfe : IsElement f) (hge : IsElement g) :
    IsInjectionFromInto (binaryUnion f g) (binaryUnion A B) C := by
  obtain ⟨hffun, hfInj⟩ := hf
  obtain ⟨hgfun, hgInj⟩ := hg
  have hABe : IsElement (binaryUnion A B) := by
    simpa [binaryUnion] using
      isElement_classUnion (pairClass A B) (isElement_pairClass A B hAe hBe)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro p hp
    rw [mem_binaryUnion_iff f g p hfe hge] at hp
    cases hp with
    | inl hpf =>
      obtain ⟨x, y, hx, hy, rfl, hXA, hYC⟩ := hffun.1 p hpf
      refine ⟨x, y, hx, hy, rfl, (mem_binaryUnion_iff A B x hAe hBe).mpr (Or.inl hXA), hYC⟩
    | inr hpg =>
      obtain ⟨x, y, hx, hy, rfl, hXB, hYC⟩ := hgfun.1 p hpg
      refine ⟨x, y, hx, hy, rfl, (mem_binaryUnion_iff A B x hAe hBe).mpr (Or.inr hXB), hYC⟩
  · intro z hz
    rw [mem_binaryUnion_iff A B z hAe hBe] at hz
    cases hz with
    | inl hzA =>
      obtain ⟨y, hYC, hmem, huniq⟩ := hffun.2 z hzA
      refine ⟨y, hYC, ?_, ?_⟩
      · exact (mem_binaryUnion_iff f g _ hfe hge).mpr (Or.inl hmem)
      · intro y' hYC' hmem'
        change orderedPair z y' (mem_implies_isElement z (binaryUnion A B) hz)
            (mem_implies_isElement y' C hYC') ∈ binaryUnion f g at hmem'
        rw [mem_binaryUnion_iff f g _ hfe hge] at hmem'
        cases hmem' with
        | inl hmf => exact huniq y' hYC' hmf
        | inr hmg =>
          have hzB : z ∈ B := dom_mem_of_memRelPair hgfun
            (mem_implies_isElement z (binaryUnion A B) hz)
            (mem_implies_isElement y' C hYC') hmg
          exact False.elim (false_of_mem_binaryIntersection_empty hdisj hAe hBe hzA hzB)
    | inr hzB =>
      obtain ⟨y, hYC, hmem, huniq⟩ := hgfun.2 z hzB
      refine ⟨y, hYC, ?_, ?_⟩
      · exact (mem_binaryUnion_iff f g _ hfe hge).mpr (Or.inr hmem)
      · intro y' hYC' hmem'
        change orderedPair z y' (mem_implies_isElement z (binaryUnion A B) hz)
            (mem_implies_isElement y' C hYC') ∈ binaryUnion f g at hmem'
        rw [mem_binaryUnion_iff f g _ hfe hge] at hmem'
        cases hmem' with
        | inl hmf =>
          have hzA : z ∈ A := dom_mem_of_memRelPair hffun
            (mem_implies_isElement z (binaryUnion A B) hz)
            (mem_implies_isElement y' C hYC') hmf
          exact False.elim (false_of_mem_binaryIntersection_empty hdisj hAe hBe hzA hzB)
        | inr hmg => exact huniq y' hYC' hmg
  · intro x x' y hx hx' hy hmem hmem'
    rw [mem_binaryUnion_iff f g _ hfe hge] at hmem hmem'
    cases hmem with
    | inl hmxf =>
      cases hmem' with
      | inl hmx'f =>
        exact hfInj hx hx' hy hmxf hmx'f
      | inr hmx'g =>
        have hxx' : x ∈ A := dom_mem_of_memRelPair hffun hx hy hmxf
        have hxx'' : x' ∈ B := dom_mem_of_memRelPair hgfun hx' hy hmx'g
        have hIfe : IsElement (relationImage f A) := subset_of_element hCe (relationImage_subset_codomain hffun)
        have hIge : IsElement (relationImage g B) := subset_of_element hCe (relationImage_subset_codomain hgfun)
        have hyf := mem_relationImage_of_memRel hxx' hx hy hmxf
        have hyg := mem_relationImage_of_memRel hxx'' hx' hy hmx'g
        exact False.elim (false_of_mem_binaryIntersection_empty hIm hIfe hIge hyf hyg)
    | inr hmxg =>
      cases hmem' with
      | inl hmx'f =>
        have hxx' : x ∈ B := dom_mem_of_memRelPair hgfun hx hy hmxg
        have hxx'' : x' ∈ A := dom_mem_of_memRelPair hffun hx' hy hmx'f
        have hIfe : IsElement (relationImage f A) := subset_of_element hCe (relationImage_subset_codomain hffun)
        have hIge : IsElement (relationImage g B) := subset_of_element hCe (relationImage_subset_codomain hgfun)
        have hyf := mem_relationImage_of_memRel hxx'' hx' hy hmx'f
        have hyg := mem_relationImage_of_memRel hxx' hx hy hmxg
        exact False.elim (false_of_mem_binaryIntersection_empty hIm hIfe hIge hyf hyg)
      | inr hmx'g =>
        exact hgInj hx hx' hy hmxg hmx'g

theorem isInjectionFromInto_of_eq_dom {f X X' Y : Class} (hXX : X = X')
    (hf : IsInjectionFromInto f X Y) : IsInjectionFromInto f X' Y := by
  cases hXX
  exact hf

theorem binaryIntersection_eq_empty_of_image_subsets {C₁ C₂ I₁ I₂ : Class}
    (h₁ : I₁ ⊆ C₁) (h₂ : I₂ ⊆ C₂) (hempty : binaryIntersection C₁ C₂ = emptyClass)
    (hC₁e : IsElement C₁) (hC₂e : IsElement C₂) :
    binaryIntersection I₁ I₂ = emptyClass := by
  apply extensionality
  intro z
  constructor
  · intro hz
    have hI₁e : IsElement I₁ := subset_of_element hC₁e h₁
    have hI₂e : IsElement I₂ := subset_of_element hC₂e h₂
    rcases (mem_binaryIntersection_iff I₁ I₂ z hI₁e hI₂e).mp hz with ⟨hzI₁, hzI₂⟩
    exact False.elim (false_of_mem_binaryIntersection_empty hempty hC₁e hC₂e (h₁ z hzI₁) (h₂ z hzI₂))
  · intro hz
    exfalso
    rcases (mem_emptyClass_iff z).1 hz with ⟨hne, _⟩
    exact hne rfl

theorem not_mem_self_of_isElement {x : Class} (hx : IsElement x) : x ∉ x := by
  intro hxx
  let px := pairClass x x
  have hpx : IsElement px := isElement_pairClass x x hx hx
  have x_mem_px : x ∈ px := mem_pairClass_left x x hx
  have px_ne : px ≠ emptyClass := by
    intro he
    rw [he] at x_mem_px
    exact not_mem_emptyClass x x_mem_px
  obtain ⟨y, hy_in_px, hy_min⟩ := foundation px px_ne
  have hy_eq : y = x := by
    rw [mem_pairClass_iff'] at hy_in_px
    rcases hy_in_px.1 with h | h <;> exact h
  have hx_not_px : x ∉ px := by
    rw [hy_eq] at hy_min
    exact hy_min x hxx
  exact absurd x_mem_px hx_not_px

theorem not_mem_mutual_of_isElement {x y : Class} (hx : IsElement x) (hy : IsElement y) :
    ¬(x ∈ y ∧ y ∈ x) := by
  rintro ⟨hxy, hyx⟩
  by_cases he : x = y
  · subst he
    exact not_mem_self_of_isElement hx hxy
  · let px := pairClass x y
    have hpx : IsElement px := isElement_pairClass x y hx hy
    have y_mem_px : y ∈ px := mem_pairClass_right x y hy
    have x_mem_px : x ∈ px := mem_pairClass_left x y hx
    have px_ne : px ≠ emptyClass := by
      intro hp0
      rw [hp0] at x_mem_px
      exact not_mem_emptyClass _ x_mem_px
    obtain ⟨z, hz_in_px, hz_min⟩ := foundation px px_ne
    rw [mem_pairClass_iff'] at hz_in_px
    rcases hz_in_px.1 with hz_eq_x | hz_eq_y
    · rw [hz_eq_x] at hz_min
      exact absurd y_mem_px (hz_min y hyx)
    · rw [hz_eq_y] at hz_min
      exact absurd x_mem_px (hz_min x hxy)

theorem succMk_injective {x y : Class} (hx : IsElement x) (hy : IsElement y)
    (h : succMk x hx = succMk y hy) : x = y := by
  refine Classical.byContradiction fun hne => ?_
  have hx' : x ∈ succMk y hy := by
    rw [← h]
    exact x_mem_succMk x hx
  rw [mem_succMk_iff y x hy] at hx'
  cases hx' with
  | inl hxy =>
    have hy' : y ∈ succMk x hx := by
      rw [h]
      exact x_mem_succMk y hy
    rw [mem_succMk_iff x y hx] at hy'
    cases hy' with
    | inl hyx => exact absurd ⟨hxy, hyx⟩ (not_mem_mutual_of_isElement hx hy)
    | inr hyx' => exact hne hyx'.symm
  | inr hxy' => exact hne hxy'

theorem binaryIntersection_sdiff_self_empty (Y F : Class) (hY : IsElement Y) (hF : IsElement F) :
    binaryIntersection F (Y \ F) = emptyClass := by
  have hYF : IsElement (Y \ F) := subset_of_element hY (fun z hz => (mem_sdiff_iff' Y F z).mp hz |>.1)
  apply extensionality
  intro z
  constructor
  · intro hz
    rcases (mem_binaryIntersection_iff F (Y \ F) z hF hYF).mp hz with ⟨hzF, hz_sdiff⟩
    rcases (mem_sdiff_iff' Y F z).mp hz_sdiff with ⟨_, hzn⟩
    exact False.elim (hzn hzF)
  · intro hz
    exfalso
    rcases (mem_emptyClass_iff z).1 hz with ⟨hne, _⟩
    exact hne rfl

theorem binaryIntersection_comm (X Y : Class) (hX : IsElement X) (hY : IsElement Y) :
    binaryIntersection X Y = binaryIntersection Y X := by
  apply extensionality
  intro z
  rw [mem_binaryIntersection_iff X Y z hX hY, mem_binaryIntersection_iff Y X z hY hX]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

theorem mem_binaryUnion_of_mem_sdiff_or {a A F : Class} (_hF : F ⊆ A) (ha : a ∈ A)
    (hAf : IsElement A) (hFf : IsElement F) : a ∈ binaryUnion (A \ F) F := by
  have hCf : IsElement (A \ F) := subset_of_element hAf (fun z hz => (mem_sdiff_iff' A F z).mp hz |>.1)
  by_cases haf : a ∈ F
  · exact (mem_binaryUnion_iff (A \ F) F a hCf hFf).mpr (Or.inr haf)
  · exact (mem_binaryUnion_iff (A \ F) F a hCf hFf).mpr (Or.inl ((mem_sdiff_iff' A F a).mpr ⟨ha, haf⟩))

theorem binaryUnion_sdiff_self_eq_of_subset {A F : Class} (hF : F ⊆ A)
    (hAf : IsElement A) (hFf : IsElement F) : binaryUnion (A \ F) F = A := by
  have hCf : IsElement (A \ F) := subset_of_element hAf (fun z hz => (mem_sdiff_iff' A F z).mp hz |>.1)
  apply extensionality
  intro z
  constructor
  · intro hz
    rw [mem_binaryUnion_iff (A \ F) F z hCf hFf] at hz
    cases hz with
    | inl hzC => exact (mem_sdiff_iff' A F z).mp hzC |>.1
    | inr hzF => exact hF z hzF
  · intro hzA
    exact mem_binaryUnion_of_mem_sdiff_or hF hzA hAf hFf

theorem naturalNumbers_subset_universeClass : naturalNumbers ⊆ universeClass := by
  intro n hn
  exact (mem_universeClass_iff_isElement n).2 (isElement_of_mem_naturalNumbers hn)

theorem relationDomain_successorFunction : relationDomain successorFunction = universeClass :=
  isFunctionFrom_successorFunction.domain_eq

theorem isFunctionFromInto_successorFunction :
    IsFunctionFromInto successorFunction universeClass universeClass :=
  isFunctionFromInto_of_isFunctionFrom isFunctionFrom_successorFunction

theorem isInjectionFromInto_successorFunction :
    IsInjectionFromInto successorFunction universeClass universeClass := by
  refine ⟨isFunctionFromInto_successorFunction, ?_⟩
  intro x x' y hx hx' hy hmem hmem'
  let hX := (mem_universeClass_iff_isElement x).2 hx
  let hX' := (mem_universeClass_iff_isElement x').2 hx'
  let hY := (mem_universeClass_iff_isElement y).2 hy
  rcases (mem_successorFunction_iff (orderedPair x y hx hy)).mp hmem with ⟨hformy, _⟩
  rcases (mem_successorFunction_iff (orderedPair x' y hx' hy)).mp hmem' with ⟨hformy', _⟩
  rcases successorFunctionFormula_iff _ |>.mp hformy with ⟨x₁, hx₁, hs₁, heqy⟩
  rcases successorFunctionFormula_iff _ |>.mp hformy' with ⟨x₂, hx₂, hs₂, heqy'⟩
  have ⟨ex₁, ey₁⟩ := orderedPair_eq_components hx hy hx₁ hs₁ heqy
  have ⟨ex₂, ey₂⟩ := orderedPair_eq_components hx' hy hx₂ hs₂ heqy'
  have hsucc : succMk x₁ hx₁ = succMk x₂ hx₂ := ey₁.symm.trans ey₂
  have hx₁₂ := succMk_injective hx₁ hx₂ hsucc
  exact ex₁.trans (hx₁₂.trans ex₂.symm)

theorem emptyClass_not_mem_relationImage_successor_nat :
    emptyClass ∉ relationImage successorFunction naturalNumbers := by
  intro h
  rw [mem_relationImage_iff'] at h
  obtain ⟨k, hk, he, hn, hmem⟩ := h
  rcases (mem_successorFunction_iff (orderedPair k emptyClass hk he)).mp hmem with ⟨hform, _⟩
  rcases successorFunctionFormula_iff _ |>.mp hform with ⟨k₂, hk₂, hs₂, heq⟩
  have ⟨ek, ee⟩ := orderedPair_eq_components hk he hk₂ hs₂ heq
  subst ek
  exact emptyClass_ne_succMk k hk ee.symm

theorem relationImage_successorFunction_nat_subset_naturalNumbers :
    relationImage successorFunction naturalNumbers ⊆ naturalNumbers := by
  intro y hy
  rw [mem_relationImage_iff'] at hy
  obtain ⟨n, hn, hyelem, hnN, hmem⟩ := hy
  rcases (mem_successorFunction_iff (orderedPair n y hn hyelem)).mp hmem with ⟨hform, _⟩
  rcases successorFunctionFormula_iff _ |>.mp hform with ⟨n', hn', hs', heq⟩
  have ⟨ex, ey⟩ := orderedPair_eq_components hn hyelem hn' hs' heq
  subst ex ey
  exact succMk_mem_naturalNumbers hnN

theorem emb_nat_implies_dedekind_infinite {A : Class} (hA : IsElement A) (h : embedsInto naturalNumbers A) :
    IsDedekindInfinite A := by
  obtain ⟨g, hgFrom, hgInj⟩ := h
  let hg : IsInjectionFromInto g naturalNumbers A :=
    ⟨isFunctionFromInto_of_isFunctionFrom hgFrom, hgInj⟩
  let F := relationImage g naturalNumbers
  let C := A \ F
  have hFsub : F ⊆ A := relationImage_subset_codomain hg.1
  have hCsub : C ⊆ A := fun z hz => (mem_sdiff_iff' A F z).mp hz |>.1
  have hFe : IsElement F := subset_of_element hA hFsub
  have hCe : IsElement C := subset_of_element hA hCsub
  have hAe : IsElement A := hA
  have hCFe : binaryIntersection C F = emptyClass := by
    rw [binaryIntersection_comm C F hCe hFe]
    exact binaryIntersection_sdiff_self_empty A F hAe hFe
  have hdiag : IsInjectionFromInto (diagonalOn C) C A :=
    isInjectionFromInto_diagonalOn hA (fun z hz => (mem_sdiff_iff' A F z).mp hz |>.1)
  let succR := relRestrict successorFunction naturalNumbers
  let succNatImg := relationImage successorFunction naturalNumbers
  have hsuccR : IsInjectionFromInto succR naturalNumbers succNatImg :=
    isInjectionFromInto_relRestrict_to_image isInjectionFromInto_successorFunction
      naturalNumbers_subset_universeClass
  have hsuccimg_subset_nat : succNatImg ⊆ naturalNumbers :=
    relationImage_successorFunction_nat_subset_naturalNumbers
  have hg_inv : IsInjectionFromInto (relationInverse g) F naturalNumbers :=
    isInjectionFromInto_relationInverse_of_injection hg
  have hmid : IsInjectionFromInto (relationCompose (relationInverse g) succR) F succNatImg :=
    isInjectionFromInto_relationCompose hg_inv hsuccR
  have hgRes : IsInjectionFromInto (relRestrict g succNatImg) succNatImg A :=
    isInjectionFromInto_relRestrict_same_codomain hg hsuccimg_subset_nat
  let shift := relationCompose (relationCompose (relationInverse g) succR) (relRestrict g succNatImg)
  have hshift : IsInjectionFromInto shift F A :=
    isInjectionFromInto_relationCompose hmid hgRes
  have hImDiag : relationImage (diagonalOn C) C = C :=
    relationImage_diagonalOn_eq hA hCsub
  have hImDiag_sub_C : relationImage (diagonalOn C) C ⊆ C := by
    rw [hImDiag]
    intro z hz
    exact hz
  have hImShift_sub_F : relationImage shift F ⊆ F := by
    intro y hy
    rw [mem_relationImage_iff'] at hy
    obtain ⟨x, hx, hyelem, _hxF, hmem⟩ := hy
    rcases (mem_relationCompose_iff'' (relationCompose (relationInverse g) succR) (relRestrict g succNatImg)
        hx hyelem).mp hmem with ⟨w, hw, _hinner, hgResm⟩
    have hzNat : w ∈ naturalNumbers :=
      relationImage_successorFunction_nat_subset_naturalNumbers w
        (dom_mem_of_memRelPair hgRes.1 hw hyelem hgResm)
    have hgz : memRelPair g w y hw hyelem :=
      memRelPair_of_mem_relRestrict (mem_implies_isElement w succNatImg
        (dom_mem_of_memRelPair hgRes.1 hw hyelem hgResm)) hyelem hgResm
    rw [mem_relationImage_iff']
    refine ⟨w, hw, hyelem, hzNat, hgz⟩
  have hImDisj : binaryIntersection (relationImage (diagonalOn C) C) (relationImage shift F) = emptyClass :=
    binaryIntersection_eq_empty_of_image_subsets hImDiag_sub_C hImShift_sub_F hCFe hCe hFe
  have hdiagElem : IsElement (diagonalOn C) := isElement_diagonalOn C hCe
  have hshiftElem : IsElement shift :=
    isElement_relationCompose hmid.1 hgRes.1 hFe
  have hUnion_inj :
      IsInjectionFromInto (binaryUnion (diagonalOn C) shift) (binaryUnion C F) A :=
    isInjectionFromInto_binaryUnion_disjoint hCFe hdiag hshift hImDisj hCe hFe hAe hdiagElem hshiftElem
  have hdomEq : binaryUnion C F = A :=
    binaryUnion_sdiff_self_eq_of_subset hFsub hAe hFe
  have hΦ : IsInjectionFromInto (binaryUnion (diagonalOn C) shift) A A :=
    isInjectionFromInto_of_eq_dom hdomEq hUnion_inj
  obtain ⟨b, hbA, hbmem, _⟩ := hg.1.2 emptyClass emptyClass_mem_naturalNumbers
  have hbF : b ∈ F := by
    rw [mem_relationImage_iff']
    refine ⟨emptyClass, isElement_emptyClass, mem_implies_isElement b A hbA,
      emptyClass_mem_naturalNumbers, hbmem⟩
  have hbnotC : b ∉ C := fun hbC => (mem_sdiff_iff' A F b).mp hbC |>.2 hbF
  refine ⟨binaryUnion (diagonalOn C) shift, hΦ.1, hΦ.2, ?_⟩
  intro hsurj
  have hbRan : b ∈ relationRange (binaryUnion (diagonalOn C) shift) := hsurj.symm ▸ hbA
  rw [mem_relationRange_iff'] at hbRan
  obtain ⟨x, hx, hb, hxmem⟩ := hbRan
  have hxA : x ∈ A := dom_mem_of_memRelPair hΦ.1 hx hb hxmem
  rw [mem_binaryUnion_iff (diagonalOn C) shift _ hdiagElem hshiftElem] at hxmem
  cases hxmem with
  | inl hdiagmem =>
    rw [mem_diagonalOn_iff] at hdiagmem
    obtain ⟨⟨x₁, hx₁, hCx, heq⟩, _⟩ := hdiagmem
    have ⟨ex, eb⟩ := orderedPair_eq_components hx hb hx₁ hx₁ heq
    subst ex eb
    exact hbnotC hCx
  | inr hshiftmem =>
    rcases (mem_relationCompose_iff'' (relationCompose (relationInverse g) succR) (relRestrict g succNatImg)
        hx hb).mp hshiftmem with ⟨z, hz, _hinner, hgResm⟩
    have hzMem : z ∈ succNatImg := dom_mem_of_memRelPair hgRes.1 hz hb hgResm
    have hzNat : z ∈ naturalNumbers := relationImage_successorFunction_nat_subset_naturalNumbers z hzMem
    have hgz : memRelPair g z b hz (mem_implies_isElement b A hbA) :=
      memRelPair_of_mem_relRestrict (mem_implies_isElement z succNatImg hzMem) (mem_implies_isElement b A hbA) hgResm
    have h0b : memRelPair g emptyClass b isElement_emptyClass (mem_implies_isElement b A hbA) := hbmem
    have hz0 : z = emptyClass := hg.2 hz isElement_emptyClass hb hgz h0b
    rw [hz0] at hzMem
    exact emptyClass_not_mem_relationImage_successor_nat hzMem

/-! ### Non-surjectivity -/

theorem exists_forall_not_mem_of_not_surjectiveOnto {f X Y : Class} (hf : IsFunctionFromInto f X Y)
    (hns : ¬IsSurjectiveOnto f Y) :
    ∃ y, ∃ (hY : y ∈ Y),
      ∀ x (hX : x ∈ X),
        ¬orderedPair x y (mem_implies_isElement x X hX) (mem_implies_isElement y Y hY) ∈ f := by
  have hall :
      ∃ y, y ∈ Y ∧ y ∉ relationRange f := by
    refine Classical.byContradiction fun h => ?_
    have hforall : ∀ y, y ∈ Y → y ∈ relationRange f := by
      intro y hY
      refine Classical.byContradiction fun hnot => ?_
      exact h ⟨y, hY, hnot⟩
    apply hns
    unfold IsSurjectiveOnto
    apply extensionality
    intro z
    constructor
    · intro hzran
      rw [mem_relationRange_iff'] at hzran
      rcases hzran with ⟨x, hx, hz, hxy⟩
      obtain ⟨x₁, y₁, hx₁, hy₁, heq, _, hY⟩ := hf.1 (orderedPair x z hx hz) hxy
      have ⟨_, ez⟩ := orderedPair_eq_components hx hz hx₁ hy₁ heq
      exact ez ▸ hY
    · intro hzY
      exact hforall z hzY
  obtain ⟨y, hY, hnotRan⟩ := hall
  refine ⟨y, hY, ?_⟩
  intro x hX hmem
  apply hnotRan
  rw [mem_relationRange_iff']
  exact ⟨x, mem_implies_isElement x X hX, mem_implies_isElement y Y hY, hmem⟩

theorem dedekind_infinite_implies_emb_nat {A : Class} (hA : IsElement A) (h : IsDedekindInfinite A) :
    embedsInto naturalNumbers A := by
  obtain ⟨f, hfinto, hinj, hns⟩ := h
  obtain ⟨c, hc, hc_out⟩ := exists_forall_not_mem_of_not_surjectiveOnto hfinto hns
  exact embedsInto_nat_recIterNatEmbeddingGraph A c f hA hc hfinto hinj hc_out

theorem dedekind_infinite_iff_emb_nat (A : Class) (hA : IsElement A) :
    IsDedekindInfinite A ↔ embedsInto naturalNumbers A :=
  ⟨dedekind_infinite_implies_emb_nat hA, emb_nat_implies_dedekind_infinite hA⟩

end MkLib
