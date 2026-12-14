/-
  mklib:link node=wiki-nodes/set-theory/replacement-theorem.md
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.CartesianProduct
import MkLib.SetTheory.Definitions.Classes.PowerClass
import MkLib.SetTheory.Definitions.Functions.Function
import MkLib.SetTheory.Definitions.Functions.FunctionFrom
import MkLib.SetTheory.Definitions.Functions.FunctionValue
import MkLib.SetTheory.Definitions.Functions.Injective
import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Definitions.Relations.RelationDomain
import MkLib.SetTheory.Definitions.Relations.RelationFrom
import MkLib.SetTheory.Definitions.Relations.RelationRange
import MkLib.SetTheory.Definitions.Classes.UniversalClass
import MkLib.SetTheory.Axioms.Extensionality
import MkLib.SetTheory.Axioms.LimitationOfSize
import MkLib.SetTheory.Axioms.PowerSet
import MkLib.SetTheory.Axioms.SchemaOfClassComprehension
import MkLib.SetTheory.Theorems.OrderedPairCharacterization
import MkLib.SetTheory.Theorems.OrderedPairIsElement
import MkLib.SetTheory.Theorems.SubsetOfElement

namespace MkLib

/-- The value at a set of an injection between the universal class and `C` whose domain is the universal class. -/
noncomputable def embeddedAt (I C : Class) (hI : IsFunctionFrom I universeClass C)
    (v : Class) (hv : IsElement v) : Class :=
  functionValue I (isRelation I universeClass C hI.toRelationFrom) v hv hI.isFunction
    (hI.domain_eq.symm ▸ (mem_universeClass_iff_isElement v).mpr hv)

theorem mem_embeddedAt {I C v : Class} (hI : IsFunctionFrom I universeClass C) (hv : IsElement v) :
    ∃ hy : IsElement (embeddedAt I C hI v hv),
      orderedPair v (embeddedAt I C hI v hv) hv hy ∈ I := by
  unfold embeddedAt
  exact mem_functionValue_iff I (isRelation I universeClass C hI.toRelationFrom) v hv hI.isFunction
    (hI.domain_eq.symm ▸ (mem_universeClass_iff_isElement v).mpr hv)

theorem embeddedAt_mem_codomain {I C v : Class} (hI : IsFunctionFrom I universeClass C)
    (hv : IsElement v) : embeddedAt I C hI v hv ∈ C := by
  obtain ⟨hy, hmem⟩ := mem_embeddedAt hI hv
  rcases (mem_cartesianProduct_iff' universeClass C
      (orderedPair v (embeddedAt I C hI v hv) hv hy)).mp (hI.toRelationFrom hmem) with
    ⟨_, _, _, hy', heq, _, hyC⟩
  obtain ⟨_, rfl⟩ := (orderedPair_eq_iff hv hy _ hy').mp heq
  exact hyC

def replacementFibreFormula (F y : Class) (w : Fin 1 → Class) : Prop :=
  ∃ (hx : IsElement (w 0)) (hy : IsElement y), orderedPair (w 0) y hx hy ∈ F

theorem replacementFibreFormula_iff (F y x : Class) :
    replacementFibreFormula F y (Fin.cases x Fin.elim0) ↔
      ∃ (hx : IsElement x) (hy : IsElement y), orderedPair x y hx hy ∈ F := by
  simp [replacementFibreFormula, Fin.cases]

theorem subset_relationDomain_of_fibre {F y S : Class} (hf : IsFunction F)
    (hfib : ∀ x, x ∈ S ↔
      ∃ (hx : IsElement x) (hy : IsElement y), orderedPair x y hx hy ∈ F) :
    S ⊆ relationDomain F hf.1 := by
  intro x hxS
  obtain ⟨hx, hy, hxy⟩ := (hfib x).mp hxS
  exact (mem_relationDomain_iff' F hf.1 x).mpr ⟨y, hx, hy, hxy⟩

theorem exists_element_fibre {F I v : Class} (hf : IsFunction F)
    (hI : IsFunctionFrom I universeClass (relationRange F hf.1))
    (hdom : IsElement (relationDomain F hf.1)) (hv : IsElement v) :
    ∃ S, IsElement S ∧
      ∀ x, x ∈ S ↔
        ∃ (hx : IsElement x)
          (hy : IsElement (embeddedAt I (relationRange F hf.1) hI v hv)),
          orderedPair x (embeddedAt I (relationRange F hf.1) hI v hv) hx hy ∈ F := by
  let y := embeddedAt I (relationRange F hf.1) hI v hv
  obtain ⟨S, hS⟩ :=
    schemaOfClassComprehension (n := 0) (replacementFibreFormula F y) Fin.elim0
  have hfib :
      ∀ x, x ∈ S ↔
        ∃ (hx : IsElement x) (hy : IsElement y), orderedPair x y hx hy ∈ F := by
    intro x
    constructor
    · intro hxS
      have hform := (hS x).mp hxS
      rw [replacementFibreFormula_iff] at hform
      exact hform.1
    · intro hpair
      obtain ⟨hx, hy, hxy⟩ := hpair
      exact (hS x).mpr ⟨(replacementFibreFormula_iff F y x).mpr ⟨hx, hy, hxy⟩, hx⟩
  have hSub : S ⊆ relationDomain F hf.1 := subset_relationDomain_of_fibre hf hfib
  exact ⟨S, subset_of_element hdom hSub, hfib⟩

def replacementFibreGraphFormula (F I : Class) (hf : IsFunction F)
    (hI : IsFunctionFrom I universeClass (relationRange F hf.1))
    (v : Fin 1 → Class) : Prop :=
  ∃ v₀ S, ∃ (hv₀ : IsElement v₀) (hS : IsElement S),
    v 0 = orderedPair v₀ S hv₀ hS ∧
      ∀ x, x ∈ S ↔
        ∃ (hx : IsElement x)
          (hy : IsElement (embeddedAt I (relationRange F hf.1) hI v₀ hv₀)),
          orderedPair x (embeddedAt I (relationRange F hf.1) hI v₀ hv₀) hx hy ∈ F

theorem replacementFibreGraphFormula_iff (F I p : Class) (hf : IsFunction F)
    (hI : IsFunctionFrom I universeClass (relationRange F hf.1)) :
    replacementFibreGraphFormula F I hf hI (Fin.cases p Fin.elim0) ↔
      ∃ v₀ S, ∃ (hv₀ : IsElement v₀) (hS : IsElement S),
        p = orderedPair v₀ S hv₀ hS ∧
          ∀ x, x ∈ S ↔
            ∃ (hx : IsElement x)
              (hy : IsElement (embeddedAt I (relationRange F hf.1) hI v₀ hv₀)),
              orderedPair x (embeddedAt I (relationRange F hf.1) hI v₀ hv₀) hx hy ∈ F := by
  simp [replacementFibreGraphFormula, Fin.cases]

noncomputable def replacementFibreGraph (F I : Class) (hf : IsFunction F)
    (hI : IsFunctionFrom I universeClass (relationRange F hf.1)) : Class :=
  Classical.choose
    (schemaOfClassComprehension (n := 0) (replacementFibreGraphFormula F I hf hI) Fin.elim0)

theorem mem_replacementFibreGraph_iff (F I p : Class) (hf : IsFunction F)
    (hI : IsFunctionFrom I universeClass (relationRange F hf.1)) :
    p ∈ replacementFibreGraph F I hf hI ↔
      replacementFibreGraphFormula F I hf hI (Fin.cases p Fin.elim0) ∧ IsElement p :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0) (replacementFibreGraphFormula F I hf hI) Fin.elim0) p

theorem mem_replacementFibreGraph_iff' (F I p : Class) (hf : IsFunction F)
    (hI : IsFunctionFrom I universeClass (relationRange F hf.1)) :
    p ∈ replacementFibreGraph F I hf hI ↔
      ∃ v₀ S, ∃ (hv₀ : IsElement v₀) (hS : IsElement S),
        p = orderedPair v₀ S hv₀ hS ∧
          ∀ x, x ∈ S ↔
            ∃ (hx : IsElement x)
              (hy : IsElement (embeddedAt I (relationRange F hf.1) hI v₀ hv₀)),
              orderedPair x (embeddedAt I (relationRange F hf.1) hI v₀ hv₀) hx hy ∈ F := by
  rw [mem_replacementFibreGraph_iff, replacementFibreGraphFormula_iff]
  refine Iff.intro (fun h => h.1) (fun h => ⟨h, ?_⟩)
  obtain ⟨_, _, hv₀, hS, rfl, _⟩ := h
  exact isElement_orderedPair _ _ hv₀ hS

theorem isRelationFrom_replacementFibreGraph {F I : Class} (hf : IsFunction F)
    (hI : IsFunctionFrom I universeClass (relationRange F hf.1)) :
    IsRelationFrom (replacementFibreGraph F I hf hI) universeClass
      (powerClass (relationDomain F hf.1)) := by
  intro p hp
  obtain ⟨v, S, hv, hS, rfl, hfib⟩ := (mem_replacementFibreGraph_iff' F I p hf hI).mp hp
  have hPow : S ∈ powerClass (relationDomain F hf.1) := by
    rw [mem_powerClass_iff']
    exact ⟨hS, subset_relationDomain_of_fibre hf hfib⟩
  exact (mem_cartesianProduct_iff' universeClass (powerClass (relationDomain F hf.1)) _).mpr
    ⟨v, S, hv, hS, rfl, (mem_universeClass_iff_isElement v).mpr hv, hPow⟩

theorem isFunction_replacementFibreGraph {F I : Class} (hf : IsFunction F)
    (hI : IsFunctionFrom I universeClass (relationRange F hf.1)) :
    IsFunction (replacementFibreGraph F I hf hI) := by
  refine ⟨⟨universeClass, powerClass (relationDomain F hf.1),
      isRelationFrom_replacementFibreGraph hf hI⟩, ?_⟩
  intro v S S' hv hS hS' hmem hmem'
  obtain ⟨v₁, S₁, hv₁, hS₁, heq₁, hfib₁⟩ :=
    (mem_replacementFibreGraph_iff' F I (orderedPair v S hv hS) hf hI).mp hmem
  obtain ⟨v₂, S₂, hv₂, hS₂, heq₂, hfib₂⟩ :=
    (mem_replacementFibreGraph_iff' F I (orderedPair v S' hv hS') hf hI).mp hmem'
  obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hv hS hv₁ hS₁).mp heq₁
  obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hv hS' hv₂ hS₂).mp heq₂
  apply extensionality
  intro x
  exact (hfib₁ x).trans (hfib₂ x).symm

theorem relationDomain_replacementFibreGraph_eq {F I : Class} (hf : IsFunction F)
    (hI : IsFunctionFrom I universeClass (relationRange F hf.1))
    (hdom : IsElement (relationDomain F hf.1)) :
    relationDomain (replacementFibreGraph F I hf hI)
        (isFunction_replacementFibreGraph (F := F) (I := I) hf hI).1 =
      universeClass := by
  apply extensionality
  intro v
  rw [mem_relationDomain_iff' (replacementFibreGraph F I hf hI)
      (isFunction_replacementFibreGraph (F := F) (I := I) hf hI).1,
    mem_universeClass_iff_isElement]
  constructor
  · rintro ⟨_, hv, _, _⟩
    exact hv
  · intro hv
    obtain ⟨S, hS, hfib⟩ := exists_element_fibre hf hI hdom hv
    refine ⟨S, hv, hS, ?_⟩
    rw [mem_replacementFibreGraph_iff']
    exact ⟨v, S, hv, hS, rfl, hfib⟩

theorem isFunctionFrom_replacementFibreGraph {F I : Class} (hf : IsFunction F)
    (hI : IsFunctionFrom I universeClass (relationRange F hf.1))
    (hdom : IsElement (relationDomain F hf.1)) :
    IsFunctionFrom (replacementFibreGraph F I hf hI) universeClass
      (powerClass (relationDomain F hf.1)) :=
  ⟨isRelationFrom_replacementFibreGraph hf hI,
    isFunction_replacementFibreGraph hf hI,
    relationDomain_replacementFibreGraph_eq hf hI hdom⟩

theorem isInjective_replacementFibreGraph {F I : Class} (hf : IsFunction F)
    (hI : IsFunctionFrom I universeClass (relationRange F hf.1)) (hIinj : IsInjective I) :
    IsInjective (replacementFibreGraph F I hf hI) := by
  have hG : IsFunction (replacementFibreGraph F I hf hI) :=
    isFunction_replacementFibreGraph hf hI
  refine ⟨hG, ?_⟩
  intro _ v v' hv hv' hvdom hv'dom hval
  obtain ⟨hS, hmem⟩ :=
    mem_functionValue_iff (replacementFibreGraph F I hf hI) hG.1 v hv hG hvdom
  obtain ⟨hS', hmem'⟩ :=
    mem_functionValue_iff (replacementFibreGraph F I hf hI) hG.1 v' hv' hG hv'dom
  have hmemSame : orderedPair v'
      (functionValue (replacementFibreGraph F I hf hI) hG.1 v hv hG hvdom) hv' hS ∈
        replacementFibreGraph F I hf hI :=
    orderedPair_mem_right hv' hS' hS hval.symm hmem'
  let S := functionValue (replacementFibreGraph F I hf hI) hG.1 v hv hG hvdom
  obtain ⟨_, _, _, _, heq, hfib⟩ :=
    (mem_replacementFibreGraph_iff' F I (orderedPair v S hv hS) hf hI).mp hmem
  obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hv hS _ _).mp heq
  obtain ⟨_, _, _, _, heq', hfib'⟩ :=
    (mem_replacementFibreGraph_iff' F I (orderedPair v' S hv' hS) hf hI).mp hmemSame
  obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hv' hS _ _).mp heq'
  have hyRan : embeddedAt I (relationRange F hf.1) hI v hv ∈ relationRange F hf.1 :=
    embeddedAt_mem_codomain hI hv
  obtain ⟨x, hx, hy, hxy⟩ :=
    (mem_relationRange_iff' F hf.1 (embeddedAt I (relationRange F hf.1) hI v hv)).mp hyRan
  have hxS : x ∈ S := (hfib x).mpr ⟨hx, hy, hxy⟩
  obtain ⟨hx', hy', hxy'⟩ := (hfib' x).mp hxS
  have hyeq :
      embeddedAt I (relationRange F hf.1) hI v hv =
        embeddedAt I (relationRange F hf.1) hI v' hv' :=
    hf.2 hx hy hy' hxy hxy'
  obtain ⟨hyI, hIv⟩ := mem_embeddedAt hI hv
  obtain ⟨hyI', hIv'⟩ := mem_embeddedAt hI hv'
  have hIvSame : orderedPair v' (embeddedAt I (relationRange F hf.1) hI v hv) hv' hyI ∈ I :=
    orderedPair_mem_right hv' hyI' hyI hyeq.symm hIv'
  exact IsInjective.eq_of_mem hIinj hv hv' hyI hIv hIvSame

/--
  Replacement: the range of a function with set domain is a set.
-/
theorem replacement {F : Class} (hf : IsFunction F) (hdom : IsElement (relationDomain F hf.1)) :
    IsElement (relationRange F hf.1) := by
  apply Classical.byContradiction
  intro hran
  obtain ⟨I, hI, hIinj⟩ := injection_from_universe_of_not_isElement hran
  exact not_isElement_of_injection_from_universe
      ⟨replacementFibreGraph F I hf hI,
        isFunctionFrom_replacementFibreGraph hf hI hdom,
        isInjective_replacementFibreGraph hf hI hIinj⟩
      (isElement_powerClass (relationDomain F hf.1) hdom)

end MkLib
