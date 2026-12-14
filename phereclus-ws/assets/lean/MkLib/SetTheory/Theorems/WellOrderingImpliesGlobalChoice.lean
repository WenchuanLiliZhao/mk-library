/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/RGFerzRrHLewaU6ZScWHA

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.CartesianProduct
import MkLib.SetTheory.Definitions.Functions.Function
import MkLib.SetTheory.Definitions.Functions.FunctionFrom
import MkLib.SetTheory.Definitions.Relations.RelationDomain
import MkLib.SetTheory.Definitions.Orderings.Minimum
import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Definitions.PairsAndProducts.PairClass
import MkLib.SetTheory.Definitions.Classes.UniversalClass
import MkLib.SetTheory.Definitions.Orderings.WellOrdering
import MkLib.MemImpliesIsElement
import MkLib.SetTheory.Axioms.Extensionality
import MkLib.SetTheory.Axioms.SchemaOfClassComprehension
import MkLib.SetTheory.Definitions.GlobalChoiceFunction
import MkLib.SetTheory.Definitions.Numbers.NaturalNumber
import MkLib.SetTheory.Theorems.EmptyClassExists
import MkLib.SetTheory.Theorems.OrderedPairCharacterization
import MkLib.SetTheory.Theorems.OrderedPairIsElement
import MkLib.SetTheory.Theorems.TotalOrderingMinimalsUnique

namespace MkLib

theorem nonempty_of_mem_globalChoiceDomain {x : Class} (hx : x ∈ globalChoiceDomain) :
    ∃ y, y ∈ x := by
  rcases Classical.em (ClassHasNoMembers x) with hempty | hne
  · have hxEmpty : x = emptyClass := (eq_emptyClass_iff_classHasNoMembers).mpr hempty
    have hxSing : emptyClass ∈ singletonEmptyClass :=
      (mem_pairClass_iff' emptyClass emptyClass emptyClass).mpr ⟨Or.inl rfl, isElement_emptyClass⟩
    exact absurd (hxEmpty ▸ hxSing) ((mem_globalChoiceDomain_iff x).mp hx).2
  · rcases Classical.not_forall.mp hne with ⟨y, hy⟩
    exact ⟨y, Classical.not_not.mp hy⟩

def globalChoiceGraphFormula (R : Class) (v : Fin 1 → Class) : Prop :=
  ∃ x y, ∃ (hxdom : x ∈ globalChoiceDomain) (hy : IsElement y),
    v 0 = orderedPair x y (isElement_of_mem_globalChoiceDomain hxdom) hy ∧
      y ∈ minimumClass R x

theorem globalChoiceGraphFormula_iff (R p : Class) :
    globalChoiceGraphFormula R (Fin.cases p Fin.elim0) ↔
      ∃ x y, ∃ (hxdom : x ∈ globalChoiceDomain) (hy : IsElement y),
        p = orderedPair x y (isElement_of_mem_globalChoiceDomain hxdom) hy ∧
          y ∈ minimumClass R x := by
  simp [globalChoiceGraphFormula]

noncomputable def globalChoiceGraph (R : Class) : Class :=
  Classical.choose
    (schemaOfClassComprehension (n := 0) (globalChoiceGraphFormula R) Fin.elim0)

theorem mem_globalChoiceGraph_iff (R p : Class) :
    p ∈ globalChoiceGraph R ↔
      globalChoiceGraphFormula R (Fin.cases p Fin.elim0) ∧ IsElement p :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0) (globalChoiceGraphFormula R) Fin.elim0) p

private theorem exists_minimum_mem {R x : Class} (hRU : IsWellOrderingOn R universeClass)
    (hxdom : x ∈ globalChoiceDomain) :
    ∃ y, y ∈ minimumClass R x := by
  rcases nonempty_of_mem_globalChoiceDomain hxdom with ⟨z, hz⟩
  rcases hRU.2.2 (fun w hw => (mem_universeClass_iff_isElement w).mpr (mem_implies_isElement w x hw))
    ⟨z, hz⟩ with ⟨m, hm, hmin⟩
  refine ⟨m, ?_⟩
  rw [mem_minimumClass_iff']
  refine ⟨hm, fun w hw hyw hxm hwmR => ?_⟩
  rcases hmin hw with hRmw | rfl
  · exact hRU.1.1.2 ((mem_universeClass_iff_isElement w).mpr (mem_implies_isElement w x hw))
      ((mem_universeClass_iff_isElement m).mpr (mem_implies_isElement m x hm)) hwmR hRmw
  · rfl

theorem isFunction_globalChoiceGraph {R : Class} (hRU : IsWellOrderingOn R universeClass) :
    IsFunction (globalChoiceGraph R) := by
  intro x y y' hx hy hy' hxy hxy'
  rcases (mem_globalChoiceGraph_iff R (orderedPair x y hx hy)).mp hxy with ⟨hform, _⟩
  rcases hform with ⟨x₁, y₁, hxdom, hy₁, heq, hyMin⟩
  obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hx hy
    (isElement_of_mem_globalChoiceDomain hxdom) hy₁).mp heq
  rcases (mem_globalChoiceGraph_iff R (orderedPair x y' hx hy')).mp hxy' with ⟨hform', _⟩
  rcases hform' with ⟨x₂, y₂, hxdom', hy₂, heq', hy'Min⟩
  obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hx hy'
    (isElement_of_mem_globalChoiceDomain hxdom') hy₂).mp heq'
  exact totalOrdering_minimum_unique
    (fun z hz => (mem_universeClass_iff_isElement z).mpr (mem_implies_isElement z x hz))
    (nonempty_of_mem_globalChoiceDomain hxdom) hRU.1 hyMin hy'Min

theorem isFunctionFrom_globalChoiceGraph {R : Class} (hRU : IsWellOrderingOn R universeClass) :
    IsFunctionFrom (globalChoiceGraph R) globalChoiceDomain universeClass := by
  refine ⟨fun p hp => ?_, isFunction_globalChoiceGraph hRU, ?_⟩
  · rcases (mem_globalChoiceGraph_iff R p).mp hp with ⟨hform, _⟩
    rcases hform with ⟨x, y, hxdom, hy, heq, hyMin⟩
    subst heq
    have hyX : y ∈ x := (mem_minimumClass_iff' R x y).mp hyMin |>.left
    exact (mem_cartesianProduct_iff' globalChoiceDomain universeClass _).mpr
      ⟨x, y, isElement_of_mem_globalChoiceDomain hxdom, hy, rfl, hxdom,
        (mem_universeClass_iff_isElement y).mpr (mem_implies_isElement y x hyX)⟩
  · apply extensionality
    intro x
    constructor
    · intro hx
      rcases (mem_relationDomain_iff' (globalChoiceGraph R) x).mp hx with ⟨y, hxE, hy, hxy⟩
      rcases (mem_globalChoiceGraph_iff R (orderedPair x y hxE hy)).mp hxy with ⟨hform, _⟩
      rcases hform with ⟨x₁, y₁, hxdom, hy₁, heq, _⟩
      obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hxE hy
        (isElement_of_mem_globalChoiceDomain hxdom) hy₁).mp heq
      exact hxdom
    · intro hxdom
      rcases exists_minimum_mem hRU hxdom with ⟨y, hyMin⟩
      have hy : IsElement y :=
        mem_implies_isElement y x ((mem_minimumClass_iff' R x y).mp hyMin).left
      have hpair :
          orderedPair x y (isElement_of_mem_globalChoiceDomain hxdom) hy ∈ globalChoiceGraph R := by
        rw [mem_globalChoiceGraph_iff, globalChoiceGraphFormula_iff]
        exact ⟨⟨x, y, hxdom, hy, rfl, hyMin⟩, isElement_orderedPair _ _ _ _⟩
      rw [mem_relationDomain_iff']
      exact ⟨y, isElement_of_mem_globalChoiceDomain hxdom, hy, hpair⟩

theorem mem_globalChoiceGraph_of_mem_minimum {R x y : Class} (hxdom : x ∈ globalChoiceDomain)
    (hy : IsElement y) (hymin : y ∈ minimumClass R x) :
    orderedPair x y (isElement_of_mem_globalChoiceDomain hxdom) hy ∈ globalChoiceGraph R := by
  rw [mem_globalChoiceGraph_iff, globalChoiceGraphFormula_iff]
  exact ⟨⟨x, y, hxdom, hy, rfl, hymin⟩, isElement_orderedPair _ _ _ _⟩

theorem well_ordering_implies_global_choice
    (h : ∀ (Y : Class), ∃ R, IsWellOrderingOn R Y) :
    ∃ ε, IsGlobalChoiceFunction ε := by
  rcases h universeClass with ⟨R, hRU⟩
  refine ⟨globalChoiceGraph R, isFunctionFrom_globalChoiceGraph hRU, ?_⟩
  intro x hxdom
  rcases exists_minimum_mem hRU hxdom with ⟨y, hyMin⟩
  have hy : IsElement y := mem_implies_isElement y x ((mem_minimumClass_iff' R x y).mp hyMin).left
  refine ⟨y, hy, mem_globalChoiceGraph_of_mem_minimum hxdom hy hyMin,
    (mem_minimumClass_iff' R x y).mp hyMin |>.left⟩

end MkLib
