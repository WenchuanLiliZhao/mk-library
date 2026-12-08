/-
  mklib:link node=wiki-nodes/set-theory/subset-of-a-set.md
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.CartesianProduct
import MkLib.SetTheory.Definitions.Classes.EmptyClass
import MkLib.SetTheory.Definitions.Functions.Function
import MkLib.SetTheory.Definitions.Functions.FunctionFrom
import MkLib.SetTheory.Definitions.Functions.FunctionValue
import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Definitions.Relations.RelationDomain
import MkLib.SetTheory.Definitions.Relations.RelationRange
import MkLib.SetTheory.Definitions.Classes.UniversalClass
import MkLib.MemImpliesIsElement
import MkLib.SetTheory.Axioms.Extensionality
import MkLib.SetTheory.Axioms.LimitationOfSize
import MkLib.SetTheory.Axioms.SchemaOfClassComprehension
import MkLib.SetTheory.Theorems.OrderedPairCharacterization
import MkLib.SetTheory.Theorems.OrderedPairIsElement
import MkLib.SetTheory.Theorems.Replacement

namespace MkLib

/--
  The empty class is an element, given that *some* element exists (so the universe is
  nonempty). Proved directly from the Axiom of Limitation of Size: an injection from the
  universal class into `∅` would force some element into `∅`.
-/
theorem isElement_emptyClass_of_isElement {X : Class} (hX : IsElement X) :
    IsElement (∅ : Class) := by
  rcases Classical.em (IsElement (∅ : Class)) with hEmpty | hne
  · exact hEmpty
  · obtain ⟨I, hIfrom, _hIinj⟩ :=
      embedsUniverseInto_of_not_isElement (C := (∅ : Class)) hne
    have hXuniv : X ∈ universeClass := (mem_universeClass_iff_isElement X).mpr hX
    have hXdom : X ∈ relationDomain I (isRelation I universeClass (∅ : Class) hIfrom.1) :=
      hIfrom.domain_eq.symm ▸ hXuniv
    obtain ⟨y₀, hy₀, hIy⟩ :=
      exists_output_of_mem_relationDomain I (isRelation I universeClass (∅ : Class) hIfrom.1) X hX hXdom
    rcases (mem_cartesianProduct_iff' universeClass (∅ : Class)
        (orderedPair X y₀ hX hy₀)).mp (hIfrom.1 hIy) with ⟨v, y₁, hv, hy₁, heq, _, hyEmpty⟩
    obtain ⟨rfl, hyeq⟩ := (orderedPair_eq_iff hX hy₀ hv hy₁).mp heq
    subst hyeq
    exact absurd hyEmpty (not_mem_emptyClass y₀)

def subsetCollapseFormula (X Y a : Class) (v : Fin 1 → Class) : Prop :=
  ∃ x y, ∃ (hx : IsElement x) (hy : IsElement y),
    v 0 = orderedPair x y hx hy ∧
      x ∈ X ∧
        ((x ∈ Y ∧ y = x) ∨ (x ∉ Y ∧ y = a))

theorem subsetCollapseFormula_iff (X Y a p : Class) :
    subsetCollapseFormula X Y a (Fin.cases p Fin.elim0) ↔
      ∃ x y, ∃ (hx : IsElement x) (hy : IsElement y),
        p = orderedPair x y hx hy ∧
          x ∈ X ∧
            ((x ∈ Y ∧ y = x) ∨ (x ∉ Y ∧ y = a)) := by
  simp [subsetCollapseFormula, Fin.cases]

/--
  Graph of $x \mapsto x$ if $x \in Y$, else $a$, for $x \in X$.
-/
noncomputable def subsetCollapseGraph (X Y a : Class) : Class :=
  Classical.choose
    (schemaOfClassComprehension (n := 0) (subsetCollapseFormula X Y a) Fin.elim0)

theorem mem_subsetCollapseGraph_iff (X Y a p : Class) :
    p ∈ subsetCollapseGraph X Y a ↔
      subsetCollapseFormula X Y a (Fin.cases p Fin.elim0) ∧ IsElement p :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0) (subsetCollapseFormula X Y a) Fin.elim0) p

theorem mem_subsetCollapseGraph_iff' (X Y a p : Class) :
    p ∈ subsetCollapseGraph X Y a ↔
      ∃ x y, ∃ (hx : IsElement x) (hy : IsElement y),
        p = orderedPair x y hx hy ∧
          x ∈ X ∧
            ((x ∈ Y ∧ y = x) ∨ (x ∉ Y ∧ y = a)) := by
  rw [mem_subsetCollapseGraph_iff, subsetCollapseFormula_iff]
  refine Iff.intro (fun ⟨h, _⟩ => h) (fun ⟨x, y, hx, hy, heq, hxX, hcase⟩ =>
    ⟨⟨x, y, hx, hy, heq, hxX, hcase⟩, heq ▸ isElement_orderedPair x y hx hy⟩)

theorem mem_subsetCollapseGraph_pair {X Y a x y : Class} (hx : IsElement x) (hy : IsElement y)
    (hxX : x ∈ X) (hcase : (x ∈ Y ∧ y = x) ∨ (x ∉ Y ∧ y = a)) :
    orderedPair x y hx hy ∈ subsetCollapseGraph X Y a := by
  rw [mem_subsetCollapseGraph_iff']
  exact ⟨x, y, hx, hy, rfl, hxX, hcase⟩

theorem isFunction_subsetCollapseGraph (X Y a : Class) :
    IsFunction (subsetCollapseGraph X Y a) := by
  refine ⟨⟨universeClass, universeClass, ?_⟩, ?_⟩
  · intro p hp
    rcases (mem_subsetCollapseGraph_iff' X Y a p).mp hp with ⟨x, y, hx, hy, rfl, _, _⟩
    exact (mem_cartesianProduct_iff' universeClass universeClass _).mpr
      ⟨x, y, hx, hy, rfl, (mem_universeClass_iff_isElement x).mpr hx,
        (mem_universeClass_iff_isElement y).mpr hy⟩
  intro x y y' hx hy hy' hxy hxy'
  obtain ⟨x₁, y₁, hx₁, hy₁, heq1, _, hcase1⟩ :=
    (mem_subsetCollapseGraph_iff' X Y a (orderedPair x y hx hy)).mp hxy
  obtain ⟨x₂, y₂, hx₂, hy₂, heq2, _, hcase2⟩ :=
    (mem_subsetCollapseGraph_iff' X Y a (orderedPair x y' hx hy')).mp hxy'
  obtain ⟨rfl, hyeq⟩ := (orderedPair_eq_iff hx hy hx₁ hy₁).mp heq1
  obtain ⟨rfl, hy'eq⟩ := (orderedPair_eq_iff hx hy' hx₂ hy₂).mp heq2
  subst hyeq hy'eq
  rcases hcase1 with hIn | hOut
  · rcases hcase2 with hIn' | hOut'
    · exact hIn.2.trans hIn'.2.symm
    · exact absurd hIn.1 hOut'.1
  · rcases hcase2 with hIn' | hOut'
    · exact absurd hIn'.1 hOut.1
    · exact hOut.2.trans hOut'.2.symm

theorem relationDomain_subsetCollapseGraph_eq {X Y a : Class}
    (_hY : Y ⊆ X) (haY : a ∈ Y) :
    relationDomain (subsetCollapseGraph X Y a) (isFunction_subsetCollapseGraph X Y a).1 = X := by
  apply extensionality
  intro x
  rw [mem_relationDomain_iff' (subsetCollapseGraph X Y a) (isFunction_subsetCollapseGraph X Y a).1]
  constructor
  · rintro ⟨y, hx, hy, hmem⟩
    obtain ⟨x', y', hx', hy', heq, hxX, _⟩ :=
      (mem_subsetCollapseGraph_iff' X Y a (orderedPair x y hx hy)).mp hmem
    obtain ⟨rfl, _⟩ := (orderedPair_eq_iff hx hy hx' hy').mp heq
    exact hxX
  · intro hxX
    let hx := mem_implies_isElement x X hxX
    by_cases hxY : x ∈ Y
    · refine ⟨x, hx, hx, mem_subsetCollapseGraph_pair hx hx hxX (Or.inl ⟨hxY, rfl⟩)⟩
    · refine ⟨a, hx, mem_implies_isElement a Y haY,
        mem_subsetCollapseGraph_pair hx (mem_implies_isElement a Y haY) hxX (Or.inr ⟨hxY, rfl⟩)⟩

theorem relationRange_subsetCollapseGraph_eq {X Y a : Class}
    (hY : Y ⊆ X) (haY : a ∈ Y) :
    relationRange (subsetCollapseGraph X Y a) (isFunction_subsetCollapseGraph X Y a).1 = Y := by
  apply extensionality
  intro z
  rw [mem_relationRange_iff' (subsetCollapseGraph X Y a) (isFunction_subsetCollapseGraph X Y a).1]
  constructor
  · rintro ⟨x, hx, hz, hmem⟩
    rcases (mem_subsetCollapseGraph_iff' X Y a (orderedPair x z hx hz)).mp hmem with
      ⟨x', y', hx', hy', heq, _, hcase⟩
    obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hx hz hx' hy').mp heq
    rcases hcase with ⟨hxY, heqY⟩ | ⟨_, heqA⟩
    · simpa [heqY] using hxY
    · simpa [heqA] using haY
  · intro hzY
    let hz := mem_implies_isElement z Y hzY
    refine ⟨z, hz, hz, mem_subsetCollapseGraph_pair hz hz (hY z hzY) (Or.inl ⟨hzY, rfl⟩)⟩

/--
  Subset theorem (separation): every subclass of a set is a set.
-/
theorem subset_of_element {X Y : Class} (hX : IsElement X) (hY : Y ⊆ X) : IsElement Y := by
  by_cases hempty : ClassHasNoMembers Y
  · rw [eq_emptyClass_iff_classHasNoMembers.mpr hempty]
    exact isElement_emptyClass_of_isElement hX
  · rcases Classical.not_forall.mp hempty with ⟨a, ha⟩
    let haY := Classical.not_not.mp ha
    let f := subsetCollapseGraph X Y a
    have hf : IsFunction f := isFunction_subsetCollapseGraph X Y a
    have hdom : relationDomain f hf.1 = X := relationDomain_subsetCollapseGraph_eq hY haY
    have hran : relationRange f hf.1 = Y := relationRange_subsetCollapseGraph_eq hY haY
    have hrElem := replacement hf (hdom.symm ▸ hX)
    exact hran.symm ▸ hrElem

end MkLib
