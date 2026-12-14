/-
  mklib:link node=wiki-nodes/set-theory/cantors-theorem.md
-/

import MkLib.SetTheory.Definitions.Functions.Bijective
import MkLib.SetTheory.Definitions.PairsAndProducts.CartesianProduct
import MkLib.SetTheory.Definitions.Functions.FunctionFrom
import MkLib.SetTheory.Definitions.Functions.Injective
import MkLib.SetTheory.Definitions.Functions.Function
import MkLib.SetTheory.Definitions.Functions.FunctionValue
import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Definitions.Classes.PowerClass
import MkLib.SetTheory.Definitions.Relations.RelationDomain
import MkLib.SetTheory.Definitions.Functions.Surjective
import MkLib.SetTheory.Axioms.Extensionality
import MkLib.SetTheory.Axioms.Pairing
import MkLib.SetTheory.Axioms.SchemaOfClassComprehension
import MkLib.SetTheory.Theorems.OrderedPairCharacterization
import MkLib.SetTheory.Theorems.OrderedPairIsElement
import MkLib.SetTheory.Theorems.RelationComposeIsFunction
import MkLib.SetTheory.Theorems.SchroederBernstein
import MkLib.SetTheory.Theorems.SubsetOfElement

namespace MkLib

def cantorDiagonalFormulaFor (f X : Class) (hf : IsFunctionFrom f X (powerClass X))
    (v : Fin 1 → Class) : Prop :=
  v 0 ∈ X ∧
    ∀ hxX : v 0 ∈ X,
      v 0 ∉ functionValue f (isRelation f X (powerClass X) hf.1) (v 0)
        (mem_implies_isElement (v 0) X hxX) hf.2 (hf.domain_eq.symm ▸ hxX)

theorem cantorDiagonalFormulaFor_iff (f X : Class) (hf : IsFunctionFrom f X (powerClass X))
    (x : Class) :
    cantorDiagonalFormulaFor f X hf (Fin.cases x Fin.elim0) ↔
      x ∈ X ∧
        ∀ hxX : x ∈ X,
          x ∉ functionValue f (isRelation f X (powerClass X) hf.1) x
            (mem_implies_isElement x X hxX) hf.2 (hf.domain_eq.symm ▸ hxX) := by
  simp [cantorDiagonalFormulaFor, Fin.cases]

noncomputable def cantorDiagonalClass (f X : Class) (hf : IsFunctionFrom f X (powerClass X)) :
    Class :=
  Classical.choose
    (schemaOfClassComprehension (n := 0) (cantorDiagonalFormulaFor f X hf) Fin.elim0)

theorem mem_cantorDiagonalClass_iff (f X : Class) (hf : IsFunctionFrom f X (powerClass X))
    (z : Class) :
    z ∈ cantorDiagonalClass f X hf ↔
      cantorDiagonalFormulaFor f X hf (Fin.cases z Fin.elim0) ∧ IsElement z :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0) (cantorDiagonalFormulaFor f X hf) Fin.elim0) z

theorem mem_cantorDiagonalClass_iff' (f X : Class) (hf : IsFunctionFrom f X (powerClass X))
    (z : Class) :
    z ∈ cantorDiagonalClass f X hf ↔
      z ∈ X ∧
        ∀ hxX : z ∈ X,
          z ∉ functionValue f (isRelation f X (powerClass X) hf.1) z
            (mem_implies_isElement z X hxX) hf.2 (hf.domain_eq.symm ▸ hxX) := by
  rw [mem_cantorDiagonalClass_iff, cantorDiagonalFormulaFor_iff]
  exact Iff.intro (fun ⟨h, _⟩ => h) (fun h => ⟨h, mem_implies_isElement z X h.1⟩)

theorem cantorDiagonal_subset (f X : Class) (hf : IsFunctionFrom f X (powerClass X)) :
    cantorDiagonalClass f X hf ⊆ X := by
  intro z hz
  exact (mem_cantorDiagonalClass_iff' f X hf z).mp hz |>.1

def singletonIntoPowerFormulaFor (X : Class) (v : Fin 1 → Class) : Prop :=
  ∃ x, ∃ (hx : IsElement x),
    v 0 = orderedPair x (pairClass x x) hx (isElement_pairClass x x hx hx) ∧ x ∈ X

theorem singletonIntoPowerFormulaFor_iff (X p : Class) :
    singletonIntoPowerFormulaFor X (Fin.cases p Fin.elim0) ↔
      ∃ x, ∃ (hx : IsElement x),
        p = orderedPair x (pairClass x x) hx (isElement_pairClass x x hx hx) ∧ x ∈ X := by
  simp [singletonIntoPowerFormulaFor]

noncomputable def singletonIntoPowerMap (X : Class) : Class :=
  Classical.choose
    (schemaOfClassComprehension (n := 0) (singletonIntoPowerFormulaFor X) Fin.elim0)

theorem mem_singletonIntoPowerMap_iff (X p : Class) :
    p ∈ singletonIntoPowerMap X ↔
      singletonIntoPowerFormulaFor X (Fin.cases p Fin.elim0) ∧ IsElement p :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0) (singletonIntoPowerFormulaFor X) Fin.elim0) p

theorem mem_singletonIntoPowerMap_iff' (X : Class) {x : Class} (hx : IsElement x) (hxX : x ∈ X) :
    orderedPair x (pairClass x x) hx (isElement_pairClass x x hx hx) ∈ singletonIntoPowerMap X := by
  rw [mem_singletonIntoPowerMap_iff, singletonIntoPowerFormulaFor_iff]
  exact ⟨⟨x, hx, rfl, hxX⟩, isElement_orderedPair x (pairClass x x) hx
    (isElement_pairClass x x hx hx)⟩

theorem pairClass_subset_of_mem {X x : Class} (hxX : x ∈ X) : pairClass x x ⊆ X := by
  intro z hz
  rw [mem_pairClass_iff'] at hz
  rcases hz.1 with rfl | rfl <;> exact hxX

theorem mem_powerClass_pairClass {X x : Class} (hx : IsElement x) (hxX : x ∈ X) :
    pairClass x x ∈ powerClass X := by
  rw [mem_powerClass_iff']
  exact ⟨isElement_pairClass x x hx hx, pairClass_subset_of_mem hxX⟩

private theorem fin_cases_zero (p : Class) : Fin.cases p Fin.elim0 (0 : Fin 1) = p := rfl

private theorem isElement_cantorDiagonalClass {X : Class} (hX : IsElement X) (f : Class)
    (hf : IsFunctionFrom f X (powerClass X)) :
    IsElement (cantorDiagonalClass f X hf) :=
  subset_of_element hX (cantorDiagonal_subset f X hf)

private theorem mem_powerClass_cantorDiagonal {X : Class} (hX : IsElement X) (f : Class)
    (hf : IsFunctionFrom f X (powerClass X)) :
    cantorDiagonalClass f X hf ∈ powerClass X := by
  rw [mem_powerClass_iff']
  exact ⟨isElement_cantorDiagonalClass hX f hf, cantorDiagonal_subset f X hf⟩

private theorem not_surjectiveOnto_powerClass {X : Class} (hX : IsElement X) (f : Class)
    (hf : IsFunctionFrom f X (powerClass X)) (hsurj : IsSurjectiveOnto f (powerClass X)) : False := by
  let D := cantorDiagonalClass f X hf
  have hDpow : D ∈ powerClass X := mem_powerClass_cantorDiagonal hX f hf
  rcases hsurj with ⟨hfS, hrange⟩
  have hDmem : D ∈ relationRange f hfS.1 := hrange.symm ▸ hDpow
  rcases (mem_relationRange_iff' f hfS.1 D).mp hDmem with ⟨a, ha, hDa, hxy⟩
  have haX : a ∈ X := mem_isRelationFrom_left ha hDa hf.1 hxy
  have hadom : a ∈ relationDomain f (isRelation f X (powerClass X) hf.1) :=
    hf.domain_eq.symm ▸ haX
  have hae : IsElement a := mem_implies_isElement a X haX
  have hxyv : orderedPair a D hae hDa ∈ f := hxy
  have hfa :
      functionValue f (isRelation f X (powerClass X) hf.1) a hae hf.2 hadom = D :=
    functionValue_eq_of_mem f a D hae hDa (isRelation f X (powerClass X) hf.1) hf.2 hadom hxyv
  by_cases hmem : a ∈ D
  · exact ((mem_cantorDiagonalClass_iff' f X hf a).mp hmem).2 haX (hfa.symm ▸ hmem)
  · have haInD : a ∈ D := by
      rw [mem_cantorDiagonalClass_iff']
      refine ⟨haX, fun hxX => ?_⟩
      have hfaX :
          functionValue f (isRelation f X (powerClass X) hf.1) a
            (mem_implies_isElement a X hxX) hf.2 (hf.domain_eq.symm ▸ hxX) = D :=
        functionValue_eq_of_mem f a D (mem_implies_isElement a X hxX) hDa
          (isRelation f X (powerClass X) hf.1) hf.2 (hf.domain_eq.symm ▸ hxX) hxy
      exact hfaX.symm ▸ hmem
    exact hmem haInD

theorem exists_injection_singletonIntoPowerMap (X : Class) :
    ∃ f, IsFunctionFrom f X (powerClass X) ∧ IsInjective f := by
  have hrel : IsRelationFrom (singletonIntoPowerMap X) X (powerClass X) := by
    intro p hp
    rcases (mem_singletonIntoPowerMap_iff X p).mp hp with ⟨hform, _⟩
    rcases hform with ⟨x, hx, heq, hxX⟩
    exact (mem_cartesianProduct_iff' X (powerClass X) p).mpr
      ⟨x, pairClass x x, hx, isElement_pairClass x x hx hx, heq, hxX,
        mem_powerClass_pairClass hx hxX⟩
  have hfn : IsFunction (singletonIntoPowerMap X) := by
    refine ⟨isRelation _ _ _ hrel, ?_⟩
    intro x y y' hx hy hy' mem1 mem2
    rcases (mem_singletonIntoPowerMap_iff X (orderedPair x y hx hy)).mp mem1 with ⟨h1, _⟩
    rcases (mem_singletonIntoPowerMap_iff X (orderedPair x y' hx hy')).mp mem2 with ⟨h2, _⟩
    rcases h1 with ⟨a, ha, heq1, _⟩
    rcases h2 with ⟨b, hb, heq2, _⟩
    dsimp [Fin.cases, fin_cases_zero] at heq1 heq2
    obtain ⟨rfl, rfl⟩ :=
      (orderedPair_eq_iff hx hy ha (isElement_pairClass a a ha ha)).mp heq1
    obtain ⟨rfl, rfl⟩ :=
      (orderedPair_eq_iff hx hy' hb (isElement_pairClass b b hb hb)).mp heq2
    rfl
  refine ⟨singletonIntoPowerMap X, ⟨hrel, hfn, ?_⟩, ⟨hfn, ?_⟩⟩
  · apply extensionality
    intro x
    constructor
    · intro hxdom
      rcases (mem_relationDomain_iff' (singletonIntoPowerMap X) (isRelation _ _ _ hrel) x).mp hxdom with ⟨y, hx, hy, hxy⟩
      rcases (mem_singletonIntoPowerMap_iff X (orderedPair x y hx hy)).mp hxy with ⟨hform, _⟩
      rcases hform with ⟨a, ha, heq, haX⟩
      dsimp [Fin.cases, fin_cases_zero] at heq
      obtain ⟨rfl, _⟩ :=
        (orderedPair_eq_iff hx hy ha (isElement_pairClass a a ha ha)).mp heq
      exact haX
    · intro hxX
      have hx : IsElement x := mem_implies_isElement x X hxX
      exact (mem_relationDomain_iff' (singletonIntoPowerMap X) (isRelation _ _ _ hrel) x).mpr
        ⟨pairClass x x, hx, isElement_pairClass x x hx hx,
          mem_singletonIntoPowerMap_iff' X hx hxX⟩
  · intro _ x x' hx hx' hxdom hx'dom hval
    obtain ⟨hy, mem1⟩ :=
      mem_functionValue_iff (singletonIntoPowerMap X) (isRelation _ _ _ hrel) x hx hfn hxdom
    obtain ⟨hy', mem2⟩ :=
      mem_functionValue_iff (singletonIntoPowerMap X) (isRelation _ _ _ hrel) x' hx' hfn hx'dom
    have mem2 :=
      orderedPair_mem_right (x := x')
        (y := functionValue (singletonIntoPowerMap X) (isRelation _ _ _ hrel) x' hx' hfn hx'dom)
        (y' := functionValue (singletonIntoPowerMap X) (isRelation _ _ _ hrel) x hx hfn hxdom)
        hx' hy' hy hval.symm mem2
    rcases (mem_singletonIntoPowerMap_iff X
        (orderedPair x (functionValue (singletonIntoPowerMap X) (isRelation _ _ _ hrel) x hx hfn hxdom)
          hx hy)).mp mem1 with ⟨h1, _⟩
    rcases (mem_singletonIntoPowerMap_iff X
        (orderedPair x' (functionValue (singletonIntoPowerMap X) (isRelation _ _ _ hrel) x hx hfn hxdom)
          hx' hy)).mp mem2 with ⟨h2, _⟩
    rcases h1 with ⟨a, ha, heq1, _⟩
    rcases h2 with ⟨b, hb, heq2, _⟩
    dsimp [Fin.cases, fin_cases_zero] at heq1 heq2
    obtain ⟨rfl, hyx⟩ :=
      (orderedPair_eq_iff hx hy ha (isElement_pairClass a a ha ha)).mp heq1
    obtain ⟨rfl, hyx'⟩ :=
      (orderedPair_eq_iff hx' hy hb (isElement_pairClass b b hb hb)).mp heq2
    exact eq_of_pairClass_singleton hx hx' (hyx.symm.trans hyx')

theorem cantor_theorem {X : Class} (hX : IsElement X) :
    ¬ ∃ f, IsFunctionFrom f (powerClass X) X ∧ IsInjective f := by
  intro hPX
  rcases schroeder_bernstein (exists_injection_singletonIntoPowerMap X) hPX with ⟨h, hbij⟩
  rcases hbij with ⟨hf, _, hsurj⟩
  exact not_surjectiveOnto_powerClass hX h hf hsurj

end MkLib
