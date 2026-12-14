/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/xq4IgDWGGDlIcrlEFkIWu

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Functions.Bijective
import MkLib.SetTheory.Definitions.PairsAndProducts.CartesianProduct
import MkLib.SetTheory.Definitions.Functions.EmbedsInto
import MkLib.SetTheory.Definitions.Functions.FunctionFrom
import MkLib.SetTheory.Definitions.Functions.Function
import MkLib.SetTheory.Definitions.PairsAndProducts.PairClass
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

def cantorDiagonalFormulaFor (f X : Class) (v : Fin 1 → Class) : Prop :=
  let x := v 0
  x ∈ X ∧
    ∀ y, (∃ (hx : IsElement x) (hy : IsElement y), orderedPair x y hx hy ∈ f) → x ∉ y

theorem cantorDiagonalFormulaFor_iff (f X x : Class) :
    cantorDiagonalFormulaFor f X (Fin.cases x Fin.elim0) ↔
      x ∈ X ∧
        ∀ y, (∃ (hx : IsElement x) (hy : IsElement y), orderedPair x y hx hy ∈ f) → x ∉ y := by
  simp [cantorDiagonalFormulaFor]

noncomputable def cantorDiagonalClass (f X : Class) : Class :=
  Classical.choose
    (schemaOfClassComprehension (n := 0) (cantorDiagonalFormulaFor f X) Fin.elim0)

theorem mem_cantorDiagonalClass_iff (f X z : Class) :
    z ∈ cantorDiagonalClass f X ↔
      cantorDiagonalFormulaFor f X (Fin.cases z Fin.elim0) ∧ IsElement z :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0) (cantorDiagonalFormulaFor f X) Fin.elim0) z

theorem mem_cantorDiagonalClass_iff' (f X z : Class) :
    z ∈ cantorDiagonalClass f X ↔
      z ∈ X ∧
        ∀ y, (∃ (hx : IsElement z) (hy : IsElement y), orderedPair z y hx hy ∈ f) → z ∉ y := by
  rw [mem_cantorDiagonalClass_iff, cantorDiagonalFormulaFor_iff]
  exact Iff.intro (fun ⟨h, _⟩ => h) (fun h => ⟨h, mem_implies_isElement z X h.1⟩)

theorem cantorDiagonal_subset (f X : Class) : cantorDiagonalClass f X ⊆ X := by
  intro z hz
  exact (mem_cantorDiagonalClass_iff' f X z).mp hz |>.1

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

private theorem not_mem_diagonal_of_mem (f X a : Class) (ha : IsElement a)
    (hDa : IsElement (cantorDiagonalClass f X))
    (hval : orderedPair a (cantorDiagonalClass f X) ha hDa ∈ f)
    (hmem : a ∈ cantorDiagonalClass f X) : False := by
  have hn := (mem_cantorDiagonalClass_iff' f X a).mp hmem |>.2 (cantorDiagonalClass f X)
    ⟨ha, hDa, hval⟩
  exact hn hmem

private theorem isElement_cantorDiagonalClass {X : Class} (hX : IsElement X) (f : Class) :
    IsElement (cantorDiagonalClass f X) :=
  subset_of_element hX (cantorDiagonal_subset f X)

private theorem mem_powerClass_cantorDiagonal {X : Class} (hX : IsElement X) (f : Class) :
    cantorDiagonalClass f X ∈ powerClass X := by
  rw [mem_powerClass_iff']
  exact ⟨isElement_cantorDiagonalClass hX f, cantorDiagonal_subset f X⟩

private theorem not_surjectiveOnto_powerClass {X : Class} (hX : IsElement X) (f : Class)
    (hf : IsFunctionFrom f X (powerClass X)) (hsurj : IsSurjectiveOnto f (powerClass X)) : False := by
  let D := cantorDiagonalClass f X
  have hDpow : D ∈ powerClass X := mem_powerClass_cantorDiagonal hX f
  have hDmem : D ∈ relationRange f := hsurj.symm ▸ hDpow
  rcases (mem_relationRange_iff' f D).mp hDmem with ⟨a, ha, hDa, hxy⟩
  have hfFn : IsFunction f := hf.2
  by_cases hmem : a ∈ D
  · exact not_mem_diagonal_of_mem f X a ha hDa hxy hmem
  · have haInD : a ∈ D := by
      rw [mem_cantorDiagonalClass_iff']
      refine ⟨mem_isRelationFrom_left ha hDa hf.1 hxy, fun y hpair hay => ?_⟩
      rcases hpair with ⟨_, hy, pairIn⟩
      have heqy : y = D := hfFn ha hy hDa pairIn hxy
      subst heqy
      exact hmem hay
    exact not_mem_diagonal_of_mem f X a ha hDa hxy haInD

theorem embedsInto_singletonMap (X : Class) : embedsInto X (powerClass X) := by
  refine ⟨singletonIntoPowerMap X, ⟨?rel, ?fn, ?tot⟩, ?inj⟩
  · intro p hp
    rcases (mem_singletonIntoPowerMap_iff X p).mp hp with ⟨hform, _⟩
    rcases hform with ⟨x, hx, heq, hxX⟩
    exact (mem_cartesianProduct_iff' X (powerClass X) p).mpr
      ⟨x, pairClass x x, hx, isElement_pairClass x x hx hx, heq, hxX,
        mem_powerClass_pairClass hx hxX⟩
  · intro x y y' hx hy hy' mem1 mem2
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
  · apply extensionality
    intro x
    constructor
    · intro hxdom
      rcases (mem_relationDomain_iff' (singletonIntoPowerMap X) x).mp hxdom with ⟨y, hx, hy, hxy⟩
      rcases (mem_singletonIntoPowerMap_iff X (orderedPair x y hx hy)).mp hxy with ⟨hform, _⟩
      rcases hform with ⟨a, ha, heq, haX⟩
      dsimp [Fin.cases, fin_cases_zero] at heq
      obtain ⟨rfl, _⟩ :=
        (orderedPair_eq_iff hx hy ha (isElement_pairClass a a ha ha)).mp heq
      exact haX
    · intro hxX
      have hx : IsElement x := mem_implies_isElement x X hxX
      exact (mem_relationDomain_iff' (singletonIntoPowerMap X) x).mpr
        ⟨pairClass x x, hx, isElement_pairClass x x hx hx,
          mem_singletonIntoPowerMap_iff' X hx hxX⟩
  · intro x x' y hx hx' hy mem1 mem2
    rcases (mem_singletonIntoPowerMap_iff X (orderedPair x y hx hy)).mp mem1 with ⟨h1, _⟩
    rcases (mem_singletonIntoPowerMap_iff X (orderedPair x' y hx' hy)).mp mem2 with ⟨h2, _⟩
    rcases h1 with ⟨a, ha, heq1, _⟩
    rcases h2 with ⟨b, hb, heq2, _⟩
    dsimp [Fin.cases, fin_cases_zero] at heq1 heq2
    obtain ⟨rfl, hyx⟩ :=
      (orderedPair_eq_iff hx hy ha (isElement_pairClass a a ha ha)).mp heq1
    obtain ⟨rfl, hyx'⟩ :=
      (orderedPair_eq_iff hx' hy hb (isElement_pairClass b b hb hb)).mp heq2
    exact eq_of_pairClass_singleton hx hx' (hyx.symm.trans hyx')

theorem cantor_theorem {X : Class} (hX : IsElement X) :
    ¬ embedsInto (powerClass X) X := by
  intro hPX
  rcases schroeder_bernstein (embedsInto_singletonMap X) hPX with ⟨h, hbij⟩
  rcases hbij with ⟨hf, _, hsurj⟩
  exact not_surjectiveOnto_powerClass hX h hf hsurj

end MkLib
