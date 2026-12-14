/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/d-6E1GfvjEqwVHOG6lZ4O

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Numbers.Multiplication
import MkLib.SetTheory.Definitions.Numbers.NaturalNumber
import MkLib.SetTheory.Definitions.Numbers.OneNat
import MkLib.SetTheory.Definitions.Recursion.RecIterFromPrimRec
import MkLib.SetTheory.Theorems.OrderedPairCharacterization

namespace MkLib

def mulLeftMFormula (m : Class) (hm : m ∈ naturalNumbers) (v : Fin 1 → Class) : Prop :=
  ∃ x y, ∃ (hx : x ∈ naturalNumbers) (hy : y ∈ naturalNumbers),
    v 0 = orderedPair x y (isElement_of_mem_naturalNumbers hx) (isElement_of_mem_naturalNumbers hy) ∧
      y = mulNat m x hm hx

theorem mulLeftMFormula_iff (m : Class) (hm : m ∈ naturalNumbers) (p : Class) :
    mulLeftMFormula m hm (Fin.cases p Fin.elim0) ↔
      ∃ x y, ∃ (hx : x ∈ naturalNumbers) (hy : y ∈ naturalNumbers),
        p = orderedPair x y (isElement_of_mem_naturalNumbers hx) (isElement_of_mem_naturalNumbers hy) ∧
          y = mulNat m x hm hx := by
  simp [mulLeftMFormula, Fin.cases]

noncomputable def mulLeftMGraph (m : Class) (hm : m ∈ naturalNumbers) : Class :=
  Classical.choose (schemaOfClassComprehension (n := 0) (mulLeftMFormula m hm) Fin.elim0)

theorem mem_mulLeftMGraph_iff (m : Class) (hm : m ∈ naturalNumbers) (p : Class) :
    p ∈ mulLeftMGraph m hm ↔ mulLeftMFormula m hm (Fin.cases p Fin.elim0) ∧ IsElement p :=
  Classical.choose_spec (schemaOfClassComprehension (n := 0) (mulLeftMFormula m hm) Fin.elim0) p

theorem mem_mulLeftMGraph_iff' (m : Class) (hm : m ∈ naturalNumbers) (p : Class) :
    p ∈ mulLeftMGraph m hm ↔
      ∃ x y, ∃ (hx : x ∈ naturalNumbers) (hy : y ∈ naturalNumbers),
        p = orderedPair x y (isElement_of_mem_naturalNumbers hx) (isElement_of_mem_naturalNumbers hy) ∧
          y = mulNat m x hm hx := by
  rw [mem_mulLeftMGraph_iff, mulLeftMFormula_iff]
  refine Iff.intro (fun ⟨h, _⟩ => h) (fun ⟨x, y, hx, hy, heq, hEq⟩ =>
    ⟨⟨x, y, hx, hy, heq, hEq⟩, heq ▸ isElement_orderedPair x y
      (isElement_of_mem_naturalNumbers hx) (isElement_of_mem_naturalNumbers hy)⟩)

theorem memRelPair_mulLeftMGraph (m : Class) (hm : m ∈ naturalNumbers) (x : Class) (hx : x ∈ naturalNumbers) :
    memRelPair (mulLeftMGraph m hm) x (mulNat m x hm hx)
      (isElement_of_mem_naturalNumbers hx)
      (isElement_of_mem_naturalNumbers (mulNat_mem m x hm hx)) := by
  rw [memRelPair]
  exact (mem_mulLeftMGraph_iff' m hm _).mpr
    ⟨x, mulNat m x hm hx, hx, mulNat_mem m x hm hx, rfl, rfl⟩

theorem isFunctionFromInto_mulLeftMGraph (m : Class) (hm : m ∈ naturalNumbers) :
    IsFunctionFromInto (mulLeftMGraph m hm) naturalNumbers naturalNumbers := by
  constructor
  · intro p hp
    rcases (mem_mulLeftMGraph_iff' m hm p).mp hp with ⟨x, y, hx, hy, rfl, _⟩
    refine ⟨x, y, isElement_of_mem_naturalNumbers hx, isElement_of_mem_naturalNumbers hy, rfl, hx, hy⟩
  · intro x hx
    refine ⟨mulNat m x hm hx, mulNat_mem m x hm hx, memRelPair_mulLeftMGraph m hm x hx, ?_⟩
    intro y' hy' hmem
    rw [memRelPair] at hmem
    obtain ⟨_, y₂, _, _, heq, hEq⟩ :=
      (mem_mulLeftMGraph_iff' m hm (orderedPair x y'
        (mem_implies_isElement x naturalNumbers hx) (mem_implies_isElement y' naturalNumbers hy'))).mp hmem
    have ⟨hxeq, hyeq⟩ :=
      orderedPair_eq_components (mem_implies_isElement x naturalNumbers hx)
        (mem_implies_isElement y' naturalNumbers hy') _ _ heq
    subst hxeq
    rw [← hyeq] at hEq
    exact hEq

/--
  Exponentiation on `ℕ`: `expNat m n` is `M_m^n(1)` where `M_m(y) = m × y`.
-/
noncomputable def expNat (m n : Class) (hm : m ∈ naturalNumbers) (hn : n ∈ naturalNumbers) : Class :=
  recIterAt naturalNumbers oneNat (mulLeftMGraph m hm) isElement_naturalNumbers oneNat_mem_naturalNumbers
    (isFunctionFromInto_mulLeftMGraph m hm) n hn

theorem expNat_mem (m n : Class) (hm : m ∈ naturalNumbers) (hn : n ∈ naturalNumbers) :
    expNat m n hm hn ∈ naturalNumbers :=
  recIterAt_mem naturalNumbers oneNat (mulLeftMGraph m hm) isElement_naturalNumbers oneNat_mem_naturalNumbers
    (isFunctionFromInto_mulLeftMGraph m hm) n hn

end MkLib
