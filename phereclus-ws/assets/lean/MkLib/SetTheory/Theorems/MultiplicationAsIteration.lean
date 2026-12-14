/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/6qTECMj3MkBhwYoo8Rx2Q

  Coverage failed. The body sets A_m(x) equal to m + x, so m times n is an iterate of left
  addition. mulNat_eq_recIter_addRight equates m times n with the iterate of x mapped to x + m.
  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Numbers.Addition
import MkLib.SetTheory.Definitions.Numbers.Multiplication
import MkLib.SetTheory.Definitions.Numbers.NaturalNumber
import MkLib.SetTheory.Definitions.Recursion.RecIterFromPrimRec
import MkLib.SetTheory.Theorems.OrderedPairCharacterization

namespace MkLib

def addRightMFormula (m : Class) (hm : m ∈ naturalNumbers) (v : Fin 1 → Class) : Prop :=
  ∃ x y, ∃ (hx : x ∈ naturalNumbers) (hy : y ∈ naturalNumbers),
    v 0 = orderedPair x y (isElement_of_mem_naturalNumbers hx) (isElement_of_mem_naturalNumbers hy) ∧
      y = addNat x m hx hm

theorem addRightMFormula_iff (m : Class) (hm : m ∈ naturalNumbers) (p : Class) :
    addRightMFormula m hm (Fin.cases p Fin.elim0) ↔
      ∃ x y, ∃ (hx : x ∈ naturalNumbers) (hy : y ∈ naturalNumbers),
        p = orderedPair x y (isElement_of_mem_naturalNumbers hx) (isElement_of_mem_naturalNumbers hy) ∧
          y = addNat x m hx hm := by
  simp [addRightMFormula, Fin.cases]

noncomputable def addRightMGraph (m : Class) (hm : m ∈ naturalNumbers) : Class :=
  Classical.choose (schemaOfClassComprehension (n := 0) (addRightMFormula m hm) Fin.elim0)

theorem mem_addRightMGraph_iff (m : Class) (hm : m ∈ naturalNumbers) (p : Class) :
    p ∈ addRightMGraph m hm ↔ addRightMFormula m hm (Fin.cases p Fin.elim0) ∧ IsElement p :=
  Classical.choose_spec (schemaOfClassComprehension (n := 0) (addRightMFormula m hm) Fin.elim0) p

theorem mem_addRightMGraph_iff' (m : Class) (hm : m ∈ naturalNumbers) (p : Class) :
    p ∈ addRightMGraph m hm ↔
      ∃ x y, ∃ (hx : x ∈ naturalNumbers) (hy : y ∈ naturalNumbers),
        p = orderedPair x y (isElement_of_mem_naturalNumbers hx) (isElement_of_mem_naturalNumbers hy) ∧
          y = addNat x m hx hm := by
  rw [mem_addRightMGraph_iff, addRightMFormula_iff]
  refine Iff.intro (fun ⟨h, _⟩ => h) (fun ⟨x, y, hx, hy, heq, hEq⟩ =>
    ⟨⟨x, y, hx, hy, heq, hEq⟩, heq ▸ isElement_orderedPair x y
      (isElement_of_mem_naturalNumbers hx) (isElement_of_mem_naturalNumbers hy)⟩)

theorem memRelPair_addRightMGraph (m : Class) (hm : m ∈ naturalNumbers) (x : Class) (hx : x ∈ naturalNumbers) :
    memRelPair (addRightMGraph m hm) x (addNat x m hx hm)
      (isElement_of_mem_naturalNumbers hx)
      (isElement_of_mem_naturalNumbers (addNat_mem x m hx hm)) := by
  rw [memRelPair]
  exact (mem_addRightMGraph_iff' m hm _).mpr
    ⟨x, addNat x m hx hm, hx, addNat_mem x m hx hm, rfl, rfl⟩

theorem isFunctionFromInto_addRightMGraph (m : Class) (hm : m ∈ naturalNumbers) :
    IsFunctionFromInto (addRightMGraph m hm) naturalNumbers naturalNumbers := by
  constructor
  · intro p hp
    rcases (mem_addRightMGraph_iff' m hm p).mp hp with ⟨x, y, hx, hy, rfl, _⟩
    refine ⟨x, y, isElement_of_mem_naturalNumbers hx, isElement_of_mem_naturalNumbers hy, rfl, hx, hy⟩
  · intro x hx
    refine ⟨addNat x m hx hm, addNat_mem x m hx hm, memRelPair_addRightMGraph m hm x hx, ?_⟩
    intro y' hy' hmem
    rw [memRelPair] at hmem
    obtain ⟨_, y₂, _, _, heq, hEq⟩ :=
      (mem_addRightMGraph_iff' m hm (orderedPair x y'
        (mem_implies_isElement x naturalNumbers hx) (mem_implies_isElement y' naturalNumbers hy'))).mp hmem
    have ⟨hxeq, hyeq⟩ :=
      orderedPair_eq_components (mem_implies_isElement x naturalNumbers hx)
        (mem_implies_isElement y' naturalNumbers hy') _ _ heq
    subst hxeq
    rw [← hyeq] at hEq
    exact hEq

theorem mulNat_eq_recIter_addRight (m n : Class) (hm : m ∈ naturalNumbers) (hn : n ∈ naturalNumbers) :
    mulNat m n hm hn =
      recIterAt naturalNumbers emptyClass (addRightMGraph m hm) isElement_naturalNumbers
        emptyClass_mem_naturalNumbers (isFunctionFromInto_addRightMGraph m hm) n hn := by
  refine natural_induction
    (P := fun k =>
      ∀ (hk : k ∈ naturalNumbers),
        mulNat m k hm hk =
          recIterAt naturalNumbers emptyClass (addRightMGraph m hm) isElement_naturalNumbers
            emptyClass_mem_naturalNumbers (isFunctionFromInto_addRightMGraph m hm) k hk)
    ?_ ?_ n hn hn
  · intro _
    rw [mulNat_zero, recIterAt_zero]
  · intro k hk ih _
    have hz := mulNat_mem m k hm hk
    have hstep :=
      recIterAt_succ naturalNumbers emptyClass (addRightMGraph m hm) isElement_naturalNumbers
        emptyClass_mem_naturalNumbers (isFunctionFromInto_addRightMGraph m hm) k hk
        (addNat (recIterAt naturalNumbers emptyClass (addRightMGraph m hm) isElement_naturalNumbers
            emptyClass_mem_naturalNumbers (isFunctionFromInto_addRightMGraph m hm) k hk) m
          (recIterAt_mem naturalNumbers emptyClass (addRightMGraph m hm) isElement_naturalNumbers
            emptyClass_mem_naturalNumbers (isFunctionFromInto_addRightMGraph m hm) k hk) hm)
        (addNat_mem (recIterAt naturalNumbers emptyClass (addRightMGraph m hm) isElement_naturalNumbers
            emptyClass_mem_naturalNumbers (isFunctionFromInto_addRightMGraph m hm) k hk) m
          (recIterAt_mem naturalNumbers emptyClass (addRightMGraph m hm) isElement_naturalNumbers
            emptyClass_mem_naturalNumbers (isFunctionFromInto_addRightMGraph m hm) k hk) hm)
        (memRelPair_addRightMGraph m hm
          (recIterAt naturalNumbers emptyClass (addRightMGraph m hm) isElement_naturalNumbers
            emptyClass_mem_naturalNumbers (isFunctionFromInto_addRightMGraph m hm) k hk)
          (recIterAt_mem naturalNumbers emptyClass (addRightMGraph m hm) isElement_naturalNumbers
            emptyClass_mem_naturalNumbers (isFunctionFromInto_addRightMGraph m hm) k hk))
    calc
      mulNat m (succMk k (isElement_of_mem_naturalNumbers hk)) hm (succMk_mem_naturalNumbers hk)
          = addNat (mulNat m k hm hk) m hz hm := mulNat_succ m k hm hk
      _ = addNat (recIterAt naturalNumbers emptyClass (addRightMGraph m hm) isElement_naturalNumbers
            emptyClass_mem_naturalNumbers (isFunctionFromInto_addRightMGraph m hm) k hk) m
          (recIterAt_mem naturalNumbers emptyClass (addRightMGraph m hm) isElement_naturalNumbers
            emptyClass_mem_naturalNumbers (isFunctionFromInto_addRightMGraph m hm) k hk) hm := by
        congr 1
        exact ih hk
      _ = recIterAt naturalNumbers emptyClass (addRightMGraph m hm) isElement_naturalNumbers
            emptyClass_mem_naturalNumbers (isFunctionFromInto_addRightMGraph m hm)
            (succMk k (isElement_of_mem_naturalNumbers hk)) (succMk_mem_naturalNumbers hk) := hstep.symm

end MkLib
