/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/Wh-aeAba-ybaLptPccCeG

  Coverage failed. The inference that the empty class belongs to the natural numbers omits the
  elementhood side condition required for membership in the arbitrary intersection. The body sets
  0 equal to the empty class. The linked module defines no zero constant. The body claims that
  the natural numbers are a subclass of every inductive element. No declaration in the module
  states that subset. The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Classes.EmptyClass
import MkLib.SetTheory.Definitions.Classes.ArbitraryIntersection
import MkLib.SetTheory.Definitions.Classes.InductiveClass
import MkLib.SetTheory.Axioms.Infinity
import MkLib.SetTheory.Axioms.SchemaOfClassComprehension
import MkLib.SetTheory.Definitions.Recursion.SuccessorFunction
import MkLib.SetTheory.Theorems.SubsetOfElement

namespace MkLib

/--
  Von Neumann natural numbers: $\mathbb{N} := \bigcap_{I(X)} X$, the intersection of all inductive classes.

  Matches Definition ``natural numbers'' in `the theory-node`.
-/
noncomputable def naturalNumbers : Class :=
  arbitraryInter IsInductiveClass id

theorem mem_naturalNumbers_iff (n : Class) :
    n ∈ naturalNumbers ↔ (∀ X, IsInductiveClass X → n ∈ X) ∧ IsElement n :=
  mem_arbitraryInter_iff' IsInductiveClass id n

theorem isElement_emptyClass : IsElement ∅ := by
  obtain ⟨I, hI, hempty, _⟩ := infinity
  exact mem_implies_isElement ∅ I hempty

theorem isElement_of_mem_naturalNumbers {n : Class} (hn : n ∈ naturalNumbers) : IsElement n :=
  (mem_naturalNumbers_iff n).mp hn |>.2

theorem emptyClass_mem_naturalNumbers : ∅ ∈ naturalNumbers := by
  rw [mem_naturalNumbers_iff]
  exact ⟨fun X hX => hX.1, isElement_emptyClass⟩

theorem succMk_mem_naturalNumbers {n : Class} (hn : n ∈ naturalNumbers) :
    succMk n (isElement_of_mem_naturalNumbers hn) ∈ naturalNumbers := by
  rw [mem_naturalNumbers_iff]
  refine ⟨fun X hX => ?_, isElement_succMk n (isElement_of_mem_naturalNumbers hn)⟩
  have hnX : n ∈ X := (mem_naturalNumbers_iff n).mp hn |>.1 X hX
  exact hX.2 n hnX

theorem isElement_naturalNumbers : IsElement naturalNumbers := by
  obtain ⟨I, hI, hempty, hsucc⟩ := infinity
  have hInd : IsInductiveClass I := ⟨hempty, hsucc⟩
  exact subset_of_element hI (fun n hn => (mem_naturalNumbers_iff n).mp hn |>.1 I hInd)

def natSatClassFormula (P : Class → Prop) (v : Fin 1 → Class) : Prop :=
  v 0 ∈ naturalNumbers ∧ P (v 0)

noncomputable def natSatClass (P : Class → Prop) : Class :=
  Classical.choose (schemaOfClassComprehension (n := 0) (natSatClassFormula P) Fin.elim0)

theorem mem_natSatClass_iff (P : Class → Prop) (x : Class) :
    x ∈ natSatClass P ↔ natSatClassFormula P (Fin.cases x Fin.elim0) ∧ IsElement x := by
  simpa [natSatClass, natSatClassFormula, Fin.cases] using
    Classical.choose_spec (schemaOfClassComprehension (n := 0) (natSatClassFormula P) Fin.elim0) x

theorem mem_natSatClass_iff' (P : Class → Prop) (x : Class) :
    x ∈ natSatClass P ↔ IsElement x ∧ x ∈ naturalNumbers ∧ P x := by
  rw [mem_natSatClass_iff, natSatClassFormula]
  constructor
  · intro ⟨⟨hn, hp⟩, hx⟩
    exact ⟨hx, hn, hp⟩
  · intro ⟨hx, hn, hp⟩
    exact ⟨⟨hn, hp⟩, hx⟩

theorem isInductiveClass_natSatClass {P : Class → Prop} (h0 : P ∅)
    (hs : ∀ n (hn : n ∈ naturalNumbers), P n → P (succMk n (isElement_of_mem_naturalNumbers hn))) :
    IsInductiveClass (natSatClass P) := by
  constructor
  · rw [mem_natSatClass_iff']
    exact ⟨isElement_emptyClass, emptyClass_mem_naturalNumbers, h0⟩
  · intro x hx
    rw [mem_natSatClass_iff'] at hx
    obtain ⟨_, hxN, hxP⟩ := hx
    rw [mem_natSatClass_iff']
    refine ⟨isElement_succMk x (isElement_of_mem_naturalNumbers hxN),
      succMk_mem_naturalNumbers hxN, hs x hxN hxP⟩

/-- Mathematical induction on $\mathbb{N}$ (second-order schema in Lean). -/
theorem natural_induction {P : Class → Prop} (h0 : P ∅)
    (hs : ∀ n (hn : n ∈ naturalNumbers), P n → P (succMk n (isElement_of_mem_naturalNumbers hn))) :
    ∀ n (_ : n ∈ naturalNumbers), P n := by
  intro n hn
  have hInd : IsInductiveClass (natSatClass P) :=
    isInductiveClass_natSatClass h0 hs
  have hnin : n ∈ natSatClass P :=
    (mem_naturalNumbers_iff n).mp hn |>.1 (natSatClass P) hInd
  exact (mem_natSatClass_iff' P n).mp hnin |>.2.2

end MkLib

notation "ℕ" => MkLib.naturalNumbers
