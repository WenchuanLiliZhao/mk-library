/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/R3BAvLKYucuNUYr-hbqSV

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.MemImpliesIsElement
import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Axioms.SchemaOfClassComprehension

namespace MkLib

def arbitraryInterFormula (φ : Class → Prop) (E : Class → Class) (v : Fin 1 → Class) : Prop :=
  ∀ X, φ X → v 0 ∈ E X

theorem arbitraryInterFormula_iff (φ : Class → Prop) (E : Class → Class) (x : Class) :
    arbitraryInterFormula φ E (Fin.cases x Fin.elim0) ↔ ∀ X, φ X → x ∈ E X := by
  simp [arbitraryInterFormula]

/--
  Intersection of an arbitrary family: comprehension for
  $\psi(x) := \forall X\,(\phi(X) \implies x \in E(X))$ with $n = 0$.

  Matches $\bigcap_{\phi(X)} E(X) := \class{x : \forall X\,(\phi(X) \implies x \in E(X))}$
  in its theory-node.
-/
noncomputable def arbitraryInter (φ : Class → Prop) (E : Class → Class) : Class :=
  Classical.choose (schemaOfClassComprehension (n := 0) (arbitraryInterFormula φ E) Fin.elim0)

theorem mem_arbitraryInter_iff (φ : Class → Prop) (E : Class → Class) (x : Class) :
    x ∈ arbitraryInter φ E ↔ arbitraryInterFormula φ E (Fin.cases x Fin.elim0) ∧ IsElement x :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0) (arbitraryInterFormula φ E) Fin.elim0) x

/-- Unlike the union, the `IsElement` guard here is not redundant: when no `X` satisfies
    `φ`, the defining formula is vacuously true for every `x`, so the guard is what keeps
    the intersection of an empty family equal to `𝒰` rather than everything whatsoever. -/
theorem mem_arbitraryInter_iff' (φ : Class → Prop) (E : Class → Class) (x : Class) :
    x ∈ arbitraryInter φ E ↔ (∀ X, φ X → x ∈ E X) ∧ IsElement x := by
  rw [mem_arbitraryInter_iff, arbitraryInterFormula_iff]

/-- Binary intersection $X \cap Y := \bigcap \class{X, Y}$. -/
noncomputable def binaryIntersection (X Y : Class) : Class :=
  arbitraryInter (fun Z => Z ∈ pairClass X Y) id

theorem mem_binaryIntersection_iff (X Y x : Class) (hX : IsElement X) (hY : IsElement Y) :
    x ∈ binaryIntersection X Y ↔ x ∈ X ∧ x ∈ Y := by
  simp only [binaryIntersection, mem_arbitraryInter_iff', arbitraryInterFormula_iff]
  constructor
  · intro ⟨h, _⟩
    have hX' : X ∈ pairClass X Y := mem_pairClass_left X Y hX
    have hY' : Y ∈ pairClass X Y := mem_pairClass_right X Y hY
    exact ⟨h X hX', h Y hY'⟩
  · intro ⟨hxX, hxY⟩
    refine ⟨fun Z hZ => ?_, mem_implies_isElement x X hxX⟩
    rcases (mem_pairClass_iff' X Y Z).mp hZ with ⟨hZeq, _⟩
    cases hZeq with
    | inl heq => rw [heq]; exact hxX
    | inr heq => rw [heq]; exact hxY

end MkLib
