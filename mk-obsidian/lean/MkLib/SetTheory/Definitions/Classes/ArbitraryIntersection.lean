/-
  mklib:link node=wiki-nodes/set-theory/intersection.md
-/

import MkLib.MemImpliesIsElement
import MkLib.SetTheory.Axioms.SchemaOfClassComprehension

namespace MkLib

def arbitraryInterFormula (φ : Class → Prop) (E : Class → Class) (v : Fin 1 → Class) : Prop :=
  ∀ X, φ X → v 0 ∈ E X

theorem arbitraryInterFormula_iff (φ : Class → Prop) (E : Class → Class) (x : Class) :
    arbitraryInterFormula φ E (Fin.cases x Fin.elim0) ↔ ∀ X, φ X → x ∈ E X := by
  simp [arbitraryInterFormula]

/--
  Intersection of the classes $E(X)$ for which $\phi(X)$ holds: comprehension for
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

end MkLib
