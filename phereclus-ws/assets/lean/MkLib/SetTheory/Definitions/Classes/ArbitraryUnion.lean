/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/R3BAvLKYucuNUYr-hbqSV

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.MemImpliesIsElement
import MkLib.SetTheory.Axioms.SchemaOfClassComprehension

namespace MkLib

def arbitraryUnionFormula (φ : Class → Prop) (E : Class → Class) (v : Fin 1 → Class) : Prop :=
  ∃ X, φ X ∧ v 0 ∈ E X

theorem arbitraryUnionFormula_iff (φ : Class → Prop) (E : Class → Class) (x : Class) :
    arbitraryUnionFormula φ E (Fin.cases x Fin.elim0) ↔ ∃ X, φ X ∧ x ∈ E X := by
  simp [arbitraryUnionFormula]

/--
  Union of an arbitrary family: comprehension for $\psi(x) := \exists X\,(\phi(X) \land x \in E(X))$
  with $n = 0$.

  Matches $\bigcup_{\phi(X)} E(X) := \class{x : \exists X\,(\phi(X) \land x \in E(X))}$
  in its theory-node.
-/
noncomputable def arbitraryUnion (φ : Class → Prop) (E : Class → Class) : Class :=
  Classical.choose (schemaOfClassComprehension (n := 0) (arbitraryUnionFormula φ E) Fin.elim0)

theorem mem_arbitraryUnion_iff (φ : Class → Prop) (E : Class → Class) (x : Class) :
    x ∈ arbitraryUnion φ E ↔ arbitraryUnionFormula φ E (Fin.cases x Fin.elim0) ∧ IsElement x :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0) (arbitraryUnionFormula φ E) Fin.elim0) x

/-- Membership in an arbitrary union, with the redundant `IsElement` guard discharged:
    any witness `x ∈ E X` already forces `IsElement x` (`mem_implies_isElement`). -/
theorem mem_arbitraryUnion_iff' (φ : Class → Prop) (E : Class → Class) (x : Class) :
    x ∈ arbitraryUnion φ E ↔ ∃ X, φ X ∧ x ∈ E X := by
  rw [mem_arbitraryUnion_iff, arbitraryUnionFormula_iff]
  refine Iff.intro (fun h => h.1) (fun h => ⟨h, ?_⟩)
  obtain ⟨X, _, hxE⟩ := h
  exact mem_implies_isElement x (E X) hxE

end MkLib
