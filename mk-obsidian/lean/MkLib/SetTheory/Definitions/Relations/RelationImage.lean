/-
  mklib:link node=wiki-nodes/set-theory/relation.md
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Definitions.Relations.RelationFrom
import MkLib.MemImpliesIsElement
import MkLib.SetTheory.Axioms.SchemaOfClassComprehension

namespace MkLib

def relationImageFormulaFor (f A : Class) (v : Fin 1 → Class) : Prop :=
  ∃ x, ∃ (hx : IsElement x) (hy : IsElement (v 0)),
    x ∈ A ∧ orderedPair x (v 0) hx hy ∈ f

theorem relationImageFormulaFor_iff (f A y : Class) :
    relationImageFormulaFor f A (Fin.cases y Fin.elim0) ↔
      ∃ x, ∃ (hx : IsElement x) (hy : IsElement y), x ∈ A ∧ orderedPair x y hx hy ∈ f := by
  simp [relationImageFormulaFor]

/--
  Image of `A` under a relation `R` between `X` and `Y`:
  comprehension for $\psi(y) := \exists x\,(x \in A \land xRy)$.
  The hypothesis is not used by the class-builder; it records that `R` is a relation.

  Matches $R[A] := \class{y : \exists x\,(x \in A \land xRy)}$ in its theory-node.
-/
noncomputable def relationImage (R X Y : Class) (_hR : IsRelationFrom R X Y) (A : Class) : Class :=
  Classical.choose
    (schemaOfClassComprehension (n := 0) (relationImageFormulaFor R A) Fin.elim0)

theorem mem_relationImage_iff (R X Y : Class) (hR : IsRelationFrom R X Y) (A y : Class) :
    y ∈ relationImage R X Y hR A ↔
      relationImageFormulaFor R A (Fin.cases y Fin.elim0) ∧ IsElement y :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0) (relationImageFormulaFor R A) Fin.elim0) y

theorem mem_relationImage_iff' (R X Y : Class) (hR : IsRelationFrom R X Y) (A y : Class) :
    y ∈ relationImage R X Y hR A ↔
      ∃ x, ∃ (hx : IsElement x) (hy : IsElement y), x ∈ A ∧ orderedPair x y hx hy ∈ R := by
  rw [mem_relationImage_iff, relationImageFormulaFor_iff]
  refine Iff.intro (fun h => h.1) (fun h => ⟨h, ?_⟩)
  obtain ⟨_, _, hy, _, _⟩ := h
  exact hy

end MkLib
