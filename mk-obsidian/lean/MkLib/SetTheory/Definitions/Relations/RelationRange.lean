/-
  mklib:link node=wiki-nodes/set-theory/relation.md
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Definitions.Relations.RelationFrom
import MkLib.MemImpliesIsElement
import MkLib.SetTheory.Axioms.SchemaOfClassComprehension

namespace MkLib

def rangeFormulaFor (R : Class) (v : Fin 1 → Class) : Prop :=
  ∃ x, ∃ (hx : IsElement x) (hy : IsElement (v 0)),
    orderedPair x (v 0) hx hy ∈ R

theorem rangeFormulaFor_iff (R y : Class) :
    rangeFormulaFor R (Fin.cases y Fin.elim0) ↔
      ∃ x, ∃ (hx : IsElement x) (hy : IsElement y), orderedPair x y hx hy ∈ R := by
  simp [rangeFormulaFor, Fin.cases]

/--
  Range: comprehension for $\psi(y) := \exists x\,(\tuple{x,y} \in R)$.

  Matches $\ran(R) := \class{y : \exists x\,(\tuple{x,y} \in R)}$ in `the theory-node`.
-/
noncomputable def relationRange (R : Class) (_hR : ∃ X Y, IsRelationFrom R X Y) : Class :=
  Classical.choose (schemaOfClassComprehension (n := 0) (rangeFormulaFor R) Fin.elim0)

theorem mem_relationRange_iff (R : Class) (hR : ∃ X Y, IsRelationFrom R X Y) (y : Class) :
    y ∈ relationRange R hR ↔ rangeFormulaFor R (Fin.cases y Fin.elim0) ∧ IsElement y :=
  Classical.choose_spec (schemaOfClassComprehension (n := 0) (rangeFormulaFor R) Fin.elim0) y

theorem mem_relationRange_iff' (R : Class) (hR : ∃ X Y, IsRelationFrom R X Y) (y : Class) :
    y ∈ relationRange R hR ↔ ∃ x, ∃ (hx : IsElement x) (hy : IsElement y), orderedPair x y hx hy ∈ R := by
  rw [mem_relationRange_iff, rangeFormulaFor_iff]
  refine Iff.intro (fun h => h.1) (fun h => ⟨h, ?_⟩)
  obtain ⟨_, _, hy, _⟩ := h
  exact hy

end MkLib
