/-
  mklib:link node=wiki-nodes/set-theory/induced-relation.md
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.MemImpliesIsElement
import MkLib.SetTheory.Axioms.SchemaOfClassComprehension
import MkLib.SetTheory.Theorems.OrderedPairIsElement
import MkLib.SetTheory.Theorems.OrderedPairCharacterization

namespace MkLib

def relationInducedByFormulaFor (R X : Class) (v : Fin 1 → Class) : Prop :=
  ∃ x y, ∃ (hx : IsElement x) (hy : IsElement y),
    v 0 = orderedPair x y hx hy ∧ x ∈ X ∧ y ∈ X ∧
      (orderedPair x y hx hy ∈ R ∨ x = y)

theorem relationInducedByFormulaFor_iff (R X p : Class) :
    relationInducedByFormulaFor R X (Fin.cases p Fin.elim0) ↔
      ∃ x y, ∃ (hx : IsElement x) (hy : IsElement y),
        p = orderedPair x y hx hy ∧ x ∈ X ∧ y ∈ X ∧
          (orderedPair x y hx hy ∈ R ∨ x = y) := by
  simp [relationInducedByFormulaFor]

noncomputable def relationInducedBy (R X : Class) : Class :=
  Classical.choose
    (schemaOfClassComprehension (n := 0) (relationInducedByFormulaFor R X) Fin.elim0)

theorem mem_relationInducedBy_iff (R X p : Class) :
    p ∈ relationInducedBy R X ↔
      relationInducedByFormulaFor R X (Fin.cases p Fin.elim0) ∧ IsElement p :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0) (relationInducedByFormulaFor R X) Fin.elim0) p

theorem mem_relationInducedBy_iff' (R X : Class) {x y : Class} (hxX : x ∈ X) (hyX : y ∈ X) :
    orderedPair x y (mem_implies_isElement x X hxX) (mem_implies_isElement y X hyX) ∈
        relationInducedBy R X ↔
      orderedPair x y (mem_implies_isElement x X hxX) (mem_implies_isElement y X hyX) ∈ R ∨
        x = y := by
  have hx := mem_implies_isElement x X hxX
  have hy := mem_implies_isElement y X hyX
  rw [mem_relationInducedBy_iff, relationInducedByFormulaFor_iff]
  refine Iff.intro (fun h => ?_) (fun h => ?_)
  · obtain ⟨x', y', hx', hy', heq, _, _, hor⟩ := h.1
    obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hx hy hx' hy').mp heq
    exact hor
  · exact ⟨⟨x, y, hx, hy, rfl, hxX, hyX, h⟩, isElement_orderedPair x y hx hy⟩

end MkLib
