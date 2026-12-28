/-
  mklib:link node=wiki-nodes/set-theory/initial-segment.md
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Definitions.Relations.RelationFrom
import MkLib.MemImpliesIsElement
import MkLib.SetTheory.Axioms.SchemaOfClassComprehension

namespace MkLib

def initialSegmentFormulaFor (R X a : Class) (ha : IsElement a) (v : Fin 1 → Class) : Prop :=
  v 0 ∈ X ∧ ∃ hx : IsElement (v 0), orderedPair (v 0) a hx ha ∈ R

theorem initialSegmentFormulaFor_iff (R X a : Class) (ha : IsElement a) (x : Class) :
    initialSegmentFormulaFor R X a ha (Fin.cases x Fin.elim0) ↔
      x ∈ X ∧ ∃ hx : IsElement x, orderedPair x a hx ha ∈ R := by
  simp [initialSegmentFormulaFor]

noncomputable def initialSegment (R X a : Class) (_hR : IsRelationFrom R X X)
    (ha : IsElement a) : Class :=
  Classical.choose
    (schemaOfClassComprehension (n := 0) (initialSegmentFormulaFor R X a ha) Fin.elim0)

theorem mem_initialSegment_iff (R X a : Class) (hR : IsRelationFrom R X X)
    (ha : IsElement a) (x : Class) :
    x ∈ initialSegment R X a hR ha ↔
      initialSegmentFormulaFor R X a ha (Fin.cases x Fin.elim0) ∧ IsElement x :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0) (initialSegmentFormulaFor R X a ha) Fin.elim0) x

theorem mem_initialSegment_iff' (R X a : Class) (hR : IsRelationFrom R X X)
    (ha : IsElement a) {x : Class} (hxX : x ∈ X) :
    x ∈ initialSegment R X a hR ha ↔
      orderedPair x a (mem_implies_isElement x X hxX) ha ∈ R := by
  rw [mem_initialSegment_iff, initialSegmentFormulaFor_iff]
  refine Iff.intro (fun h => ?_) (fun h => ?_)
  · obtain ⟨_, hxa⟩ := h.1.2
    exact hxa
  · exact ⟨⟨hxX, mem_implies_isElement x X hxX, h⟩, mem_implies_isElement x X hxX⟩

end MkLib
