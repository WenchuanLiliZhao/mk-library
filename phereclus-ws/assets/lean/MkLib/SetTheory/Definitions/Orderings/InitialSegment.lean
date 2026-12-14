/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/78FO_TCvU9enIL3XMfjd4

  Coverage failed. The body defines the segment only when the relation is a strict well-ordering
  and the element lies in X. initialSegment is the comprehension class for arbitrary classes.
  The body states a biconditional for a proper initial segment. No main declaration of
  InitialSegment.lean states that biconditional. The coverage review is stale: the statement
  changed since the review.
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.MemImpliesIsElement
import MkLib.SetTheory.Axioms.SchemaOfClassComprehension
import MkLib.SetTheory.Theorems.OrderedPairIsElement

namespace MkLib

def initialSegmentFormulaFor (prec X a : Class) (v : Fin 1 → Class) : Prop :=
  v 0 ∈ X ∧
    ∃ (hx : IsElement (v 0)) (ha : IsElement a),
      orderedPair (v 0) a hx ha ∈ prec

theorem initialSegmentFormulaFor_iff (prec X a x : Class) :
    initialSegmentFormulaFor prec X a (Fin.cases x Fin.elim0) ↔
      x ∈ X ∧
        ∃ (hx : IsElement x) (ha : IsElement a), orderedPair x a hx ha ∈ prec := by
  simp [initialSegmentFormulaFor]

noncomputable def initialSegment (prec X a : Class) : Class :=
  Classical.choose
    (schemaOfClassComprehension (n := 0) (initialSegmentFormulaFor prec X a) Fin.elim0)

theorem mem_initialSegment_iff (prec X a x : Class) :
    x ∈ initialSegment prec X a ↔
      initialSegmentFormulaFor prec X a (Fin.cases x Fin.elim0) ∧ IsElement x :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0) (initialSegmentFormulaFor prec X a) Fin.elim0) x

theorem mem_initialSegment_iff' (prec X a : Class) {x : Class} (hxX : x ∈ X) :
    x ∈ initialSegment prec X a ↔
      ∃ (hx : IsElement x) (ha : IsElement a), orderedPair x a hx ha ∈ prec := by
  rw [mem_initialSegment_iff, initialSegmentFormulaFor_iff]
  refine Iff.intro (fun h => ?_) (fun h => ?_)
  · exact h.1.2
  · exact ⟨⟨hxX, h⟩, mem_implies_isElement x X hxX⟩

end MkLib

