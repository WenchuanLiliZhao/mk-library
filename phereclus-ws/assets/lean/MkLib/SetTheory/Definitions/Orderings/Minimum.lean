/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/dWVShdMYHUuskxJ5PbuQb

  Coverage failed. The body assumes the relation is an ordering on the class. minimumClass and
  mem_minimumClass_iff' state the class for arbitrary classes. The coverage review is stale: the
  statement changed since the review.
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.MemImpliesIsElement
import MkLib.SetTheory.Axioms.SchemaOfClassComprehension

namespace MkLib

def minimumClassFormulaFor (R X : Class) (v : Fin 1 → Class) : Prop :=
  v 0 ∈ X ∧
    ∀ y, y ∈ X →
      ∀ (hx : IsElement (v 0)) (hy : IsElement y),
        orderedPair y (v 0) hy hx ∈ R → y = v 0

theorem minimumClassFormulaFor_iff (R X x : Class) :
    minimumClassFormulaFor R X (Fin.cases x Fin.elim0) ↔
      x ∈ X ∧
        ∀ y, y ∈ X →
          ∀ (hx : IsElement x) (hy : IsElement y),
            orderedPair y x hy hx ∈ R → y = x := by
  simp [minimumClassFormulaFor]

noncomputable def minimumClass (R X : Class) : Class :=
  Classical.choose
    (schemaOfClassComprehension (n := 0) (minimumClassFormulaFor R X) Fin.elim0)

theorem mem_minimumClass_iff (R X x : Class) :
    x ∈ minimumClass R X ↔ minimumClassFormulaFor R X (Fin.cases x Fin.elim0) ∧ IsElement x :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0) (minimumClassFormulaFor R X) Fin.elim0) x

theorem mem_minimumClass_iff' (R X x : Class) :
    x ∈ minimumClass R X ↔
      x ∈ X ∧
        ∀ y, y ∈ X →
          ∀ (hx : IsElement x) (hy : IsElement y),
            orderedPair y x hy hx ∈ R → y = x := by
  rw [mem_minimumClass_iff, minimumClassFormulaFor_iff]
  refine Iff.intro (fun h => h.1) (fun h => ⟨h, mem_implies_isElement x X h.1⟩)

end MkLib

