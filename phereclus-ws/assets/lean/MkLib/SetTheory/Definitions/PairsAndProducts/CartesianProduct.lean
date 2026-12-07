/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/fB-BZPCGuKdkSY--D7UdN

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Theorems.OrderedPairIsElement
import MkLib.SetTheory.Axioms.SchemaOfClassComprehension

namespace MkLib

def cartesianProductFormula (X Y : Class) (v : Fin 1 → Class) : Prop :=
  ∃ x y, ∃ (hx : IsElement x) (hy : IsElement y),
    v 0 = orderedPair x y hx hy ∧ x ∈ X ∧ y ∈ Y

theorem cartesianProductFormula_iff (X Y p : Class) :
    cartesianProductFormula X Y (Fin.cases p Fin.elim0) ↔
      ∃ x y, ∃ (hx : IsElement x) (hy : IsElement y),
        p = orderedPair x y hx hy ∧ x ∈ X ∧ y ∈ Y := by
  simp [cartesianProductFormula]

/--
  Cartesian product: comprehension for
  $\psi(p) := \exists x\, \exists y\,(p = \tuple{x,y} \land x \in X \land y \in Y)$ with $n = 0$.

  Matches $X \times Y := \class{\tuple{x,y} : x \in X \land y \in Y}$ in `the theory-node`.
-/
noncomputable def cartesianProduct (X Y : Class) : Class :=
  Classical.choose
    (schemaOfClassComprehension (n := 0) (cartesianProductFormula X Y) Fin.elim0)

theorem mem_cartesianProduct_iff (X Y p : Class) :
    p ∈ cartesianProduct X Y ↔
      cartesianProductFormula X Y (Fin.cases p Fin.elim0) ∧ IsElement p :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0) (cartesianProductFormula X Y) Fin.elim0) p

theorem mem_cartesianProduct_iff' (X Y p : Class) :
    p ∈ cartesianProduct X Y ↔
      ∃ x y, ∃ (hx : IsElement x) (hy : IsElement y),
        p = orderedPair x y hx hy ∧ x ∈ X ∧ y ∈ Y := by
  rw [mem_cartesianProduct_iff, cartesianProductFormula_iff]
  refine Iff.intro (fun h => h.1) (fun h => ⟨h, ?_⟩)
  obtain ⟨x, y, hx, hy, rfl, _, _⟩ := h
  exact isElement_orderedPair x y hx hy

end MkLib

notation:50 X " × " Y => MkLib.cartesianProduct X Y
