/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/fGyuQHp6jH92K2ESE9nY1
  Semantic parity note (2026-07-12): TeX $\restriction$ is domain restriction
  $R \cap (S \times Y)$ only. The square intersection $R \cap (Y \times Y)$ is
  the helper `relCapSquare` below; the manuscript writes that as intersection,
  never as $\restriction$.

  Coverage failed. The body sets the restriction equal to R intersect (S times Y) under subset
  hypotheses. relRestrict is the class of ordered pairs in R whose first component lies in S,
  for arbitrary classes. The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.CartesianProduct
import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Definitions.Relations.RelationFrom
import MkLib.MemImpliesIsElement
import MkLib.SetTheory.Axioms.SchemaOfClassComprehension
import MkLib.SetTheory.Theorems.OrderedPairCharacterization
import MkLib.SetTheory.Theorems.OrderedPairIsElement

namespace MkLib

/-! ### Domain restriction $R \restriction_S := R \cap (S \times Y)$ -/

def relRestrictFormulaFor (f S : Class) (v : Fin 1 → Class) : Prop :=
  ∃ x y, ∃ (hx : IsElement x) (hy : IsElement y),
    v 0 = orderedPair x y hx hy ∧ orderedPair x y hx hy ∈ f ∧ x ∈ S

theorem relRestrictFormulaFor_iff (f S p : Class) :
    relRestrictFormulaFor f S (Fin.cases p Fin.elim0) ↔
      ∃ x y, ∃ (hx : IsElement x) (hy : IsElement y),
        p = orderedPair x y hx hy ∧ orderedPair x y hx hy ∈ f ∧ x ∈ S := by
  simp [relRestrictFormulaFor]

/-- Domain restriction: $R \restriction_S := R \cap (S \times \mathcal{U})$. -/
noncomputable def relRestrict (f S : Class) : Class :=
  Classical.choose
    (schemaOfClassComprehension (n := 0) (relRestrictFormulaFor f S) Fin.elim0)

theorem mem_relRestrict_iff (f S p : Class) :
    p ∈ relRestrict f S ↔ relRestrictFormulaFor f S (Fin.cases p Fin.elim0) ∧ IsElement p :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0) (relRestrictFormulaFor f S) Fin.elim0) p

theorem mem_relRestrict_iff' (f S : Class) {x y : Class} (hx : IsElement x) (hy : IsElement y) :
    orderedPair x y hx hy ∈ relRestrict f S ↔ orderedPair x y hx hy ∈ f ∧ x ∈ S := by
  rw [mem_relRestrict_iff, relRestrictFormulaFor_iff]
  refine Iff.intro (fun h => ?_) (fun h => ?_)
  · obtain ⟨x', y', hx', hy', heq, hmem, hS⟩ := h.1
    obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hx hy hx' hy').mp heq
    exact ⟨hmem, hS⟩
  · exact ⟨⟨_, _, _, _, rfl, h.1, h.2⟩, isElement_orderedPair _ _ _ _⟩

/-! ### Square intersection $R \cap (Y \times Y)$ (not written with $\restriction$) -/

def relCapSquareFormula (R Y : Class) (v : Fin 1 → Class) : Prop :=
  ∃ x y, ∃ (hx : IsElement x) (hy : IsElement y),
    v 0 = orderedPair x y hx hy ∧ orderedPair x y hx hy ∈ R ∧ x ∈ Y ∧ y ∈ Y

theorem relCapSquareFormula_iff (R Y p : Class) :
    relCapSquareFormula R Y (Fin.cases p Fin.elim0) ↔
      ∃ x y, ∃ (hx : IsElement x) (hy : IsElement y),
        p = orderedPair x y hx hy ∧ orderedPair x y hx hy ∈ R ∧ x ∈ Y ∧ y ∈ Y := by
  simp [relCapSquareFormula]

/-- Class-level $R \cap (Y \times Y)$. Manuscript notation is intersection, not $\restriction$. -/
noncomputable def relCapSquare (R Y : Class) : Class :=
  Classical.choose
    (schemaOfClassComprehension (n := 0) (relCapSquareFormula R Y) Fin.elim0)

theorem mem_relCapSquare_iff (R Y p : Class) :
    p ∈ relCapSquare R Y ↔
      relCapSquareFormula R Y (Fin.cases p Fin.elim0) ∧ IsElement p :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0) (relCapSquareFormula R Y) Fin.elim0) p

theorem mem_relCapSquare_iff' (R Y : Class) {x y : Class} (hx : IsElement x) (hy : IsElement y) :
    orderedPair x y hx hy ∈ relCapSquare R Y ↔
      orderedPair x y hx hy ∈ R ∧ x ∈ Y ∧ y ∈ Y := by
  rw [mem_relCapSquare_iff, relCapSquareFormula_iff]
  refine Iff.intro (fun h => ?_) (fun h => ?_)
  · obtain ⟨x', y', hx', hy', heq, hmem, hxY, hyY⟩ := h.1
    obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hx hy hx' hy').mp heq
    exact ⟨hmem, hxY, hyY⟩
  · exact ⟨⟨_, _, _, _, rfl, h.1, h.2.1, h.2.2⟩, isElement_orderedPair _ _ _ _⟩

theorem isRelationFrom_relCapSquare {R Y : Class} :
    IsRelationFrom (relCapSquare R Y) Y Y := by
  intro p hp
  rcases (mem_relCapSquare_iff R Y p).mp hp with ⟨hform, _⟩
  rcases hform with ⟨x, y, hx, hy, rfl, _, hxY, hyY⟩
  exact (mem_cartesianProduct_iff' Y Y (orderedPair x y hx hy)).mpr
    ⟨x, y, hx, hy, rfl, hxY, hyY⟩

end MkLib
