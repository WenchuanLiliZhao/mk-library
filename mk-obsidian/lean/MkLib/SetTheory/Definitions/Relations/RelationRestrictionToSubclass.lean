/-
  mklib:link node=wiki-nodes/set-theory/relation.md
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

/-- Domain restriction: $R \restriction_S := R \cap (S \times \mathbf{U})$. -/
noncomputable def relRestrict (f : Class) (_hf : ∃ X Y, IsRelationFrom f X Y) (S : Class) : Class :=
  Classical.choose
    (schemaOfClassComprehension (n := 0) (relRestrictFormulaFor f S) Fin.elim0)

theorem mem_relRestrict_iff (f : Class) (hf : ∃ X Y, IsRelationFrom f X Y) (S p : Class) :
    p ∈ relRestrict f hf S ↔ relRestrictFormulaFor f S (Fin.cases p Fin.elim0) ∧ IsElement p :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0) (relRestrictFormulaFor f S) Fin.elim0) p

theorem mem_relRestrict_iff' (f : Class) (hf : ∃ X Y, IsRelationFrom f X Y) (S : Class)
    {x y : Class} (hx : IsElement x) (hy : IsElement y) :
    orderedPair x y hx hy ∈ relRestrict f hf S ↔ orderedPair x y hx hy ∈ f ∧ x ∈ S := by
  rw [mem_relRestrict_iff, relRestrictFormulaFor_iff]
  refine Iff.intro (fun h => ?_) (fun h => ?_)
  · obtain ⟨x', y', hx', hy', heq, hmem, hS⟩ := h.1
    obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hx hy hx' hy').mp heq
    exact ⟨hmem, hS⟩
  · exact ⟨⟨_, _, _, _, rfl, h.1, h.2⟩, isElement_orderedPair _ _ _ _⟩

end MkLib
