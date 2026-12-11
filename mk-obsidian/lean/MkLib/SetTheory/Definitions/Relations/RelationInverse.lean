/-
  mklib:link node=wiki-nodes/set-theory/relation.md
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Definitions.Relations.RelationFrom
import MkLib.SetTheory.Axioms.SchemaOfClassComprehension
import MkLib.SetTheory.Theorems.OrderedPairIsElement
import MkLib.SetTheory.Theorems.OrderedPairCharacterization

namespace MkLib

def relationInverseFormulaFor (R : Class) (v : Fin 1 → Class) : Prop :=
  ∃ x y, ∃ (hx : IsElement x) (hy : IsElement y),
    v 0 = orderedPair y x hy hx ∧ orderedPair x y hx hy ∈ R

theorem relationInverseFormulaFor_iff (R p : Class) :
    relationInverseFormulaFor R (Fin.cases p Fin.elim0) ↔
      ∃ x y, ∃ (hx : IsElement x) (hy : IsElement y),
        p = orderedPair y x hy hx ∧ orderedPair x y hx hy ∈ R := by
  simp [relationInverseFormulaFor, Fin.cases]

/--
  Inverse of a relation between `X` and `Y`: comprehension for
  $\psi(p) := \exists x\,\exists y\,(p = \tuple{y,x} \land \tuple{x,y} \in R)$.
  The hypothesis is not used by the class-builder; it records that `R` is a relation.

  Matches $R^{-1} := \class{\tuple{y, x} : xRy}$, for $R$ a relation between $X$ and $Y$,
  in its theory-node.
-/
noncomputable def relationInverse (R X Y : Class) (_hR : IsRelationFrom R X Y) : Class :=
  Classical.choose (schemaOfClassComprehension (n := 0) (relationInverseFormulaFor R) Fin.elim0)

theorem mem_relationInverse_iff (R X Y : Class) (hR : IsRelationFrom R X Y) (p : Class) :
    p ∈ relationInverse R X Y hR ↔
      relationInverseFormulaFor R (Fin.cases p Fin.elim0) ∧ IsElement p :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0) (relationInverseFormulaFor R) Fin.elim0) p

theorem mem_relationInverse_iff' (R X Y : Class) (hR : IsRelationFrom R X Y) (p : Class) :
    p ∈ relationInverse R X Y hR ↔
      ∃ x y, ∃ (hx : IsElement x) (hy : IsElement y),
        p = orderedPair y x hy hx ∧ orderedPair x y hx hy ∈ R := by
  rw [mem_relationInverse_iff, relationInverseFormulaFor_iff]
  refine Iff.intro (fun h => h.1) (fun h => ⟨h, ?_⟩)
  obtain ⟨_, _, _, _, rfl, _⟩ := h
  exact isElement_orderedPair _ _ _ _

/-- Membership in an inverse relation, stated directly on ordered pairs: `⟨a,b⟩ ∈ R⁻¹` iff
    `⟨b,a⟩ ∈ R`. This is the form used when reasoning about `IsFunction (relationInverse R X Y hR)`. -/
theorem mem_relationInverse_iff'' (R X Y : Class) (hR : IsRelationFrom R X Y)
    {a b : Class} (ha : IsElement a) (hb : IsElement b) :
    orderedPair a b ha hb ∈ relationInverse R X Y hR ↔ orderedPair b a hb ha ∈ R := by
  rw [mem_relationInverse_iff']
  constructor
  · rintro ⟨x, y, hx, hy, heq, hxy⟩
    obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff ha hb hy hx).mp heq
    exact hxy
  · intro hba
    exact ⟨b, a, hb, ha, rfl, hba⟩

end MkLib
