/-
  mklib:link node=wiki-nodes/set-theory/relation.md
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Definitions.Relations.RelationFrom
import MkLib.MemImpliesIsElement
import MkLib.SetTheory.Axioms.SchemaOfClassComprehension

namespace MkLib

def domainFormulaFor (R : Class) (v : Fin 1 → Class) : Prop :=
  ∃ y, ∃ (hx : IsElement (v 0)) (hy : IsElement y),
    orderedPair (v 0) y hx hy ∈ R

theorem domainFormulaFor_iff (R x : Class) :
    domainFormulaFor R (Fin.cases x Fin.elim0) ↔
      ∃ y, ∃ (hx : IsElement x) (hy : IsElement y), orderedPair x y hx hy ∈ R := by
  simp [domainFormulaFor, Fin.cases]

/--
  Domain: comprehension for $\psi(x) := \exists y\,(\tuple{x,y} \in R)$.

  Matches $\dom(R) := \class{x : \exists y\,(\tuple{x,y} \in R)}$ in `the theory-node`.
-/
noncomputable def relationDomain (R : Class) (_hR : ∃ X Y, IsRelationFrom R X Y) : Class :=
  Classical.choose (schemaOfClassComprehension (n := 0) (domainFormulaFor R) Fin.elim0)

theorem mem_relationDomain_iff (R : Class) (hR : ∃ X Y, IsRelationFrom R X Y) (x : Class) :
    x ∈ relationDomain R hR ↔ domainFormulaFor R (Fin.cases x Fin.elim0) ∧ IsElement x :=
  Classical.choose_spec (schemaOfClassComprehension (n := 0) (domainFormulaFor R) Fin.elim0) x

theorem mem_relationDomain_iff' (R : Class) (hR : ∃ X Y, IsRelationFrom R X Y) (x : Class) :
    x ∈ relationDomain R hR ↔ ∃ y, ∃ (hx : IsElement x) (hy : IsElement y), orderedPair x y hx hy ∈ R := by
  rw [mem_relationDomain_iff, domainFormulaFor_iff]
  refine Iff.intro (fun h => h.1) (fun h => ⟨h, ?_⟩)
  obtain ⟨_, hx, _, _⟩ := h
  exact hx

end MkLib
