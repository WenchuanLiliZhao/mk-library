/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/Vt3pN8wKqL2mR6sY0aHcE

  The preimage of a class under a relation is the image of that class under the
  inverse relation. The prose names that class; this module does not declare it.
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.MemImpliesIsElement
import MkLib.SetTheory.Axioms.SchemaOfClassComprehension

namespace MkLib

def relationImageFormulaFor (f A : Class) (v : Fin 1 → Class) : Prop :=
  ∃ x, ∃ (hx : IsElement x) (hy : IsElement (v 0)),
    x ∈ A ∧ orderedPair x (v 0) hx hy ∈ f

theorem relationImageFormulaFor_iff (f A y : Class) :
    relationImageFormulaFor f A (Fin.cases y Fin.elim0) ↔
      ∃ x, ∃ (hx : IsElement x) (hy : IsElement y), x ∈ A ∧ orderedPair x y hx hy ∈ f := by
  simp [relationImageFormulaFor]

/--
  Image: comprehension for $\psi(y) := \exists x\,(x \in A \land \tuple{x,y} \in R)$.

  Matches $R[A] := \class{y : \exists x\,(x \in A \land \tuple{x,y} \in R)}$ in `the theory-node`.
  The parameter is named `f` in this module.
-/
noncomputable def relationImage (f A : Class) : Class :=
  Classical.choose
    (schemaOfClassComprehension (n := 0) (relationImageFormulaFor f A) Fin.elim0)

theorem mem_relationImage_iff (f A y : Class) :
    y ∈ relationImage f A ↔ relationImageFormulaFor f A (Fin.cases y Fin.elim0) ∧ IsElement y :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0) (relationImageFormulaFor f A) Fin.elim0) y

theorem mem_relationImage_iff' (f A y : Class) :
    y ∈ relationImage f A ↔ ∃ x, ∃ (hx : IsElement x) (hy : IsElement y), x ∈ A ∧ orderedPair x y hx hy ∈ f := by
  rw [mem_relationImage_iff, relationImageFormulaFor_iff]
  refine Iff.intro (fun h => h.1) (fun h => ⟨h, ?_⟩)
  obtain ⟨_, _, hy, _, _⟩ := h
  exact hy

end MkLib
