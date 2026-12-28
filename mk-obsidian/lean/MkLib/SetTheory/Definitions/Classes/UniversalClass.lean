/-
  mklib:link node=wiki-nodes/set-theory/universal-class.md
-/

import MkLib.SetTheory.Axioms.SchemaOfClassComprehension

namespace MkLib

def universeClassFormula (v : Fin 1 → Class) : Prop :=
  v 0 = v 0

/--
  The universal class: comprehension for $\phi(x) := x = x$ with $n = 0$.

  Matches $\universe := \class{x : x = x}$ in its theory-node.
-/
noncomputable def universeClass : Class :=
  Classical.choose (schemaOfClassComprehension (n := 0) universeClassFormula Fin.elim0)

theorem mem_universeClass_iff (x : Class) :
    x ∈ universeClass ↔ IsElement x ∧ x = x :=
  (Classical.choose_spec (schemaOfClassComprehension (n := 0) universeClassFormula Fin.elim0) x).trans
    and_comm

theorem mem_universeClass_iff_isElement (x : Class) : x ∈ universeClass ↔ IsElement x := by
  rw [mem_universeClass_iff, and_iff_left rfl]

end MkLib

notation "𝐔" => MkLib.universeClass

