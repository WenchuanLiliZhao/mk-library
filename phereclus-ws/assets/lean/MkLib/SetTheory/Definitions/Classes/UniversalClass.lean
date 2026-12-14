/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/l9IKbI1G_qv0xIpsEn4ca

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.IsElement
import MkLib.SetTheory.Axioms.SchemaOfClassComprehension

namespace MkLib

def universeClassFormula (v : Fin 1 → Class) : Prop :=
  IsElement (v 0)

/--
  The universal class: comprehension for $\phi(x) := \isElement(x)$ with $n = 0$.

  Matches $\universe := \class{x : \isElement(x)}$ in its theory-node.
-/
noncomputable def universeClass : Class :=
  Classical.choose (schemaOfClassComprehension (n := 0) universeClassFormula Fin.elim0)

theorem mem_universeClass_iff (x : Class) :
    x ∈ universeClass ↔ universeClassFormula (Fin.cases x Fin.elim0) ∧ IsElement x :=
  Classical.choose_spec (schemaOfClassComprehension (n := 0) universeClassFormula Fin.elim0) x

theorem mem_universeClass_iff_isElement (x : Class) : x ∈ universeClass ↔ IsElement x := by
  simpa [universeClassFormula, and_self] using mem_universeClass_iff x

end MkLib

notation "𝒰" => MkLib.universeClass
