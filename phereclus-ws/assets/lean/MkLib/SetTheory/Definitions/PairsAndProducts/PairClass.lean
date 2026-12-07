/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/GU1NtziOAP7wWInBNWMJy

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Axioms.SchemaOfClassComprehension

namespace MkLib

def pairClassFormula (v : Fin 3 → Class) : Prop :=
  v 0 = v 1 ∨ v 0 = v 2

def pairClassParams (x y : Class) : Fin 2 → Class :=
  fun i => match i with | 0 => x | 1 => y

theorem pairClassFormula_iff (x y w : Class) :
    pairClassFormula (Fin.cases w (pairClassParams x y)) ↔ w = x ∨ w = y := by
  simp only [pairClassFormula, pairClassParams, Fin.cases]
  rfl

/--
  Unordered pair class: comprehension for $\phi(w, x, y) := w = x \lor w = y$ with parameters $x$, $y$.

  Matches $\class{x,y} := \class{w : w = x \lor w = y}$ in its theory-node.
  The $\isElement$ guard comes from the comprehension schema, not from $\phi$.
-/
noncomputable def pairClass (x y : Class) : Class :=
  Classical.choose
    (schemaOfClassComprehension (n := 2) pairClassFormula (pairClassParams x y))

theorem mem_pairClass_iff (x y w : Class) :
    w ∈ pairClass x y ↔ pairClassFormula (Fin.cases w (pairClassParams x y)) ∧ IsElement w :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 2) pairClassFormula (pairClassParams x y)) w

theorem mem_pairClass_iff' (x y w : Class) :
    w ∈ pairClass x y ↔ (w = x ∨ w = y) ∧ IsElement w := by
  rw [mem_pairClass_iff, pairClassFormula_iff]

end MkLib
