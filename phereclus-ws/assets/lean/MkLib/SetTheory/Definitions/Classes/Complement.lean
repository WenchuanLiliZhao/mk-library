/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/Av1yaKQHjnV0bbYrfxDhv

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.MemImpliesIsElement
import MkLib.SetTheory.Axioms.SchemaOfClassComprehension

namespace MkLib

def complementFormula (X Y : Class) (v : Fin 1 → Class) : Prop :=
  v 0 ∈ Y ∧ v 0 ∉ X

theorem complementFormula_iff (X Y x : Class) :
    complementFormula X Y (Fin.cases x Fin.elim0) ↔ x ∈ Y ∧ x ∉ X := by
  simp [complementFormula]

/--
  Complement of `X` in `Y`: comprehension for $\psi(x) := x \in Y \land x \notin X$ with $n = 0$.

  Matches $Y \setminus X := \class{x \in Y : x \notin X}$ in its theory-node.
-/
noncomputable def classSDiff (Y X : Class) : Class :=
  Classical.choose (schemaOfClassComprehension (n := 0) (complementFormula X Y) Fin.elim0)

noncomputable instance : SDiff Class where
  sdiff := classSDiff

theorem mem_sdiff_iff (Y X x : Class) :
    x ∈ Y \ X ↔ complementFormula X Y (Fin.cases x Fin.elim0) ∧ IsElement x :=
  Classical.choose_spec (schemaOfClassComprehension (n := 0) (complementFormula X Y) Fin.elim0) x

/-- Membership in a complement, with the redundant `IsElement` guard discharged:
    `x ∈ Y` already forces `IsElement x` (`mem_implies_isElement`). -/
theorem mem_sdiff_iff' (Y X x : Class) : x ∈ Y \ X ↔ x ∈ Y ∧ x ∉ X := by
  rw [mem_sdiff_iff, complementFormula_iff]
  exact Iff.intro (fun h => h.1) (fun h => ⟨h, mem_implies_isElement x Y h.1⟩)

end MkLib
