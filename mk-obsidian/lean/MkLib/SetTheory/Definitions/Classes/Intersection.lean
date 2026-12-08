/-
  mklib:link node=wiki-nodes/set-theory/intersection.md
-/

import MkLib.SetTheory.Definitions.Classes.ArbitraryIntersection

namespace MkLib

/--
  Notation for the intersection of two classes: the intersection of the classes
  $Z$ such that $Z = X$ or $Z = Y$.

  Matches $X \cap Y := \bigcap_{Z = X \lor Z = Y} Z$ in its theory-node.
-/
noncomputable def binaryIntersection (X Y : Class) : Class :=
  arbitraryInter (fun Z => Z = X ∨ Z = Y) (fun Z => Z)

noncomputable instance : Inter Class where
  inter := binaryIntersection

/-- Membership in the intersection of two classes, with the `IsElement` guard discharged:
    `x ∈ X` already forces `IsElement x`. -/
theorem mem_binaryIntersection_iff' (X Y x : Class) : x ∈ X ∩ Y ↔ x ∈ X ∧ x ∈ Y := by
  have : X ∩ Y = binaryIntersection X Y := rfl
  rw [this, binaryIntersection, mem_arbitraryInter_iff']
  constructor
  · intro ⟨h, _⟩
    exact ⟨h X (Or.inl rfl), h Y (Or.inr rfl)⟩
  · intro ⟨hx, hy⟩
    refine ⟨?_, mem_implies_isElement x X hx⟩
    intro Z hZ
    rcases hZ with rfl | rfl
    · exact hx
    · exact hy

end MkLib
