/-
  mklib:link node=wiki-nodes/set-theory/union.md
-/

import MkLib.SetTheory.Definitions.Classes.ArbitraryUnion

namespace MkLib

/--
  Notation for the union of two classes: the union of the classes
  $Z$ such that $Z = X$ or $Z = Y$.

  Matches $X \cup Y := \bigcup_{Z = X \lor Z = Y} Z$ in its theory-node.
-/
noncomputable def binaryUnion (X Y : Class) : Class :=
  arbitraryUnion (fun Z => Z = X ∨ Z = Y) (fun Z => Z)

noncomputable instance : Union Class where
  union := binaryUnion

/-- Membership in the union of two classes. A member of `X` or of `Y` is a set,
    so the guard on the general union is redundant here. -/
theorem mem_binaryUnion_iff' (X Y x : Class) : x ∈ X ∪ Y ↔ x ∈ X ∨ x ∈ Y := by
  have : X ∪ Y = binaryUnion X Y := rfl
  rw [this, binaryUnion, mem_arbitraryUnion_iff']
  constructor
  · intro ⟨Z, hZ, hx⟩
    rcases hZ with rfl | rfl
    · exact Or.inl hx
    · exact Or.inr hx
  · intro h
    exact h.elim (fun hx => ⟨X, Or.inl rfl, hx⟩) (fun hy => ⟨Y, Or.inr rfl, hy⟩)

end MkLib
