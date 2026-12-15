/-
  mklib:link node=wiki-nodes/opening.md
-/

namespace MkLib

/-- The universe of discourse: every object is a class. -/
axiom Class : Type

/-- Membership: `x ∈ y` is meaningful in the MK axioms. -/
axiom Mem : Class → Class → Prop

instance : Membership Class Class where
  mem := Mem

/-- Subclass relation: every member of `x` is a member of `y`. -/
abbrev SubClassEq (X Y : Class) : Prop :=
  ∀ z, z ∈ X → z ∈ Y

infix:50 " ⊆ " => SubClassEq

/-- Proper subclass relation. -/
abbrev SubClassProper (X Y : Class) : Prop :=
  X ⊆ Y ∧ X ≠ Y

infix:50 " ⊊ " => SubClassProper

end MkLib
