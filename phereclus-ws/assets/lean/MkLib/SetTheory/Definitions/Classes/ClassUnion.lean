/-
  mklib:companion of=assets/lean/MkLib/SetTheory/Definitions/Classes/ArbitraryUnion.lean
  Union of the members of a class: $\bigcup \mathcal{A} := \bigcup_{X \in \mathcal{A}} X$.
  Special case of arbitrary union (Definition ``arbitrary union and intersection'' in `the theory-node`).
-/

import MkLib.SetTheory.Definitions.Classes.ArbitraryUnion
import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair

namespace MkLib

/--
  Union of the members of a class $\mathcal{A}$:
  $\bigcup \mathcal{A} := \class{x : \exists X\,(X \in \mathcal{A} \land x \in X)}$.
-/
noncomputable def classUnion (A : Class) : Class :=
  arbitraryUnion (fun X => X ∈ A) id

theorem mem_classUnion_iff (A x : Class) :
    x ∈ classUnion A ↔ ∃ X, X ∈ A ∧ x ∈ X :=
  mem_arbitraryUnion_iff' (fun X => X ∈ A) id x

/-- Binary union $X \cup Y := \bigcup \class{X, Y}$. -/
noncomputable def binaryUnion (X Y : Class) : Class :=
  classUnion (pairClass X Y)

theorem mem_binaryUnion_iff (X Y x : Class) (hX : IsElement X) (hY : IsElement Y) :
    x ∈ binaryUnion X Y ↔ x ∈ X ∨ x ∈ Y := by
  rw [binaryUnion, mem_classUnion_iff]
  constructor
  · rintro ⟨Z, hZ, hxZ⟩
    rw [mem_pairClass_iff'] at hZ
    rcases hZ.1 with hZX | hZY
    · left; rwa [← hZX]
    · right; rwa [← hZY]
  · rintro (hxX | hxY)
    · exact ⟨X, mem_pairClass_left X Y hX, hxX⟩
    · exact ⟨Y, mem_pairClass_right X Y hY, hxY⟩

end MkLib
