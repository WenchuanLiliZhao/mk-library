/-
  mklib:link node=wiki-nodes/set-theory/axiom-of-union.md
-/

import MkLib.SetTheory.Definitions.Classes.ArbitraryUnion

namespace MkLib

/--
  Union: if `A` is an element, every class with the same members as
  the union of the members of `A` is an element.
-/
axiom union (A : Class) (hA : IsElement A) :
    ∀ U, (∀ w, w ∈ U ↔ w ∈ arbitraryUnion (fun X => X ∈ A) id) → IsElement U

/-- The union of the members of `A` is an element when `A` is. -/
theorem isElement_arbitraryUnionOfMembers (A : Class) (hA : IsElement A) :
    IsElement (arbitraryUnion (fun X => X ∈ A) id) :=
  union A hA (arbitraryUnion (fun X => X ∈ A) id) fun _ => Iff.rfl

end MkLib
