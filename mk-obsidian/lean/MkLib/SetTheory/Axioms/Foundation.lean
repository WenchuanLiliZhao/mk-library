/-
  mklib:link node=wiki-nodes/set-theory/axiom-of-foundation.md
-/

import MkLib.SetTheory.Definitions.Classes.EmptyClass

namespace MkLib

/--
  Foundation (regularity): every nonempty class has a member disjoint from it.

  Matches the axiom of foundation in `the theory-node`.
-/
axiom foundation (x : Class) (hn : x ≠ emptyClass) :
    ∃ y, y ∈ x ∧ ∀ w, w ∈ y → w ∉ x

end MkLib
