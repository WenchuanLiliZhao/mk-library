/-
  mklib:link node=wiki-nodes/set-theory/axiom-of-foundation.md
-/

import MkLib.SetTheory.Definitions.Classes.EmptyClass
import MkLib.SetTheory.Definitions.Classes.Intersection

namespace MkLib

/--
  Foundation (regularity): every nonempty class has a member disjoint from it.

  Matches $\exists y\,(y \in x \land y \cap x = \emptyset)$ in its theory-node.
-/
axiom foundation (x : Class) (hn : x ≠ emptyClass) :
    ∃ y, y ∈ x ∧ y ∩ x = emptyClass

end MkLib
