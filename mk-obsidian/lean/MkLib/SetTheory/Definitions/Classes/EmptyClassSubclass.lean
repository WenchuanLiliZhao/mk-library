/-
  mklib:link node=wiki-nodes/set-theory/empty-class-subclass.md
-/

import MkLib.SetTheory.Definitions.Classes.EmptyClass

namespace MkLib

/-- The empty class is a subclass of every class. -/
theorem emptyClass_subset (X : Class) : emptyClass ⊆ X :=
  fun x hx => (not_mem_emptyClass x hx).elim

end MkLib
