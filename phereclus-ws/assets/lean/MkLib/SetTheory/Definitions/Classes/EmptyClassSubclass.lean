/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/sQdPaFoxMiT0ImFhVrvls

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Classes.EmptyClass

namespace MkLib

/-- The empty class is a subclass of every class. -/
theorem emptyClass_subset (X : Class) : emptyClass ⊆ X :=
  fun x hx => (not_mem_emptyClass x hx).elim

end MkLib
