/-
  mklib:link node=wiki-nodes/set-theory/axiom-of-limitation-of-size.md
-/

import MkLib.SetTheory.Definitions.Functions.EmbedsInto
import MkLib.SetTheory.Definitions.Classes.UniversalClass

namespace MkLib

/--
  Axiom of Limitation of Size (von Neumann): a class is a proper class iff the universal
  class `𝒰` embeds into it.
-/
axiom limitationOfSize_iff (C : Class) :
    (¬IsElement C) ↔ embedsInto universeClass C

theorem not_isElement_of_embedsUniverseInto {C : Class}
    (h : embedsInto universeClass C) : ¬IsElement C :=
  (limitationOfSize_iff C).mpr h

theorem embedsUniverseInto_of_not_isElement {C : Class}
    (h : ¬IsElement C) : embedsInto universeClass C :=
  (limitationOfSize_iff C).mp h

end MkLib
