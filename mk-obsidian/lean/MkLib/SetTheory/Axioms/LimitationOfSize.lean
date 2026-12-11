/-
  mklib:link node=wiki-nodes/set-theory/axiom-of-limitation-of-size.md
-/

import MkLib.SetTheory.Definitions.Functions.FunctionFrom
import MkLib.SetTheory.Definitions.Functions.Injective
import MkLib.SetTheory.Definitions.Classes.UniversalClass

namespace MkLib

/--
  Axiom of Limitation of Size (von Neumann): a class is a proper class iff there is an
  injection from the universal class into it. In the note this is “the universal class
  embeds into it”.
-/
axiom limitationOfSize_iff (C : Class) :
    (¬IsElement C) ↔ ∃ f, IsFunctionFrom f universeClass C ∧ IsInjective f

theorem not_isElement_of_injection_from_universe {C : Class}
    (h : ∃ f, IsFunctionFrom f universeClass C ∧ IsInjective f) : ¬IsElement C :=
  (limitationOfSize_iff C).mpr h

theorem injection_from_universe_of_not_isElement {C : Class}
    (h : ¬IsElement C) : ∃ f, IsFunctionFrom f universeClass C ∧ IsInjective f :=
  (limitationOfSize_iff C).mp h

end MkLib
