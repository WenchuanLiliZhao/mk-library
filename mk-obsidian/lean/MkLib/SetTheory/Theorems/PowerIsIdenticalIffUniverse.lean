/-
  mklib:link node=wiki-nodes/set-theory/power-class-equals-the-universe.md
-/

import MkLib.SetTheory.Definitions.Classes.PowerClass
import MkLib.SetTheory.Definitions.Classes.UniversalClass
import MkLib.SetTheory.Axioms.Extensionality
import MkLib.SetTheory.Theorems.MembershipInduction

namespace MkLib

theorem powerClass_eq_universeClass : powerClass universeClass = universeClass := by
  apply extensionality
  intro z
  rw [mem_powerClass_iff', mem_universeClass_iff_isElement]
  refine Iff.intro (fun ⟨hs, _⟩ => hs) fun hs => ?_
  refine ⟨hs, fun w hw => mem_universeClass_iff_isElement w |>.mpr (mem_implies_isElement w z hw)⟩

theorem powerClass_eq_self_iff_universe (X : Class) :
    powerClass X = X ↔ X = universeClass := by
  constructor
  · intro heq
    apply epsilon_induction
    intro z hz hsub
    rw [← heq, mem_powerClass_iff']
    exact ⟨hz, hsub⟩
  · intro heq
    rw [heq]
    exact powerClass_eq_universeClass

end MkLib
