/-
  mklib:link node=wiki-nodes/set-theory/power-of-a-subclass.md
-/

import MkLib.SetTheory.Definitions.Classes.PowerClass

namespace MkLib

theorem powerClass_mono {X Y : Class} (hXY : X ⊆ Y) : powerClass X ⊆ powerClass Y := by
  intro S hS
  rw [mem_powerClass_iff'] at hS ⊢
  exact ⟨hS.1, fun z hz => hXY z (hS.2 z hz)⟩

end MkLib
