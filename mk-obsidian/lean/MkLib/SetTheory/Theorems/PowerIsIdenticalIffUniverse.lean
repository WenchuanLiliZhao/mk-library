/-
  mklib:link node=wiki-nodes/set-theory/power-class-equals-the-universe.md
-/

import MkLib.MemImpliesIsElement
import MkLib.SetTheory.Axioms.Extensionality
import MkLib.SetTheory.Axioms.Foundation
import MkLib.SetTheory.Definitions.Classes.Complement
import MkLib.SetTheory.Definitions.Classes.EmptyClass
import MkLib.SetTheory.Definitions.Classes.Intersection
import MkLib.SetTheory.Definitions.Classes.PowerClass
import MkLib.SetTheory.Definitions.Classes.UniversalClass
import MkLib.SetTheory.Definitions.Classes.UniversalClassSuperclass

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
    have hC : universeClass \ X = emptyClass := by
      apply Classical.byContradiction
      intro hne
      obtain ⟨y, hy, hdisj⟩ := foundation (universeClass \ X) hne
      have hyUX : y ∈ universeClass ∧ y ∉ X := (mem_sdiff_iff' universeClass X y).mp hy
      have hySet : IsElement y := (mem_universeClass_iff_isElement y).mp hyUX.1
      have hySub : y ⊆ X := by
        intro w hw
        apply Classical.byContradiction
        intro hwX
        have hwU : w ∈ universeClass :=
          (mem_universeClass_iff_isElement w).mpr (mem_implies_isElement w y hw)
        have hwC : w ∈ universeClass \ X := (mem_sdiff_iff' universeClass X w).mpr ⟨hwU, hwX⟩
        have hwI : w ∈ y ∩ (universeClass \ X) := (mem_binaryIntersection_iff' y _ w).mpr ⟨hw, hwC⟩
        rw [hdisj] at hwI
        exact not_mem_emptyClass w hwI
      have hyX : y ∈ X := by
        rw [← heq]
        exact (mem_powerClass_iff' X y).mpr ⟨hySet, hySub⟩
      exact hyUX.2 hyX
    apply extensionality
    intro z
    constructor
    · intro hz
      exact subset_universeClass X z hz
    · intro hz
      apply Classical.byContradiction
      intro hzX
      have hzC : z ∈ universeClass \ X := (mem_sdiff_iff' universeClass X z).mpr ⟨hz, hzX⟩
      rw [hC] at hzC
      exact not_mem_emptyClass z hzC
  · intro heq
    rw [heq]
    exact powerClass_eq_universeClass

end MkLib
