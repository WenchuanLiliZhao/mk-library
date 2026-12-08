/-
  mklib:link node=wiki-nodes/set-theory/membership-induction.md
-/

import MkLib.MemImpliesIsElement
import MkLib.SetTheory.Axioms.Extensionality
import MkLib.SetTheory.Axioms.Foundation
import MkLib.SetTheory.Definitions.Classes.Complement
import MkLib.SetTheory.Definitions.Classes.EmptyClass
import MkLib.SetTheory.Definitions.Classes.Intersection
import MkLib.SetTheory.Definitions.Classes.UniversalClass
import MkLib.SetTheory.Definitions.Classes.UniversalClassSuperclass

namespace MkLib

/--
  Membership induction: if every set contained in $X$ belongs to $X$, then $X$ is the universal class.
  Proved from foundation, applied to the complement of $X$.
-/
theorem epsilon_induction (X : Class)
    (hX : ∀ z, IsElement z → z ⊆ X → z ∈ X) : X = universeClass := by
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
    exact hyUX.2 (hX y hySet hySub)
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

end MkLib
