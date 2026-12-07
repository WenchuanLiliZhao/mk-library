/-
  mklib:link node=wiki-nodes/set-theory/membership-induction.md
-/

import MkLib.MemImpliesIsElement
import MkLib.SetTheory.Axioms.SchemaOfClassComprehension
import MkLib.SetTheory.Axioms.Foundation

namespace MkLib

/--
  Membership induction: if $\varphi$ holds of a set $z$ whenever it holds of every member of $z$,
  then $\varphi$ holds of every set. Proved from foundation, applied to the class of sets that fail $\varphi$.
-/
theorem epsilon_induction {φ : Class → Prop}
    (h : ∀ z, IsElement z → (∀ w, w ∈ z → φ w) → φ z) :
    ∀ z, IsElement z → φ z := by
  obtain ⟨C, hC⟩ := schemaOfClassComprehension (n := 0) (fun v => ¬ φ (v 0)) Fin.elim0
  have hmem : ∀ x, x ∈ C ↔ ¬ φ x ∧ IsElement x := fun x => by simpa using hC x
  intro z hz
  apply Classical.byContradiction
  intro hφ
  have hne : C ≠ emptyClass := by
    intro hCe
    apply not_mem_emptyClass z
    rw [← hCe]
    exact (hmem z).mpr ⟨hφ, hz⟩
  obtain ⟨y, hy, hdisj⟩ := foundation C hne
  obtain ⟨hny, hyset⟩ := (hmem y).mp hy
  apply hny
  apply h y hyset
  intro w hw
  apply Classical.byContradiction
  intro hw'
  exact hdisj w hw ((hmem w).mpr ⟨hw', mem_implies_isElement w y hw⟩)

end MkLib
