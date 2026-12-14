/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/pGS7izSa_HTQx_XE1fWvr

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Classes.PowerClass
import MkLib.SetTheory.Definitions.Classes.UniversalClass
import MkLib.SetTheory.Axioms.Extensionality
import MkLib.SetTheory.Axioms.Foundation

namespace MkLib

theorem powerClass_eq_universeClass : powerClass universeClass = universeClass := by
  apply extensionality
  intro z
  rw [mem_powerClass_iff', mem_universeClass_iff_isElement]
  refine Iff.intro (fun ⟨hs, _⟩ => hs) fun hs => ?_
  refine ⟨hs, fun w hw => mem_universeClass_iff_isElement w |>.mpr (mem_implies_isElement w z hw)⟩

theorem isElement_of_mem_of_powerClass_eq {X z : Class} (heq : powerClass X = X) (hz : z ∈ X) :
    IsElement z := by
  rw [← heq, mem_powerClass_iff'] at hz
  exact hz.1

theorem subset_universeClass_of_powerClass_eq (X : Class) (heq : powerClass X = X) :
    X ⊆ universeClass := by
  intro z hz
  exact mem_universeClass_iff_isElement z |>.2 (isElement_of_mem_of_powerClass_eq heq hz)

theorem powerClass_eq_self_iff_universe (X : Class) :
    powerClass X = X ↔ X = universeClass := by
  constructor
  · intro heq
    apply extensionality
    intro z
    constructor
    · intro hzX
      exact mem_universeClass_iff_isElement z |>.2 (isElement_of_mem_of_powerClass_eq heq hzX)
    · intro hzV
      rw [mem_universeClass_iff_isElement] at hzV
      exact epsilon_induction (φ := fun t => t ∈ X)
        (by
          intro u huS hind
          rw [← heq, mem_powerClass_iff']
          exact ⟨huS, fun w hw => hind w hw⟩)
        z hzV
  · intro heq
    rw [heq]
    exact powerClass_eq_universeClass

end MkLib
