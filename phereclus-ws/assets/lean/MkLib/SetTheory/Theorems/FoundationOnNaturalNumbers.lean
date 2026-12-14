/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/kDETEPYxR6lFCExL1adDd

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Classes.EmptyClass
import MkLib.SetTheory.Definitions.Classes.ArbitraryIntersection
import MkLib.SetTheory.Axioms.Extensionality
import MkLib.SetTheory.Definitions.Numbers.NaturalNumber
import MkLib.SetTheory.Theorems.ZeroIsMinimalInNaturalNumbers

namespace MkLib

theorem exists_mem_disjoint_intersection_of_ne_empty_naturalNumber {n : Class}
    (hn : n ∈ naturalNumbers) (hne : n ≠ ∅) :
    ∃ y, y ∈ n ∧ binaryIntersection n y = ∅ := by
  rcases emptyClass_in_or_eq_mem_naturalNumbers n hn with hem | heq
  · refine ⟨∅, hem, ?_⟩
    apply extensionality
    intro z
    constructor
    · intro hz
      rcases (mem_binaryIntersection_iff n ∅ z (isElement_of_mem_naturalNumbers hn) isElement_emptyClass).mp hz with
        ⟨_, hz0⟩
      exact (not_mem_emptyClass z hz0).elim
    · intro hz
      exact absurd hz (not_mem_emptyClass z)
  · exact absurd heq hne

end MkLib
