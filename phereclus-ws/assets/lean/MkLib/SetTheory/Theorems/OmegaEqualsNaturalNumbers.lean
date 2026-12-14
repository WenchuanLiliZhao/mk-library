/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/hUAXPNTCQ4dUkrM-IvcHi

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Classes.EmptyClass
import MkLib.SetTheory.Axioms.Extensionality
import MkLib.SetTheory.Definitions.Ordinals.FiniteOrdinal
import MkLib.SetTheory.Definitions.Numbers.NaturalNumber
import MkLib.SetTheory.Definitions.Ordinals.OrdinalNumber
import MkLib.SetTheory.Definitions.Ordinals.SuccessorAndLimitOrdinal
import MkLib.SetTheory.Definitions.Recursion.SuccessorFunction
import MkLib.SetTheory.Theorems.EachFiniteOrdinalIsNaturalNumber
import MkLib.SetTheory.Theorems.EachNaturalNumberIsOrdinal
import MkLib.SetTheory.Theorems.MathematicalInduction
import MkLib.SetTheory.Theorems.NaturalNumberClassIsTransitive

namespace MkLib

private theorem naturalNumber_is_zero_or_succ {n : Class} (hn : n ∈ naturalNumbers) :
    n = ∅ ∨ ∃ m, m ∈ naturalNumbers ∧ ∃ (hm : IsElement m), succMk m hm = n := by
  refine mathematical_induction (P := fun k =>
    k = ∅ ∨ ∃ m, m ∈ naturalNumbers ∧ ∃ (hm : IsElement m), succMk m hm = k) ?_ ?_ n hn
  · exact Or.inl rfl
  · intro m hm _
    exact Or.inr ⟨m, hm, isElement_of_mem_naturalNumbers hm, rfl⟩

private theorem not_limitOrdinal_of_mem_naturalNumbers {n : Class} (hn : n ∈ naturalNumbers) :
    ¬IsLimitOrdinal n := by
  intro hlim
  rcases naturalNumber_is_zero_or_succ hn with rfl | ⟨m, hm, hmel, hsucc⟩
  · exact hlim.2.1 rfl
  · exact hlim.2.2 ⟨m, (mem_ordinals_iff' m).mpr (each_naturalNumber_is_ordinal m hm), hmel, hsucc⟩

private theorem finiteOrdinal_of_mem_naturalNumbers {n : Class} (hn : n ∈ naturalNumbers) :
    IsFiniteOrdinal n := by
  refine ⟨(mem_ordinals_iff' n).mpr (each_naturalNumber_is_ordinal n hn), ?_, ?_⟩
  · exact not_limitOrdinal_of_mem_naturalNumbers hn
  · intro β hβn
    exact not_limitOrdinal_of_mem_naturalNumbers (naturalNumberClass_isTransitive hn hβn)

private theorem naturalNumbers_subset_omega : naturalNumbers ⊆ omega := by
  intro n hn
  exact (mem_omega_iff' n).mpr (finiteOrdinal_of_mem_naturalNumbers hn)

private theorem omega_subset_naturalNumbers : omega ⊆ naturalNumbers := by
  intro α hα
  exact each_finiteOrdinal_is_naturalNumber ((mem_omega_iff' α).mp hα)

theorem omega_equals_naturalNumbers : omega = naturalNumbers :=
  extensionality fun x => Iff.intro (fun h => omega_subset_naturalNumbers x h)
    (fun h => naturalNumbers_subset_omega x h)

end MkLib
