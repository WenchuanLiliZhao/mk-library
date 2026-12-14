/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/sy_ohV0kGBIp5YyLBfr82

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Numbers.Addition
import MkLib.SetTheory.Definitions.Numbers.NaturalNumber
import MkLib.SetTheory.Definitions.Recursion.RecIterFromPrimRec
import MkLib.SetTheory.Definitions.Recursion.SuccessorFunction
import MkLib.SetTheory.Theorems.CorollaryProperRestrictionOrderIsomorphism
import MkLib.SetTheory.Theorems.MathematicalInduction

namespace MkLib

noncomputable def succOnNaturalNumbers : Class :=
  relRestrict successorFunction naturalNumbers

theorem memRelPair_succOnNaturalNumbers (n : Class) (hn : n ∈ naturalNumbers) :
    memRelPair succOnNaturalNumbers n (succMk n (isElement_of_mem_naturalNumbers hn))
      (isElement_of_mem_naturalNumbers hn)
      (isElement_succMk n (isElement_of_mem_naturalNumbers hn)) := by
  dsimp [memRelPair]
  refine (mem_relRestrict_iff' successorFunction naturalNumbers _ _).mpr ⟨?_, hn⟩
  let hs := isElement_succMk n (isElement_of_mem_naturalNumbers hn)
  exact (mem_successorFunction_iff
      (orderedPair n (succMk n (isElement_of_mem_naturalNumbers hn))
        (isElement_of_mem_naturalNumbers hn) hs)).mpr
    ⟨⟨n, isElement_of_mem_naturalNumbers hn, hs, rfl⟩,
      isElement_orderedPair n (succMk n (isElement_of_mem_naturalNumbers hn))
        (isElement_of_mem_naturalNumbers hn) hs⟩

theorem isFunctionFromInto_succOnNaturalNumbers :
    IsFunctionFromInto succOnNaturalNumbers naturalNumbers naturalNumbers := by
  constructor
  · intro p hp
    rcases (mem_relRestrict_iff successorFunction naturalNumbers p).mp hp with ⟨hform, _⟩
    rcases hform with ⟨x, y, hx, hy, rfl, hsucc, hxN⟩
    rcases (mem_successorFunction_iff (orderedPair x y hx hy)).mp hsucc with ⟨hformy, _⟩
    rcases successorFunctionFormula_iff (orderedPair x y hx hy) |>.mp hformy with ⟨x', hx', hs', heqy⟩
    have ⟨hxeq, heqy'⟩ := orderedPair_eq_components hx hy hx' hs' heqy
    subst hxeq
    refine ⟨x, y, hx, hy, rfl, hxN, ?_⟩
    have hsucc_eq : succMk x (isElement_of_mem_naturalNumbers hxN) = y := heqy'.symm
    rw [← hsucc_eq]
    exact succMk_mem_naturalNumbers hxN
  · intro n hn
    refine ⟨succMk n (isElement_of_mem_naturalNumbers hn), succMk_mem_naturalNumbers hn, ?_, ?_⟩
    · exact memRelPair_succOnNaturalNumbers n hn
    · intro y' hy' hmem
      rcases (mem_relRestrict_iff' successorFunction naturalNumbers
          (isElement_of_mem_naturalNumbers hn) (mem_implies_isElement y' naturalNumbers hy')).mp hmem with
        ⟨hxy, _⟩
      rcases (mem_successorFunction_iff (orderedPair n y' (isElement_of_mem_naturalNumbers hn)
          (mem_implies_isElement y' naturalNumbers hy'))).mp hxy with ⟨hformy, _⟩
      rcases successorFunctionFormula_iff _ |>.mp hformy with ⟨x', hx', hs', heqy⟩
      have ⟨hn_eq, hy_eq⟩ :=
        orderedPair_eq_components (isElement_of_mem_naturalNumbers hn) (mem_implies_isElement y' naturalNumbers hy')
          hx' hs' heqy
      subst hn_eq
      exact hy_eq

theorem addNat_eq_recIter_succ (m n : Class) (hm : m ∈ naturalNumbers) (hn : n ∈ naturalNumbers) :
    addNat m n hm hn =
      recIterAt naturalNumbers m succOnNaturalNumbers isElement_naturalNumbers hm
        isFunctionFromInto_succOnNaturalNumbers n hn := by
  refine natural_induction
    (P := fun k =>
      ∀ (hk : k ∈ naturalNumbers),
        addNat m k hm hk =
          recIterAt naturalNumbers m succOnNaturalNumbers isElement_naturalNumbers hm
            isFunctionFromInto_succOnNaturalNumbers k hk)
    ?_ ?_ n hn hn
  · intro _
    rw [addNat_zero, recIterAt_zero]
  · intro k hk ih _
    have hy := addNat_mem m k hm hk
    have hstep :=
      recIterAt_succ naturalNumbers m succOnNaturalNumbers isElement_naturalNumbers hm
        isFunctionFromInto_succOnNaturalNumbers k hk
        (succMk (recIterAt naturalNumbers m succOnNaturalNumbers isElement_naturalNumbers hm
            isFunctionFromInto_succOnNaturalNumbers k hk)
          (isElement_of_mem_naturalNumbers (recIterAt_mem naturalNumbers m succOnNaturalNumbers
            isElement_naturalNumbers hm isFunctionFromInto_succOnNaturalNumbers k hk)))
        (succMk_mem_naturalNumbers (recIterAt_mem naturalNumbers m succOnNaturalNumbers
          isElement_naturalNumbers hm isFunctionFromInto_succOnNaturalNumbers k hk))
        (memRelPair_succOnNaturalNumbers
          (recIterAt naturalNumbers m succOnNaturalNumbers isElement_naturalNumbers hm
            isFunctionFromInto_succOnNaturalNumbers k hk)
          (recIterAt_mem naturalNumbers m succOnNaturalNumbers isElement_naturalNumbers hm
            isFunctionFromInto_succOnNaturalNumbers k hk))
    calc
      addNat m (succMk k (isElement_of_mem_naturalNumbers hk)) hm (succMk_mem_naturalNumbers hk)
          = succMk (addNat m k hm hk) (isElement_of_mem_naturalNumbers hy) := addNat_succ m k hm hk
      _ = succMk (recIterAt naturalNumbers m succOnNaturalNumbers isElement_naturalNumbers hm
            isFunctionFromInto_succOnNaturalNumbers k hk)
            (isElement_of_mem_naturalNumbers (recIterAt_mem naturalNumbers m succOnNaturalNumbers
              isElement_naturalNumbers hm isFunctionFromInto_succOnNaturalNumbers k hk)) := by
        congr 1
        exact ih hk
      _ = recIterAt naturalNumbers m succOnNaturalNumbers isElement_naturalNumbers hm
            isFunctionFromInto_succOnNaturalNumbers (succMk k (isElement_of_mem_naturalNumbers hk))
            (succMk_mem_naturalNumbers hk) := hstep.symm

end MkLib
