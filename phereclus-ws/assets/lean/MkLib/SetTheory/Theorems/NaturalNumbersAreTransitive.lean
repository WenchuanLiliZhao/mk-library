/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/cT81Ydw9MeLU7C_xKKiEv

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Classes.EmptyClass
import MkLib.SetTheory.Definitions.Orderings.TransitiveClass
import MkLib.SetTheory.Definitions.Numbers.NaturalNumber
import MkLib.SetTheory.Theorems.MathematicalInduction

namespace MkLib

theorem naturalNumbers_are_transitive (n : Class) (hn : n ∈ naturalNumbers) : IsTransitiveClass n := by
  refine mathematical_induction (P := IsTransitiveClass) ?_ ?_ n hn
  · intro x hx
    exact absurd hx (not_mem_emptyClass x)
  · intro m hm hmTr y hy z hz
    have hmel := isElement_of_mem_naturalNumbers hm
    rw [mem_succMk_iff m y hmel] at hy
    cases hy with
    | inl hy1 =>
      have hzM : z ∈ m := hmTr y hy1 z hz
      exact (mem_succMk_iff m z hmel).mpr (Or.inl hzM)
    | inr hyEq =>
      exact (mem_succMk_iff m z hmel).mpr (Or.inl (hyEq ▸ hz))

end MkLib
