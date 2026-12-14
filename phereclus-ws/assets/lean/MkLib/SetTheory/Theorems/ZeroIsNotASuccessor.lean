/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/_rKAz3dCBLAu_jgMiPAxj

  Coverage failed. emptyClass_ne_succMk states that every element x satisfies successor(x)
  unequal to the empty class. The node states this only for natural numbers. The coverage review
  is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Classes.EmptyClass
import MkLib.SetTheory.Definitions.Numbers.NaturalNumber
import MkLib.SetTheory.Definitions.Recursion.SuccessorFunction

namespace MkLib

theorem x_mem_succMk (x : Class) (hx : IsElement x) : x ∈ succMk x hx :=
  (mem_succMk_iff x x hx).mpr (Or.inr rfl)

theorem emptyClass_ne_succMk (x : Class) (hx : IsElement x) : succMk x hx ≠ ∅ := by
  intro h
  have hxmem : x ∈ succMk x hx := x_mem_succMk x hx
  rw [h] at hxmem
  exact not_mem_emptyClass x hxmem

end MkLib
