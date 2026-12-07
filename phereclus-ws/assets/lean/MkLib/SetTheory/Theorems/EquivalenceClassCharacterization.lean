/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/TXMZOiEoxIFvs2XKG97xm

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Axioms.Extensionality
import MkLib.SetTheory.Theorems.EquivalenceClassSelf

namespace MkLib

/--
  For `x`, `y` in `X`, `x` and `y` are `R`-related iff they have the same equivalence class.

  Matches: for $x, y \in X$, $\tuple{x,y} \in R \iff \eqclass{x}{R} = \eqclass{y}{R}$
  in `the theory-node`.
-/
theorem equivClass_eq_iff {R X x y : Class} (hR : IsEquivalenceOn R X)
    (hxX : x ∈ X) (hyX : y ∈ X) :
    orderedPair x y (mem_implies_isElement x X hxX) (mem_implies_isElement y X hyX) ∈ R ↔
      equivClass R x = equivClass R y := by
  have hsymm : IsSymmetric R := hR.2.2.1
  have htrans : IsTransitive R := hR.2.2.2
  have hx : IsElement x := mem_implies_isElement x X hxX
  have hy : IsElement y := mem_implies_isElement y X hyX
  constructor
  · intro hxy
    apply extensionality
    intro z
    constructor
    · intro hz
      obtain ⟨hx', hz', hxz⟩ := (mem_equivClass_iff' R x z).mp hz
      have hyx : orderedPair y x hy hx ∈ R := hsymm hx hy hxy
      have hyz : orderedPair y z hy hz' ∈ R := htrans hy hx hz' hyx hxz
      exact (mem_equivClass_iff' R y z).mpr ⟨hy, hz', hyz⟩
    · intro hz
      obtain ⟨hy', hz', hyz⟩ := (mem_equivClass_iff' R y z).mp hz
      have hxz : orderedPair x z hx hz' ∈ R := htrans hx hy hz' hxy hyz
      exact (mem_equivClass_iff' R x z).mpr ⟨hx, hz', hxz⟩
  · intro heq
    have hxself : x ∈ equivClass R x := mem_equivClass_self hR hxX
    rw [heq] at hxself
    obtain ⟨hy', hx', hyx⟩ := (mem_equivClass_iff' R y x).mp hxself
    exact hsymm hy' hx' hyx

end MkLib
