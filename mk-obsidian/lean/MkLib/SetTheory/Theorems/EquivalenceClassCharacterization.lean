/-
  mklib:link node=wiki-nodes/set-theory/equivalence-classes-of-related-classes.md
-/

import MkLib.SetTheory.Definitions.RelationProperties.EquivalenceClass
import MkLib.SetTheory.Theorems.SingletonImageCriterion

namespace MkLib

/--
  For `x`, `y` in `X`, they have the same equivalence class iff they are `R`-related.

  Matches: for $x, y \in X$, $\eqclass{x}{R} = \eqclass{y}{R} \iff \tuple{x,y} \in R$
  in `the theory-node`.
-/
theorem equivClass_eq_iff {R X x y : Class} (hR : IsEquivalenceOn R X)
    (hxX : x ∈ X) (hyX : y ∈ X) :
    equivClass R X hR x = equivClass R X hR y ↔
      orderedPair x y (mem_implies_isElement x X hxX) (mem_implies_isElement y X hyX) ∈ R := by
  unfold equivClass
  exact (equivalence_iff_singletonImage hR.1).mp hR hxX hyX

end MkLib
