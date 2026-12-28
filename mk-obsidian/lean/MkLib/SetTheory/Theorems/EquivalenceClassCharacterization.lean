/-
  mklib:link node=wiki-nodes/set-theory/equivalence-classes-are-equal.md
-/

import MkLib.SetTheory.Definitions.Relations.RelationImage
import MkLib.SetTheory.Definitions.RelationProperties.EquivalenceRelation
import MkLib.SetTheory.Theorems.SingletonImageCriterion

namespace MkLib

/--
  For `x`, `y` in `X`, the images of `{x}` and `{y}` under `R`, which the note calls their
  equivalence classes, are equal iff `x` is `R`-related to `y`.

  Matches: for $x, y \in X$, $\eqclass{x}{R} = \eqclass{y}{R} \iff \tuple{x,y} \in R$
  in `the theory-node`.
-/
theorem singletonImage_eq_iff {R X x y : Class} (hR : IsEquivalenceOn R X)
    (hxX : x ∈ X) (hyX : y ∈ X) :
    relationImage R X X hR.1 (pairClass x x) = relationImage R X X hR.1 (pairClass y y) ↔
      orderedPair x y (mem_implies_isElement x X hxX) (mem_implies_isElement y X hyX) ∈ R :=
  (equivalence_iff_singletonImage hR.1).mp hR hxX hyX

end MkLib
