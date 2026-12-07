/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/9_V_gvid_BKWY3Fx9GYBH

  The coverage review is stale: the statement, the linked module changed since the review.
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair

namespace MkLib

/--
  A class `f` is injective iff no two distinct first components share the same
  second component --- the dual of `IsFunction`.

  Matches: $f$ is injective iff
  $\forall x \forall x' \forall y\,(\tuple{x,y}\in f \land \tuple{x',y}\in f \implies x = x')$
  in `the theory-node`.
-/
def IsInjective (f : Class) : Prop :=
  ∀ ⦃x x' y⦄ (hx : IsElement x) (hx' : IsElement x') (hy : IsElement y),
    orderedPair x y hx hy ∈ f → orderedPair x' y hx' hy ∈ f → x = x'

end MkLib
