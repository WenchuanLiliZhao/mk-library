/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/gHorWmKjASAXHQqQtCnIR

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair

namespace MkLib

/--
  Ordered pairs of elements determine their components.

  The borderline case is `orderedPair x x`: the Kuratowski encoding collapses to
  `pairClass (pairClass x x) (pairClass x x)`. This theorem shows that
  extensional equality still recovers both coordinates---including when they agree.
-/
theorem orderedPair_eq_iff {x y x' y' : Class} (hx : IsElement x) (hy : IsElement y)
    (hx' : IsElement x') (hy' : IsElement y') :
    orderedPair x y hx hy = orderedPair x' y' hx' hy' ↔ x = x' ∧ y = y' := by
  constructor
  · intro h
    exact orderedPair_eq_components hx hy hx' hy' h
  · rintro ⟨rfl, rfl⟩
    rfl

end MkLib
