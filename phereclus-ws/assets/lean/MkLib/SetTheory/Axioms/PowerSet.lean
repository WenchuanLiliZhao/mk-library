/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/PrXrQ9g_fJjG35EFTiO2M

  Coverage failed. The body states that if X is an element and Y equals the power class of X,
  then Y is an element. The axiom powerSet states that if X is an element, then every class with
  the same members as the power class of X is an element. Equality is a stronger hypothesis than
  having the same members, so the node weakens the axiom. The coverage review is stale: the
  statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Classes.PowerClass

namespace MkLib

/--
  Power set: if $X$ is an element and $Y$ has the same members as $\power{X}$, then $Y$ is an element.

  Matches the axiom of power set in `the theory-node`.
-/
axiom powerSet (X : Class) (hX : IsElement X) :
    ∀ Y, (∀ z, z ∈ Y ↔ z ∈ powerClass X) → IsElement Y

theorem isElement_powerClass (X : Class) (hX : IsElement X) : IsElement (powerClass X) :=
  powerSet X hX (powerClass X) fun _ => Iff.rfl

end MkLib
