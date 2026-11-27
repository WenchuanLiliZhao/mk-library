/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/PrXrQ9g_fJjG35EFTiO2M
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
