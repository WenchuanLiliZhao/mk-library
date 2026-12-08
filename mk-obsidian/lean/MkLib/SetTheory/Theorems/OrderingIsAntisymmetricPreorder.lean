/-
  mklib:link node=wiki-nodes/set-theory/ordering-is-an-antisymmetric-preorder.md
-/

import MkLib.SetTheory.Definitions.Orderings.Ordering
import MkLib.SetTheory.Definitions.Orderings.Preorder

namespace MkLib

theorem ordering_iff_preorder_antisymmetric {R X : Class} :
    IsOrderingOn R X ↔ IsPreorderOn R X ∧ IsAntisymmetricOn R X :=
  Iff.rfl

theorem ordering_is_preorder {R X : Class} (h : IsOrderingOn R X) : IsPreorderOn R X := h.1

theorem ordering_is_antisymmetric {R X : Class} (h : IsOrderingOn R X) : IsAntisymmetricOn R X := h.2

theorem preorder_antisymmetric_is_ordering {R X : Class}
    (hp : IsPreorderOn R X) (ha : IsAntisymmetricOn R X) : IsOrderingOn R X :=
  ⟨hp, ha⟩

end MkLib

