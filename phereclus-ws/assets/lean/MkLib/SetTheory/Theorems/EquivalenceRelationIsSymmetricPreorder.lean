/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/15c7UojTtwNWqtIxoW9Qt

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.RelationProperties.EquivalenceRelation
import MkLib.SetTheory.Definitions.Orderings.Preorder
import MkLib.SetTheory.Definitions.RelationProperties.Symmetric

namespace MkLib

theorem equivalence_iff_symmetric_preorder {R X : Class} :
    IsEquivalenceOn R X ↔ IsPreorderOn R X ∧ IsSymmetric R := by
  constructor
  · intro h
    exact ⟨⟨h.1, h.2.1, h.2.2.2⟩, h.2.2.1⟩
  · intro h
    exact ⟨h.1.1, h.1.2.1, h.2, h.1.2.2⟩

theorem equivalence_is_preorder {R X : Class} (h : IsEquivalenceOn R X) : IsPreorderOn R X :=
  equivalence_iff_symmetric_preorder.mp h |>.1

theorem symmetric_preorder_is_equivalence {R X : Class}
    (hp : IsPreorderOn R X) (hs : IsSymmetric R) : IsEquivalenceOn R X :=
  equivalence_iff_symmetric_preorder.mpr ⟨hp, hs⟩

end MkLib

