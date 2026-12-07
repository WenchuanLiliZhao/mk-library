/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/ms1gy94Frozhae51C0iBJ

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Orderings.Preorder
import MkLib.SetTheory.Definitions.RelationProperties.Antisymmetric

namespace MkLib

def IsOrderingOn (R X : Class) : Prop :=
  IsPreorderOn R X ∧ IsAntisymmetricOn R X

end MkLib

