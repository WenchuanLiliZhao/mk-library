/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/ms1gy94Frozhae51C0iBJ
-/

import MkLib.SetTheory.Definitions.Orderings.Preorder
import MkLib.SetTheory.Definitions.RelationProperties.Antisymmetric

namespace MkLib

def IsOrderingOn (R X : Class) : Prop :=
  IsPreorderOn R X ∧ IsAntisymmetricOn R X

end MkLib

