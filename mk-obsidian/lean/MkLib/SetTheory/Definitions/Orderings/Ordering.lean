/-
  mklib:link node=wiki-nodes/set-theory/ordering.md
-/

import MkLib.SetTheory.Definitions.Orderings.Preorder
import MkLib.SetTheory.Definitions.RelationProperties.Antisymmetric

namespace MkLib

def IsOrderingOn (R X : Class) : Prop :=
  IsPreorderOn R X ∧ IsAntisymmetricOn R X

end MkLib

