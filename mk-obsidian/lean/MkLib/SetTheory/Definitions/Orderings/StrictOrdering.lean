/-
  mklib:link node=wiki-nodes/set-theory/strict-ordering.md
-/

import MkLib.SetTheory.Definitions.Relations.RelationFrom
import MkLib.SetTheory.Definitions.RelationProperties.Asymmetric
import MkLib.SetTheory.Definitions.RelationProperties.Transitive

namespace MkLib

def IsStrictOrderingOn (R X : Class) : Prop :=
  IsRelationFrom R X X ∧ IsAsymmetricOn R X ∧ IsTransitive R X

end MkLib

