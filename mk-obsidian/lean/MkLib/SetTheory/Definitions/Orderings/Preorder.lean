/-
  mklib:link node=wiki-nodes/set-theory/preorder.md
-/

import MkLib.SetTheory.Definitions.Relations.RelationFrom
import MkLib.SetTheory.Definitions.RelationProperties.Reflexive
import MkLib.SetTheory.Definitions.RelationProperties.Transitive

namespace MkLib

def IsPreorderOn (R X : Class) : Prop :=
  IsRelationFrom R X X ∧ IsReflexiveOn R X ∧ IsTransitive R X

end MkLib

