/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/8DXqxbffUOlNk0NyG3Ub_

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Relations.RelationFrom
import MkLib.SetTheory.Definitions.RelationProperties.Reflexive
import MkLib.SetTheory.Definitions.RelationProperties.Transitive

namespace MkLib

def IsPreorderOn (R X : Class) : Prop :=
  IsRelationFrom R X X ∧ IsReflexiveOn R X ∧ IsTransitive R

end MkLib

