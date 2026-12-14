/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/jqqQ0pK0ph7ysb37K0R6_

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Relations.RelationFrom
import MkLib.SetTheory.Definitions.RelationProperties.Asymmetric
import MkLib.SetTheory.Definitions.RelationProperties.Transitive

namespace MkLib

def IsStrictOrderingOn (R X : Class) : Prop :=
  IsRelationFrom R X X ∧ IsAsymmetricOn R X ∧ IsTransitive R

end MkLib

