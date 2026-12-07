/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/bdKnvkf1u-3JXsSYUC7Cr

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Relations.RelationFrom
import MkLib.SetTheory.Definitions.RelationProperties.Reflexive
import MkLib.SetTheory.Definitions.RelationProperties.Symmetric
import MkLib.SetTheory.Definitions.RelationProperties.Transitive

namespace MkLib

/--
  `R` is an equivalence relation on `X` iff `R` is a relation on `X`
  (i.e. from `X` to `X`) that is reflexive on `X`, symmetric, and transitive.

  Matches Definition ``equivalence relation'' in `the theory-node`.
-/
def IsEquivalenceOn (R X : Class) : Prop :=
  IsRelationFrom R X X ∧ IsReflexiveOn R X ∧ IsSymmetric R ∧ IsTransitive R

end MkLib
