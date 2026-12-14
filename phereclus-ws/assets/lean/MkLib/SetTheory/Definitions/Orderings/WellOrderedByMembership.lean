/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/btSmaew3KjmovZcGe_KfJ

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Relations.MembershipRelationOn
import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Definitions.Orderings.StrictOrdering
import MkLib.SetTheory.Definitions.Orderings.WellFounded
import MkLib.MemImpliesIsElement

namespace MkLib

def IsStrictTotalOrderingOn (R X : Class) : Prop :=
  IsStrictOrderingOn R X ∧
  ∀ ⦃x y⦄ (hxX : x ∈ X) (hyX : y ∈ X), x ≠ y →
    let hx := mem_implies_isElement x X hxX
    let hy := mem_implies_isElement y X hyX
    orderedPair x y hx hy ∈ R ∨ orderedPair y x hy hx ∈ R

def IsWellOrderedByMembershipOn (X : Class) : Prop :=
  IsStrictOrderingOn (membershipRelationOn X) X ∧
  IsStrictTotalOrderingOn (membershipRelationOn X) X ∧
  IsWellFoundedOn (membershipRelationOn X) X

end MkLib
