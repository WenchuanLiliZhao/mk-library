/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/ZFGamjEH1O1z52Y_l0PF-

  Coverage failed. The body claims that when X is a set the pair of X and the relation is a
  totally ordered set. IsTotalOrderingOn states only that a relation and a class satisfy
  IsOrderingOn and connectedness. The body defines a strict total ordering. IsTotalOrderingOn
  conjoins the reflexive notion IsOrderingOn with connectedness. The coverage review is stale:
  the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Orderings.Ordering
import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.MemImpliesIsElement

namespace MkLib

def IsConnectedOn (R X : Class) : Prop :=
  ∀ ⦃x y⦄ (hxX : x ∈ X) (hyX : y ∈ X), x ≠ y →
    let hx := mem_implies_isElement x X hxX
    let hy := mem_implies_isElement y X hyX
    orderedPair x y hx hy ∈ R ∨ orderedPair y x hy hx ∈ R

def IsTotalOrderingOn (R X : Class) : Prop :=
  IsOrderingOn R X ∧ IsConnectedOn R X

end MkLib

