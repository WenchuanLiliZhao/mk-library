/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/byK6x1tksk-RJqEctOa4I

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Classes.EmptyClass

namespace MkLib

/--
  Foundation (regularity): every nonempty class has a member disjoint from it.

  Matches the axiom of foundation in `the theory-node`.
-/
axiom foundation (x : Class) (hn : x ≠ emptyClass) :
    ∃ y, y ∈ x ∧ ∀ w, w ∈ y → w ∉ x

/--
  $\in$-induction on elements: if $\varphi$ holds of $z$ whenever it holds of every member of $z$,
  then $\varphi$ holds of every element.

  Interderivable with `foundation` in MK; stated explicitly for arguments such as
  $\power{X} = X \Rightarrow X = \universe$.
-/
axiom epsilon_induction {φ : Class → Prop}
    (h : ∀ z, IsElement z → (∀ w, w ∈ z → φ w) → φ z) :
    ∀ z, IsElement z → φ z

end MkLib
