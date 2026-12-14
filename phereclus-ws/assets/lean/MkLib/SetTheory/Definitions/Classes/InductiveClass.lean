/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/4SmJoiYN8GjA5z5efi8W_

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Classes.EmptyClass
import MkLib.SetTheory.Definitions.Recursion.SuccessorFunction

namespace MkLib

/--
  `X` is inductive iff $\emptyset \in X$ and $\successor(x) \in X$ for every $x \in X$.

  Matches Definition ``inductive class'' in `the theory-node`.
-/
abbrev IsInductiveClass (X : Class) : Prop :=
  ∅ ∈ X ∧
  ∀ x (hx : x ∈ X), succMk x (mem_implies_isElement x X hx) ∈ X

end MkLib
