/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/Y8W0SQ9iAWb2B_jtWMpT3

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.Primitives

namespace MkLib

/--
  A class $X$ is transitive iff every element of $X$ is a subclass of $X$:
  $x \in X \Rightarrow x \subseteq X$.
-/
abbrev IsTransitiveClass (X : Class) : Prop :=
  ∀ x, x ∈ X → ∀ z, z ∈ x → z ∈ X

end MkLib
