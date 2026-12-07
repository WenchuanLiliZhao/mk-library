/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/GCL9SiHOKHkl63ir-roDm

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Classes.ClassUnion

namespace MkLib

/--
  Union: if $\mathcal{A}$ is an element, every class with the same members as $\bigcup \mathcal{A}$
  is an element.

  Matches the axiom of union in `the theory-node`.
-/
axiom union (A : Class) (hA : IsElement A) :
    ∀ U, (∀ w, w ∈ U ↔ w ∈ classUnion A) → IsElement U

/-- Corollary: $\bigcup \mathcal{A}$ is an element when $\mathcal{A}$ is. -/
theorem isElement_classUnion (A : Class) (hA : IsElement A) : IsElement (classUnion A) :=
  union A hA (classUnion A) fun _ => Iff.rfl

end MkLib
