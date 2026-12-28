---
aliases:
  - Empty Class Subclass
  - empty class subclass
type: theorem
lean:
  - lean/MkLib/SetTheory/Definitions/Classes/EmptyClassSubclass.lean
status: reviewed
category: Set Theory
sub-category: Classes and Membership
update: 2026-12-22
---

## _Statement_

The [[empty-class|empty class]] is the subclass of all classes; i.e.,
$$
\forall X\, (\emptyset \subseteq X).
$$

## _Proof_

By the definition of the [[empty-class|empty class]], for any class $x$,
$$
x \in \emptyset \iff (x \ne x \land \IsElement(x)).
$$

No class $x$ satisfies $x \ne x$, so no class belongs to $\emptyset$. For any class $X$, $\emptyset \subseteq X$.
