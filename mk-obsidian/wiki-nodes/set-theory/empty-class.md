---
aliases:
  - Empty Class
  - empty class
  - Empty
  - empty
type: definition
lean:
  - lean/MkLib/SetTheory/Definitions/Classes/EmptyClass.lean
status: reviewed
category: Set Theory
sub-category: Classes and Membership
update: 2026-12-22
---

## _Statement_

The _empty class_ $\emptyset$ is [[axiom-schema-of-class-comprehension|defined]] by
$$
\emptyset := \Class{x : x \ne x}.
$$

## _Verification_

The definition has no parameters. We verify that the class it names exists, and we then determine its members.

By the [[axiom-schema-of-class-comprehension|axiom schema of class-comprehension]], there exists a class $Y$ such that, for any class $x$, $x \in Y$ if and only if $x \ne x$ and $x$ is a set. The empty class is such a $Y$; i.e., for any class $x$,
$$
x \in \emptyset \iff (x \ne x \land \IsElement(x)).
$$
Since $x = x$ for any class $x$, the right-hand side of that equivalence holds for no class $x$. The empty class therefore has no member; i.e., for any class $x$,
$$
x \notin \emptyset.
$$

## _Remark_

### On the classes that have no member

The empty class is the only class that has no member; i.e., for any class $X$,
$$
X = \emptyset \iff \forall x\,(x \notin X).
$$
If $X = \emptyset$, then $X$ has no member, since $\emptyset$ has none. Conversely, if $X$ has no member, then $X$ and $\emptyset$ have the same members, and $X = \emptyset$ by the [[axiom-of-extensionality|axiom of extensionality]].