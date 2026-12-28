---
aliases:
  - Axiom of Extensionality
  - axiom of extensionality
  - Extensionality
  - extensionality
type: axiom
lean:
  - lean/MkLib/SetTheory/Axioms/Extensionality.lean
status: reviewed
category: Set Theory
sub-category: Classes and Membership
update: 2026-12-22
---

## _Statement_

If two classes consist of exactly the same elements, then they are identical. In symbols,
$$
\forall X\, \forall Y\, \bigl(\forall z\,(z \in X \iff z \in Y) \implies X = Y\bigr).
$$

## _Remark_

### On the converse from the background logic

The converse, from $X = Y$ to agreement of membership, is the logic of equality, i.e.,
$$
X = Y \implies (\phi(X) \Rightarrow \phi(Y)),
$$
where $\phi$ is any formula.

### On identity, not on obtaining a class

The axiom says that a class is determined by its elements: if the same elements belong to $X$ and to $Y$, then $X = Y$. It does not produce a class, and it does not say by what means a class is obtained.

The following equalities are that axiom applied to the two classes named, not further rules. For any classes $x$ and $y$,
$$
\begin{aligned}
\Class{x, y} &= \Class{y, x}, \\
\Class{x, x} &= \Class{x}, \\
\Class{x, y, y} &= \Class{x, y}.
\end{aligned}
$$

In each, the two sides have the same members, since reordering a list or writing an entry twice does not change them, and the axiom gives the identity. Any two writings that admit the same elements are one class for the same reason.