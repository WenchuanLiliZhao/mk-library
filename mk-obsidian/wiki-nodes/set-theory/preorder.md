---
aliases:
  - Preorder
  - preorder
  - Preorders
  - preorders
  - Quasi-order
  - quasi-order
  - Quasi-orders
  - quasi-orders
type: definition
lean:
  - lean/MkLib/SetTheory/Definitions/Orderings/Preorder.lean
status: reviewed
category: Set Theory
sub-category: Ordering
update: 2026-12-22
---

## _Statement_

For any class $X$, let $R$ be a [[relation|relation]] on $X$. Then $R$ is a _preorder_ (or _quasi-order_) on $X$ if and only if $R$ is [[reflexive|reflexive]] on $X$ and [[transitive|transitive]].

## _Remark_

### A preorder that is not an ordering

Let $X = \Class{0, 1, 2, \ldots, 11}$ in a picture of the informal arithmetic of the natural numbers. Let $f \subseteq (X \times X) \times X$ be the [[function|function]] whose domain is $X \times X$ and which, for each $x, y \in X$, takes the value
$$
f(x, y) = x + y - 12n,
$$
where $n$ is the greatest natural number such that $x + y - 12n \ge 0$; since $0 \le x + y \le 22$, that $n$ is $0$ or $1$, and $f(x, y)$ is an element of $X$.

Let ${\preceq} \subseteq X \times X$ be the relation such that, for each $x, y \in X$,
$$
x \preceq y \iff \exists z\,(z \in X \land f(x, z) = y).
$$

Then $x \preceq y$ for each $x, y \in X$. If $y \ge x$, then $0 \le y - x \le 11$, so $z = y - x$ is an element of $X$, and $x + z = y \le 11$, so $f(x, z) = y$. If $y < x$, then $0 \le y \le x - 1$ and $x \le 11$, so $z = 12 + y - x$ satisfies $1 \le z \le 11$ and is an element of $X$; also $x + z = y + 12$, and the greatest such $n$ is $1$, so $f(x, z) = y$. Hence, for each $x, y \in X$, $x \preceq y$. The relation is therefore reflexive on $X$. It is transitive, since $x \preceq z$ whenever $x \preceq y$ and $y \preceq z$. Hence ${\preceq}$ is a preorder on $X$.

$f(0, 1) = 1$ and $f(1, 11) = 0$, so $0 \preceq 1$ and $1 \preceq 0$, while $0 \ne 1$. Therefore ${\preceq}$ is not [[antisymmetric|antisymmetric]] on $X$, and not an [[ordering|ordering]] on $X$.

### An equivalence relation is a symmetric preorder

For any class $X$, let $R$ be a relation on $X$. Then $R$ is an [[equivalence-relation|equivalence relation]] on $X$ if and only if $R$ is a preorder on $X$ and $R$ is [[symmetric|symmetric]], by the definition of an [[equivalence-relation|equivalence relation]] and by the definition of a preorder.

In the remark “A preorder that is not an ordering”, ${\preceq} \subseteq X \times X$, $x \preceq y$ for each $x, y \in X$, and ${\preceq}$ is a preorder on $X$. Whenever $x \preceq y$, the condition ${\preceq} \subseteq X \times X$ gives $x \in X$ and $y \in X$, and therefore $y \preceq x$. Hence ${\preceq}$ is symmetric, and ${\preceq}$ is an equivalence relation on $X$.