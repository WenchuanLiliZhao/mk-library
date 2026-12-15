---
aliases:
  - Cartesian Product Is a Set
  - Cartesian product is a set
  - cartesian product is a set
  - Cartesian Products Are Sets
  - Cartesian products are sets
  - cartesian products are sets
type: theorem
lean:
  - lean/MkLib/SetTheory/Theorems/CartesianProductIsElement.lean
status: ready
category: Set Theory
sub-category: Limitation of size
update: 2026-12-08
---

## _Statement_

If $X$ and $Y$ are sets, then their [[cartesian-product|Cartesian product]] is a set; i.e.,
$$
\forall X \forall Y\, \bigl( (\IsElement(X) \land \IsElement(Y)) \implies \IsElement(X \times Y) \bigr).
$$

## _Proof_

The [[axiom-of-pairing|axiom of pairing]] gives that $\Class{X, Y}$ is a set. By the [[axiom-of-union|axiom of union]], the [[union|union]] of the members of $\Class{X, Y}$ is a set. A set belongs to $\bigcup \Class{X, Y}$ if and only if it belongs to $X$ or to $Y$: the definition of [[union|union]] places in that class the members of the members of $\Class{X, Y}$, and a set belongs to $\Class{X, Y}$ if and only if it equals $X$ or $Y$.

The [[axiom-of-power-set|axiom of power set]], applied to this union and then to its [[power-class|power class]], gives that
$$
\Power{\Power{\bigcup \Class{X, Y}}}
$$
is a set.

The Cartesian product $X \times Y$ is a subclass of that power class. Let $p \in X \times Y$. By the definition of the [[cartesian-product|Cartesian product]], $p = \Tuple{x, y}$ for sets $x \in X$ and $y \in Y$. By the definition of the [[ordered-pair|ordered pair]], the members of $p$ are $\Class{x}$ and $\Class{x, y}$.

If $z \in \Class{x}$, then $z = x$, and $x \in X$, so $z$ belongs to the union. If $z \in \Class{x, y}$, then $z = x$ or $z = y$, so again $z$ belongs to the union. Thus $\Class{x}$ and $\Class{x, y}$ are subclasses of $\bigcup \Class{X, Y}$. The [[axiom-of-pairing|axiom of pairing]] gives that $\Class{x, x}$ and $\Class{x, y}$ are sets. By the [[axiom-of-extensionality|axiom of extensionality]], $\Class{x} = \Class{x, x}$, so $\Class{x}$ is a set. Both therefore belong to the power class of the union, by the definition of the [[power-class|power class]]. Every member of $p$ therefore lies in that power class, and $p$ is a subclass of it. Since an [[ordered-pair-is-a-set|ordered pair is a set]], $p$ is a set, and hence
$$
p \in \Power{\Power{\bigcup \Class{X, Y}}}.
$$

Thus $X \times Y$ is a subclass of that power class. The [[subset-of-a-set|subset theorem]] gives that $X \times Y$ is a set.
