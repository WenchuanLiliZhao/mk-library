---
aliases:
  - Function on a Set Is a Set
  - function on a set is a set
  - Functions on a Set Are Sets
  - functions on a set are sets
type: theorem
lean:
  - lean/MkLib/SetTheory/Theorems/FunctionOnSetIsElement.lean
drafted: true
ready: true
reviewed: false
published: false
update: 2026-12-08
---

## _Statement_

If $f$ is a [[function|function from]] a set $X$ to a class $Y$, then $f$ is a set; i.e.,
$$
\forall f \forall X \forall Y\, \bigl( ((f : X \to Y) \land \IsElement(X)) \implies \IsElement(f) \bigr).
$$

## _Proof_

Let $f : X \to Y$, where $X$ is a set. By the definition of a [[function|function from]] $X$ to $Y$, $f$ is a function, the [[relation|domain]] of $f$ is $X$, and $f$ is a relation from $X$ to $Y$. The [[replacement-theorem|replacement theorem]] therefore gives that the range of $f$ is a set. Since $X$ and $\Ran(f)$ are sets, the theorem that a [[cartesian-product-is-a-set|Cartesian product is a set]] gives that $X \times \Ran(f)$ is a set.

Let $p \in f$. Since $f$ is a [[relation|relation]] from $X$ to $Y$, one has $p \in X \times Y$. By the definition of the [[cartesian-product|Cartesian product]], $p = \Tuple{x, y}$ for sets $x \in X$ and $y \in Y$. Since $p \in f$, the [[ordered-pair|ordered pair]] $\Tuple{x, y}$ lies in $f$. By the definition of the [[relation|range]], $y \in \Ran(f)$, so $p \in X \times \Ran(f)$. Thus $f$ is a subclass of $X \times \Ran(f)$. The [[subset-of-a-set|subset theorem]] gives that $f$ is a set.
