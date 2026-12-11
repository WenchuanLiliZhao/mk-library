---
aliases:
  - Function Whose Domain Is a Set Is a Set
  - function whose domain is a set is a set
  - Functions Whose Domains Are Sets Are Sets
  - functions whose domains are sets are sets
type: theorem
lean:
  - lean/MkLib/SetTheory/Theorems/FunctionOnSetIsElement.lean
drafted: true
ready: true
reviewed: false
published: false
update: 2026-12-11
---

## _Statement_

If $f$ is a [[function|function]] between a set $X$ and a class $Y$ whose domain is $X$, then $f$ is a set.

## _Proof_

Let $f$ be a function between a set $X$ and a class $Y$ whose domain is $X$. By the definition of a [[function|function]] between $X$ and $Y$ whose domain is $X$, $f$ is a function, the [[relation|domain]] of $f$ is $X$, and $f$ is a relation between $X$ and $Y$. The [[replacement-theorem|replacement theorem]] therefore gives that the range of $f$ is a set. Since $X$ and $\Ran(f)$ are sets, the theorem that a [[cartesian-product-is-a-set|Cartesian product is a set]] gives that $X \times \Ran(f)$ is a set.

Let $p \in f$. Since $f$ is a [[relation|relation]] between $X$ and $Y$, one has $p \in X \times Y$. By the definition of the [[cartesian-product|Cartesian product]], $p = \Tuple{x, y}$ for sets $x \in X$ and $y \in Y$. Since $p \in f$, the [[ordered-pair|ordered pair]] $\Tuple{x, y}$ lies in $f$. By the definition of the [[relation|range]], $y \in \Ran(f)$, so $p \in X \times \Ran(f)$. Thus $f$ is a subclass of $X \times \Ran(f)$. The [[subset-of-a-set|subset theorem]] gives that $f$ is a set.
