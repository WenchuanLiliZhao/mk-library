---
aliases:
  - Inverse of an Injective Function
  - inverse of an injective function
  - Inverse of Injective
  - inverse of injective
type: theorem
lean:
  - lean/MkLib/SetTheory/Theorems/InverseOfInjective.lean
drafted: true
ready: true
reviewed: true
published: true
update: 2026-12-08
---

## _Statement_

If $f$ is an [[injective|injection]] from $X$ to $Y$, then the [[relation|inverse]] $f^{-1}$ is a function from the range of $f$ to $X$.

## _Proof_

The inverse relation $f^{-1}$ is a relation from the range of $f$ to $X$. Let $p \in f^{-1}$. By the definition of the [[relation|inverse relation]], $p = \Tuple{y, x}$ for some sets $x$ and $y$ with $\Tuple{x, y} \in f$. Since $f$ is a [[relation|relation]] from $X$ to $Y$, $\Tuple{x, y} \in X \times Y$, so, by the definition of the [[cartesian-product|Cartesian product]], $x \in X$ and $y \in Y$. By the definition of the [[relation|range]], $y \in \Ran(f)$. Hence, by the definition of the [[cartesian-product|Cartesian product]], $p = \Tuple{y, x}$ lies in $\Ran(f) \times X$.

The inverse relation $f^{-1}$ is a function. Suppose $\Tuple{y, x} \in f^{-1}$ and $\Tuple{y, x'} \in f^{-1}$. By the definition of the [[relation|inverse relation]] and of the [[function|value]], $f(x) = y$ and $f(x') = y$. Since $f$ is [[injective|injective]], $x = x'$.

The domain of $f^{-1}$ is the range of $f$. If $y \in \Ran(f)$, then $f(x) = y$ for some set $x$, so, by the definition of the [[relation|inverse relation]], $\Tuple{y, x} \in f^{-1}$, and therefore $y \in \Dom(f^{-1})$. If $y \in \Dom(f^{-1})$, then $\Tuple{y, x} \in f^{-1}$ for some set $x$, so $f(x) = y$ and, by the definition of the [[relation|range]], $y \in \Ran(f)$. The two classes have the same members, and by the [[axiom-of-extensionality|axiom of extensionality]] they are equal.

Thus $f^{-1}$ is a [[function|function from]] the range of $f$ to $X$.
