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
reviewed: false
published: false
update: 2026-12-11
---

## _Statement_

If $f$ is an [[injective|injection]] from $X$ to $Y$, then the [[relation|inverse]] $f^{-1}$ is a function from the range of $f$ to $X$.

## _Proof_

**Claim: $f^{-1}$ is a subclass of $Y \times X$.** Since $f$ is an injection from $X$ to $Y$, the definition of a [[function|function from]] gives that $f$ is a [[relation|relation]] from $X$ to $Y$, and therefore $f \subseteq X \times Y$. By the definition of the [[relation|inverse relation]] and of the [[cartesian-product|Cartesian product]], $f^{-1} \subseteq Y \times X$.

**Claim: $f^{-1}$ is a function.** Suppose $\Tuple{y, x} \in f^{-1}$ and $\Tuple{y, x'} \in f^{-1}$. By the definition of the [[relation|inverse relation]] and of the [[function|value]], $f(x) = y$ and $f(x') = y$. Since $f$ is [[injective|injective]], $x = x'$.

**Claim: $\Dom(f^{-1}) = \Ran(f)$.** If $y \in \Ran(f)$, then $f(x) = y$ for some set $x$, so, by the definition of the [[relation|inverse relation]], $\Tuple{y, x} \in f^{-1}$, and therefore $y \in \Dom(f^{-1})$. If $y \in \Dom(f^{-1})$, then $\Tuple{y, x} \in f^{-1}$ for some set $x$, so $f(x) = y$ and, by the definition of the [[relation|range]], $y \in \Ran(f)$. The two classes have the same members, and by the [[axiom-of-extensionality|axiom of extensionality]] they are equal.

Let $\Tuple{y, x} \in f^{-1}$. By the definition of the [[relation|domain]] and the equality $\Dom(f^{-1}) = \Ran(f)$, one has $y \in \Ran(f)$. Since $f^{-1} \subseteq Y \times X$, the definition of the [[cartesian-product|Cartesian product]] gives $x \in X$, so $\Tuple{y, x} \in \Ran(f) \times X$. Hence $f^{-1} \subseteq \Ran(f) \times X$. Together with the two preceding claims, the definition of a [[function|function from]] gives that $f^{-1}$ is a function from the range of $f$ to $X$.
