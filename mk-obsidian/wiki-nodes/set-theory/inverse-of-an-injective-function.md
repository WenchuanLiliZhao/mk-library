---
aliases:
  - Inverse of an Injective Function
  - inverse of an injective function
  - Inverse of Injective
  - inverse of injective
type: theorem
lean:
  - lean/MkLib/SetTheory/Theorems/InverseOfInjective.lean
status: reviewed
category: Set Theory
sub-category: Functions
update: 2026-12-13
---

## _Statement_

Let $f \subseteq X \times Y$ be an [[injective|injective]] [[function|function]] whose [[relation|domain]] is $X$. Then the inverse $f^{-1}$ is a relation, the domain of $f^{-1}$ equals the range of $f$, the domain of $f$ equals the range of $f^{-1}$, and $f^{-1}$ is injective.

## _Proof_

**Claim: $f^{-1}$ is a relation.** By the definition of a [[function|function]] $\subseteq X \times Y$, $f$ is a relation $\subseteq X \times Y$. By the definition of the [[relation|inverse relation]] and of the [[cartesian-product|Cartesian product]], $f^{-1} \subseteq Y \times X$. By the definition of a [[relation|relation]], $f^{-1}$ is a relation.

**Claim: $\Dom(f^{-1}) = \Ran(f)$.** For every set $x$ and every set $y$, $\Tuple{x, y} \in f$ if and only if $\Tuple{y, x} \in f^{-1}$, by the [[inverse-relation-characterization|inverse relation characterization]]. An element therefore lies in $\Ran(f)$ if and only if it lies in $\Dom(f^{-1})$, by the definition of the [[relation|range]] and of the domain. By the [[axiom-of-extensionality|axiom of extensionality]], $\Dom(f^{-1}) = \Ran(f)$.

**Claim: $\Dom(f) = \Ran(f^{-1})$.** By that equivalence and by the definition of the [[relation|domain]] and of the range, an element lies in $\Dom(f)$ if and only if it lies in $\Ran(f^{-1})$. By the [[axiom-of-extensionality|axiom of extensionality]], $\Dom(f) = \Ran(f^{-1})$.

**Claim: $f^{-1}$ is a function.** Let $y$, $x$, and $x'$ be sets, and suppose $\Tuple{y, x} \in f^{-1}$ and $\Tuple{y, x'} \in f^{-1}$. By the [[inverse-relation-characterization|inverse relation characterization]], $\Tuple{x, y} \in f$ and $\Tuple{x', y} \in f$. Since $f$ is an [[injective|injection]], $x = x'$. Thus, for each set $y$, there is at most one set $x$ such that $\Tuple{y, x} \in f^{-1}$, which is the defining property of a [[function|function]].

**Claim: $f^{-1}$ is injective.** By the preceding claim, $f^{-1}$ is a function. Let $y$ and $y'$ be elements of the domain of $f^{-1}$, and suppose $f^{-1}(y) = f^{-1}(y')$. Let $x$ be that common value. By the definition of the [[function|value]], $\Tuple{y, x} \in f^{-1}$ and $\Tuple{y', x} \in f^{-1}$. By the [[inverse-relation-characterization|inverse relation characterization]], $\Tuple{x, y} \in f$ and $\Tuple{x, y'} \in f$. Since $f$ is a [[function|function]], $y = y'$. By the definition of an [[injective|injection]], $f^{-1}$ is injective.
