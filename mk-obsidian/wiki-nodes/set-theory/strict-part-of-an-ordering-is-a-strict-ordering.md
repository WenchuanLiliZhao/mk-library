---
aliases:
  - Strict Part of an Ordering Is a Strict Ordering
  - strict part of an ordering is a strict ordering
  - Strict Ordering Induced by
  - strict ordering induced by
  - Strict Orderings Induced by
  - strict orderings induced by
  - Induced Strict Ordering
  - induced strict ordering
  - Induced Strict Orderings
  - induced strict orderings
type: theorem
lean:
  - lean/MkLib/SetTheory/Theorems/StrictPartOfOrderingIsStrictOrdering.lean
status: reviewed
category: Set Theory
sub-category: Ordering
update: 2026-12-27
---

## _Statement_

For any class $X$, let $R$ be an [[ordering|ordering]] on $X$. Then the [[strict-part|strict part]] of $R$ on $X$ is a [[strict-ordering|strict ordering]] on $X$.

## _Convention_

By this theorem, for any classes ${\preceq}$ and $X$, if ${\preceq}$ is an ordering on $X$, the strict part of ${\preceq}$ on $X$ is a strict ordering on $X$; it is called the _strict ordering induced by_ ${\preceq}$ on $X$, or the _induced strict ordering_ when ${\preceq}$ and $X$ are understood, and it is written ${\prec}$. In the same way, for any class $X$, when an ordering on $X$ is written ${\le}$, the strict ordering induced by it on $X$ is written ${<}$.

## _Proof_

Let ${\prec}$ be the strict part of $R$ on $X$. By the definition of the [[strict-part|strict part]] and by the notation $xRy$ of a [[relation|relation]], every member of ${\prec}$ is an [[ordered-pair|ordered pair]] $\Tuple{x, y}$ with $x \in X$, $y \in X$, $xRy$, and $x \ne y$, and for each $x, y \in X$, the membership law of ${\prec}$ is
$$
x \prec y \iff (xRy \land x \ne y).
$$

**Claim: ${\prec}$ is a relation on $X$.** Every member of ${\prec}$ is an ordered pair of elements of $X$, so, by the definition of the [[cartesian-product|Cartesian product]], it lies in $X \times X$. Thus ${\prec} \subseteq X \times X$, and, by the definition of a [[relation|relation]], ${\prec}$ is a relation on $X$.

**Claim: ${\prec}$ is [[asymmetric|asymmetric]] on $X$.** Let $x, y \in X$, and suppose $x \prec y$ and $y \prec x$. The membership law gives $xRy$, $x \ne y$, and $yRx$. By the definition of an [[ordering|ordering]], $R$ is [[antisymmetric|antisymmetric]] on $X$, so $x = y$, which contradicts $x \ne y$.

**Claim: ${\prec}$ is [[transitive|transitive]].** For any sets $x$, $y$, and $z$, suppose $x \prec y$ and $y \prec z$. Every member of ${\prec}$ is an ordered pair of elements of $X$, so, by the [[ordered-pair-characterization|ordered pair characterization]], $x$, $y$, and $z$ are elements of $X$, and the membership law gives $xRy$, $x \ne y$, and $yRz$. By the definition of an [[ordering|ordering]], $R$ is a [[preorder|preorder]] on $X$, and by the definition of a [[preorder|preorder]], $R$ is transitive, so $xRz$. If $x = z$, then $yRx$, since $yRz$ and $x = z$, and since $R$ is [[antisymmetric|antisymmetric]] on $X$, $x = y$, which contradicts $x \ne y$. Hence $x \ne z$, and the membership law gives $x \prec z$.

By the definition of a [[strict-ordering|strict ordering]], ${\prec}$ is a strict ordering on $X$.
