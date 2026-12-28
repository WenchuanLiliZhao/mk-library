---
aliases:
  - Relation Induced by a Strict Ordering Is an Ordering
  - relation induced by a strict ordering is an ordering
  - Ordering Induced by
  - ordering induced by
  - Orderings Induced by
  - orderings induced by
  - Induced Ordering
  - induced ordering
  - Induced Orderings
  - induced orderings
type: theorem
lean:
  - lean/MkLib/SetTheory/Theorems/RelationInducedByStrictOrderingIsOrdering.lean
status: reviewed
category: Set Theory
sub-category: Ordering
update: 2026-12-27
---

## _Statement_

For any class $X$, let ${\prec}$ be a [[strict-ordering|strict ordering]] on $X$. Then the [[induced-relation|relation induced by]] ${\prec}$ on $X$ is an [[ordering|ordering]] on $X$.

## _Convention_

By this theorem, for any classes ${\prec}$ and $X$, if ${\prec}$ is a strict ordering on $X$, the relation induced by ${\prec}$ on $X$ is an ordering on $X$; it is called the _ordering induced by_ ${\prec}$ on $X$, or the _induced ordering_ when ${\prec}$ and $X$ are understood, and it is written ${\preceq}$. In the same way, for any class $X$, when a strict ordering on $X$ is written ${<}$, the ordering induced by it on $X$ is written ${\le}$.

## _Proof_

Let $R$ be the relation induced by ${\prec}$ on $X$. By the definition of the [[induced-relation|relation induced by]] ${\prec}$ and by the notation $xRy$ of a [[relation|relation]], every member of $R$ is an [[ordered-pair|ordered pair]] $\Tuple{x, y}$ with $x \in X$ and $y \in X$, and for each $x, y \in X$,
$$
xRy \iff (x \prec y \lor x = y).
$$
Call this the inducing equivalence.

**Claim: $R$ is a relation on $X$.** Every member of $R$ is an ordered pair of elements of $X$, so, by the definition of the [[cartesian-product|Cartesian product]], it lies in $X \times X$. Thus $R \subseteq X \times X$. By the definition of a [[relation|relation]], $R$ is a relation, and a relation $\subseteq X \times X$ is a relation on $X$.

**Claim: $R$ is [[reflexive|reflexive]] on $X$.** For each $x \in X$, $x = x$, so the inducing equivalence gives $xRx$.

**Claim: $R$ is [[transitive|transitive]].** For any sets $x$, $y$, and $z$, suppose $xRy$ and $yRz$. Since $R$ is a relation on $X$, by the definition of the [[cartesian-product|Cartesian product]] and by the [[ordered-pair-characterization|ordered pair characterization]], $x$, $y$, and $z$ are elements of $X$. The inducing equivalence divides the hypothesis into four cases. If $x \prec y$ and $y \prec z$, then, by the definition of a [[strict-ordering|strict ordering]], ${\prec}$ is transitive, so $x \prec z$, and the inducing equivalence gives $xRz$. If $x \prec y$ and $y = z$, then $x \prec z$, and the inducing equivalence gives $xRz$. If $x = y$ and $y \prec z$, then $x \prec z$, and the inducing equivalence gives $xRz$. If $x = y$ and $y = z$, then $x = z$, and the inducing equivalence gives $xRz$.

**Claim: $R$ is [[antisymmetric|antisymmetric]] on $X$.** Suppose $x, y \in X$, $xRy$, and $yRx$. The inducing equivalence applied to $xRy$ gives $x \prec y$ or $x = y$. If $x = y$, the claim holds. If $x \prec y$, the same equivalence applied to $yRx$ gives $y \prec x$ or $y = x$. By the definition of a [[strict-ordering|strict ordering]], ${\prec}$ is [[asymmetric|asymmetric]] on $X$. By the definition of [[asymmetric|asymmetric]], $y \prec x$ is excluded, and hence $y = x$.

By the definition of a [[preorder|preorder]], $R$ is a preorder on $X$, and by the definition of an [[ordering|ordering]], $R$ is an ordering on $X$.
