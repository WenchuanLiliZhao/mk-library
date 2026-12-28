---
aliases:
  - Strict Ordering Characterization
  - strict ordering characterization
type: theorem
lean:
  - lean/MkLib/SetTheory/Theorems/StrictOrderingCharacterization.lean
status: reviewed
category: Set Theory
sub-category: Ordering
update: 2026-12-22
---

## _Statement_

For any classes ${\prec}$ and $X$, ${\prec}$ is a [[strict-ordering|strict ordering]] on $X$ if and only if ${\prec}$ is a [[relation|relation]] on $X$ that is [[antireflexive|antireflexive]] on $X$ and the [[induced-relation|relation induced by]] ${\prec}$ on $X$ is an [[ordering|ordering]] on $X$.

## _Proof_

($\Rightarrow$) Suppose ${\prec}$ is a strict ordering on $X$.

**Claim: ${\prec}$ is a relation on $X$.** By the definition of a [[strict-ordering|strict ordering]], ${\prec}$ is a relation on $X$.

**Claim: ${\prec}$ is antireflexive on $X$.** By [[strict-ordering-is-antireflexive-and-transitive|strict ordering is antireflexive and transitive]], ${\prec}$ is antireflexive on $X$.

**Claim: the relation induced by ${\prec}$ on $X$ is an ordering on $X$.** By [[relation-induced-by-a-strict-ordering-is-an-ordering|relation induced by a strict ordering is an ordering]].

($\Leftarrow$) Suppose ${\prec}$ is a relation on $X$, ${\prec}$ is antireflexive on $X$, and the relation induced by ${\prec}$ on $X$ is an ordering on $X$. Let $R$ be that relation.

**Claim: for each $x, y \in X$, $xRy$ if and only if $x \prec y$ or $x = y$.** By the definition of the [[induced-relation|relation induced by]] ${\prec}$, for each $x, y \in X$, $\Tuple{x, y} \in R$ if and only if $\Tuple{x, y} \in {\prec}$ or $x = y$. By the notation $xRy$ of a [[relation|relation]], $xRy$ if and only if $\Tuple{x, y} \in R$, and $x \prec y$ if and only if $\Tuple{x, y} \in {\prec}$, so $xRy$ if and only if $x \prec y$ or $x = y$. Call this the inducing equivalence.

**Claim: ${\prec}$ is [[asymmetric|asymmetric]] on $X$.** For each $x, y \in X$, suppose $x \prec y$ and $y \prec x$. The inducing equivalence gives $xRy$ and $yRx$. By the definition of an [[ordering|ordering]], $R$ is [[antisymmetric|antisymmetric]] on $X$. By the definition of [[antisymmetric|antisymmetric]] on $X$, $x = y$. Then $x \prec x$, contrary to the definition of [[antireflexive|antireflexive]] on $X$. Thus $x \prec y$ excludes $y \prec x$. By the definition of [[asymmetric|asymmetric]], ${\prec}$ is asymmetric on $X$.

**Claim: ${\prec}$ is [[transitive|transitive]].** For any sets $x$, $y$, and $z$, suppose $x \prec y$ and $y \prec z$. Since ${\prec}$ is a relation on $X$, $x$, $y$, and $z$ are elements of $X$, by the definition of the [[cartesian-product|Cartesian product]] and by the [[ordered-pair-characterization|ordered pair characterization]]. The inducing equivalence gives $xRy$ and $yRz$. By the definition of an [[ordering|ordering]], $R$ is a [[preorder|preorder]] on $X$. By the definition of a [[preorder|preorder]], $R$ is transitive. By the definition of [[transitive|transitive]], $xRz$. If $x = z$, then $yRx$, because $yRz$. Since $R$ is antisymmetric on $X$, by the definition of [[antisymmetric|antisymmetric]] on $X$, $x = y$, and then $x \prec x$, which contradicts that ${\prec}$ is antireflexive on $X$. Hence $x \ne z$. The inducing equivalence gives $x \prec z$ or $x = z$, and since $x \ne z$, one has $x \prec z$.

By the definition of a [[strict-ordering|strict ordering]], ${\prec}$ is a strict ordering on $X$.
