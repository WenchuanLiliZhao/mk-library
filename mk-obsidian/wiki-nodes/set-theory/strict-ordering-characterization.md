---
aliases:
  - Strict Ordering Characterization
  - strict ordering characterization
type: theorem
lean:
  - lean/MkLib/SetTheory/Theorems/StrictOrderingCharacterization.lean
status: ready
category: Set Theory
sub-category: Ordering
update: 2026-12-15
---

## _Statement_

For any $\prec$ and $X$, $\prec$ is a [[strict-ordering|strict ordering]] on $X$ if and only if $\prec$ is a [[relation|relation]] on $X$ that is [[antireflexive|antireflexive]] on $X$ and the [[induced-ordering|relation induced by]] $\prec$ on $X$ is an [[ordering|ordering]] on $X$.

## _Proof_

($\Rightarrow$) Suppose $\prec$ is a strict ordering on $X$.

**Claim: $\prec$ is a relation on $X$.** By the definition of a [[strict-ordering|strict ordering]], $\prec$ is a relation on $X$.

**Claim: $\prec$ is antireflexive on $X$.** By [[strict-ordering-is-antireflexive-and-transitive|strict ordering is antireflexive and transitive]], $\prec$ is antireflexive on $X$.

Let $R$ be the relation induced by $\prec$ on $X$.

**Claim: $R$ is a relation on $X$.** Every member of $R$ is an [[ordered-pair|ordered pair]] $\Tuple{x, y}$ with $x \in X$ and $y \in X$, by the definition of the [[induced-ordering|relation induced by]] $\prec$. By the definition of the [[cartesian-product|Cartesian product]], that pair lies in $X \times X$, so $R \subseteq X \times X$. By the definition of a [[relation|relation]], $R$ is a relation, and a relation $\subseteq X \times X$ is a relation on $X$.

**Claim: $R$ is the ordering induced by $\prec$ on $X$.** By the definition of the [[induced-ordering|relation induced by]] $\prec$, for all elements $x$ and $y$ of $X$, $\Tuple{x, y} \in R$ if and only if $\Tuple{x, y} \in \prec$ or $x = y$. By the notation $xRy$ of a [[relation|relation]], $xRy$ if and only if $\Tuple{x, y} \in R$, and $x \prec y$ if and only if $\Tuple{x, y} \in \prec$, so $xRy$ if and only if $x \prec y$ or $x = y$. Since $R$ and $\prec$ are relations on $X$, by the definition of the [[induced-ordering|ordering induced by]] $\prec$, $R$ is the ordering induced by $\prec$ on $X$.

**Claim: $R$ is an ordering on $X$.** By the [[ordering-characterization|ordering characterization]].

($\Leftarrow$) Suppose $\prec$ is a relation on $X$, $\prec$ is antireflexive on $X$, and the relation induced by $\prec$ on $X$ is an ordering on $X$. Let $R$ be that relation.

**Claim: $R$ is the ordering induced by $\prec$ on $X$.** Every member of $R$ is an ordered pair $\Tuple{x, y}$ with $x \in X$ and $y \in X$, by the definition of the [[induced-ordering|relation induced by]] $\prec$. By the definition of the [[cartesian-product|Cartesian product]], that pair lies in $X \times X$, so $R \subseteq X \times X$. By the definition of a [[relation|relation]], $R$ is a relation, and a relation $\subseteq X \times X$ is a relation on $X$. By the definition of the [[induced-ordering|relation induced by]] $\prec$, for all elements $x$ and $y$ of $X$, $\Tuple{x, y} \in R$ if and only if $\Tuple{x, y} \in \prec$ or $x = y$. By the notation $xRy$ of a [[relation|relation]], $xRy$ if and only if $\Tuple{x, y} \in R$, and $x \prec y$ if and only if $\Tuple{x, y} \in \prec$, so $xRy$ if and only if $x \prec y$ or $x = y$. Call this the inducing equivalence. Since $R$ and $\prec$ are relations on $X$, by the definition of the [[induced-ordering|ordering induced by]] $\prec$, $R$ is the ordering induced by $\prec$ on $X$.

**Claim: $\prec$ is [[asymmetric|asymmetric]] on $X$.** For each set $x$ and each set $y$, suppose $x \in X$, $y \in X$, $x \prec y$, and $y \prec x$. The inducing equivalence gives $xRy$ and $yRx$. By the definition of an [[ordering|ordering]], $R$ is [[antisymmetric|antisymmetric]] on $X$. By the definition of [[antisymmetric|antisymmetric]] on $X$, $x = y$. Then $x \prec x$, contrary to the definition of [[antireflexive|antireflexive]] on $X$. Thus $x \prec y$ excludes $y \prec x$. By the definition of [[asymmetric|asymmetric]], $\prec$ is asymmetric on $X$.

**Claim: $\prec$ is [[transitive|transitive]].** For each set $x$, each set $y$, and each set $z$, suppose $x \prec y$ and $y \prec z$. By the notation $xRy$ of a [[relation|relation]], $\Tuple{x, y} \in \prec$ and $\Tuple{y, z} \in \prec$. By the definition of a [[relation|relation]] on $X$, both pairs lie in $X \times X$. By the definition of the [[cartesian-product|Cartesian product]], $\Tuple{x, y} = \Tuple{x', y'}$ for some $x' \in X$ and some $y' \in X$, and $\Tuple{y, z} = \Tuple{u, z'}$ for some $u \in X$ and some $z' \in X$. By the [[ordered-pair-characterization|ordered pair characterization]], $x = x'$, $y = y'$, $y = u$, and $z = z'$, so $x$, $y$, and $z$ are elements of $X$. The inducing equivalence gives $xRy$ and $yRz$. By the definition of an [[ordering|ordering]], $R$ is a [[preorder|preorder]] on $X$. By the definition of a [[preorder|preorder]], $R$ is transitive. By the definition of [[transitive|transitive]], $xRz$. If $x = z$, then $yRx$, because $yRz$. Since $R$ is antisymmetric on $X$, by the definition of [[antisymmetric|antisymmetric]] on $X$, $x = y$, and then $x \prec x$, which contradicts that $\prec$ is antireflexive on $X$. Hence $x \ne z$. The inducing equivalence gives $x \prec z$ or $x = z$, and since $x \ne z$, one has $x \prec z$.

By the definition of a [[strict-ordering|strict ordering]], $\prec$ is a strict ordering on $X$.
