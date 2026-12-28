---
aliases:
  - Ordering Characterization
  - ordering characterization
type: theorem
lean:
  - lean/MkLib/SetTheory/Theorems/OrderingCharacterization.lean
status: reviewed
category: Set Theory
sub-category: Ordering
update: 2026-12-22
---

## _Statement_

For any classes $R$ and $X$, $R$ is an [[ordering|ordering]] on $X$ if and only if there is a [[strict-ordering|strict ordering]] ${\prec}$ on $X$ such that $R$ is the [[relation-induced-by-a-strict-ordering-is-an-ordering|ordering induced by]] ${\prec}$ on $X$.

## _Proof_

($\Rightarrow$) Suppose $R$ is an ordering on $X$. Let ${\prec}$ be the [[strict-part|strict part]] of $R$ on $X$, and let $S$ be the [[induced-relation|relation induced by]] ${\prec}$ on $X$. By the definition of the [[strict-part|strict part]] and by the notation $xRy$ of a [[relation|relation]], for each $x, y \in X$, the membership law of ${\prec}$ is
$$
\Tuple{x, y} \in {\prec} \iff (xRy \land x \ne y).
$$
By the definition of the [[induced-relation|relation induced by]] ${\prec}$, every member of $S$ is an [[ordered-pair|ordered pair]] $\Tuple{x, y}$ with $x \in X$ and $y \in X$, and for each $x, y \in X$, the membership law of $S$ is
$$
\Tuple{x, y} \in S \iff (\Tuple{x, y} \in {\prec} \lor x = y).
$$

By [[strict-part-of-an-ordering-is-a-strict-ordering|strict part of an ordering is a strict ordering]], ${\prec}$ is a strict ordering on $X$.

Let $p \in R$. By the definition of an [[ordering|ordering]], $R$ is a relation on $X$, so $p \in X \times X$, and by the definition of the [[cartesian-product|Cartesian product]], $p = \Tuple{x, y}$ for some $x \in X$ and some $y \in X$. If $x = y$, the membership law of $S$ gives $\Tuple{x, y} \in S$. If $x \ne y$, the membership law of ${\prec}$ gives $\Tuple{x, y} \in {\prec}$, because $xRy$, and the membership law of $S$ then gives $\Tuple{x, y} \in S$. Conversely, let $p \in S$. Then $p = \Tuple{x, y}$ for some $x \in X$ and some $y \in X$, and the membership law of $S$ gives $\Tuple{x, y} \in {\prec}$ or $x = y$. In the first case, the membership law of ${\prec}$ gives $xRy$. In the second case, $x = y$. By the definition of an [[ordering|ordering]], $R$ is a [[preorder|preorder]] on $X$, and by the definition of a [[preorder|preorder]], $R$ is reflexive on $X$. By the definition of [[reflexive|reflexive]], $xRx$. Thus $p \in R$ in both cases. By the [[axiom-of-extensionality|axiom of extensionality]], $R = S$.

Since ${\prec}$ is a strict ordering on $X$ and $R$ is the relation induced by ${\prec}$ on $X$, $R$ is the ordering induced by ${\prec}$ on $X$.

($\Leftarrow$) Suppose ${\prec}$ is a strict ordering on $X$ and $R$ is the ordering induced by ${\prec}$ on $X$, that is, the relation induced by ${\prec}$ on $X$. By [[relation-induced-by-a-strict-ordering-is-an-ordering|relation induced by a strict ordering is an ordering]], $R$ is an ordering on $X$.
