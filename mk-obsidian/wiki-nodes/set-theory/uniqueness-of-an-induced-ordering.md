---
aliases:
  - Uniqueness of an Induced Ordering
  - uniqueness of an induced ordering
type: theorem
lean:
  - lean/MkLib/SetTheory/Theorems/UniquenessOfInducementOfOrdering.lean
status: reviewed
category: Set Theory
sub-category: Ordering
update: 2026-12-27
---

## _Statement_

For any class $X$, let ${\prec_1}$ and ${\prec_2}$ be [[strict-ordering|strict orderings]] on $X$. If the [[relation-induced-by-a-strict-ordering-is-an-ordering|ordering induced by]] ${\prec_1}$ on $X$ equals the ordering induced by ${\prec_2}$ on $X$, then ${\prec_1} = {\prec_2}$.

## _Proof_

Let ${\prec_1}$ and ${\prec_2}$ be strict orderings on $X$, and let $S$ be the ordering induced by each of them on $X$, which is the [[induced-relation|relation induced by]] each of them on $X$. By the definition of a [[strict-ordering|strict ordering]], ${\prec_1}$ and ${\prec_2}$ are [[relation|relations]] on $X$. By [[strict-ordering-is-antireflexive-and-transitive|strict ordering is antireflexive and transitive]], ${\prec_1}$ and ${\prec_2}$ are [[antireflexive|antireflexive]] on $X$.

For each $x, y \in X$,
$$
x \prec_1 y \iff (\Tuple{x, y} \in S \land x \ne y),
$$
and the same biconditional holds with ${\prec_2}$ in place of ${\prec_1}$. By the definition of the [[induced-relation|relation induced by]] ${\prec_1}$, for each $x, y \in X$, $\Tuple{x, y} \in S$ if and only if $\Tuple{x, y} \in {\prec_1}$ or $x = y$. By the notation $xRy$ of a [[relation|relation]], $x \prec_1 y$ if and only if $\Tuple{x, y} \in {\prec_1}$, so $\Tuple{x, y} \in S$ if and only if $x \prec_1 y$ or $x = y$. Suppose $x \prec_1 y$. Then $\Tuple{x, y} \in S$, and $x \ne y$, since otherwise $x \prec_1 x$, contradicting that ${\prec_1}$ is antireflexive on $X$. Suppose, conversely, that $\Tuple{x, y} \in S$ and $x \ne y$. Then $x \prec_1 y$ or $x = y$, so $x \prec_1 y$. The argument for ${\prec_2}$ is the same.

Let $p \in {\prec_1}$. By the definition of a [[relation|relation]] on $X$, $p$ belongs to the [[cartesian-product|Cartesian product]] $X \times X$, and by the definition of the [[cartesian-product|Cartesian product]], $p$ is the [[ordered-pair|ordered pair]] $\Tuple{x, y}$ for some $x \in X$ and some $y \in X$. By the notation $xRy$ of a [[relation|relation]], $x \prec_1 y$. The biconditional for ${\prec_1}$ gives $\Tuple{x, y} \in S$ and $x \ne y$. The biconditional for ${\prec_2}$ gives $x \prec_2 y$, so $\Tuple{x, y} \in {\prec_2}$, and hence $p \in {\prec_2}$. If $p \in {\prec_2}$, the same reasoning gives $p \in {\prec_1}$. By the [[axiom-of-extensionality|axiom of extensionality]], ${\prec_1} = {\prec_2}$.
