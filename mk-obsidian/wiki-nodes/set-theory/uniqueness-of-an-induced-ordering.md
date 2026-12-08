---
aliases:
  - Uniqueness of an Induced Ordering
  - uniqueness of an induced ordering
type: theorem
lean:
  - lean/MkLib/SetTheory/Theorems/UniquenessOfInducementOfOrdering.lean
drafted: true
ready: true
reviewed: false
published: false
update: 2026-12-08
---

## _Statement_

For classes $R$, $X$, $\prec_1$, and $\prec_2$, if $\prec_1$ and $\prec_2$ are [[strict-ordering|strict orderings]] on $X$ and $R$ is the [[induced-ordering|ordering induced by]] each of them on $X$, then $\prec_1 = \prec_2$.

## _Proof_

Let $\prec_1$ and $\prec_2$ be strict orderings on $X$ such that $R$ is the ordering induced by each of them on $X$. By [[strict-ordering-is-antireflexive-and-transitive|strict ordering is antireflexive and transitive]], $\prec_1$ and $\prec_2$ are [[antisymmetric-asymmetric-and-antireflexive|antireflexive]] on $X$.

We claim that, for $x, y \in X$,
$$
x \prec_1 y \iff (xRy \land x \ne y),
$$
and that the same biconditional holds with $\prec_2$ in place of $\prec_1$. Suppose $x \prec_1 y$. Then $x \ne y$, since otherwise $x \prec_1 x$, contradicting that $\prec_1$ is [[antisymmetric-asymmetric-and-antireflexive|antireflexive]] on $X$. The condition $x \prec_1 y \lor x = y$ holds, so the definition of the [[induced-ordering|ordering induced by]] $\prec_1$ gives $xRy$. Suppose, conversely, that $xRy$ and $x \ne y$. That equivalence gives $x \prec_1 y$ or $x = y$, so $x \prec_1 y$. The argument for $\prec_2$ is the same, so $x \prec_1 y$ if and only if $x \prec_2 y$.

By the definition of a [[strict-ordering|strict ordering]], $\prec_1$ is a [[relation|relation]] on $X$, and likewise $\prec_2$. Let $p$ be a class. If $p \in \prec_1$, then by the definition of a relation on, $p$ belongs to the [[cartesian-product|Cartesian product]] of $X$ and $X$, and by the definition of the Cartesian product, $p$ is the [[ordered-pair|ordered pair]] $\Tuple{x, y}$ of some elements $x$ and $y$ of $X$. The biconditional gives $xRy$ and $x \ne y$, and therefore $p \in \prec_2$. If $p \in \prec_2$, the same reasoning gives $p \in \prec_1$. By the [[axiom-of-extensionality|axiom of extensionality]], $\prec_1 = \prec_2$.
