---
aliases:
  - Induced Ordering
  - induced ordering
  - Induced Orderings
  - induced orderings
  - Ordering Induced By
  - ordering induced by
  - Induced By
  - induced by
type: definition
lean:
  - lean/MkLib/SetTheory/Definitions/Orderings/OrderingInduced.lean
drafted: true
ready: true
reviewed: false
published: false
update: 2026-12-08
---

## _Statement_

Let $X$ be a class, and let $R$ and $\prec$ be [[relation|relations]] on $X$. Then $R$ is the _ordering induced by_ $\prec$ on $X$ if and only if, for all elements $x$ and $y$ of $X$, $x$ is related by $R$ to $y$ if and only if $x$ is related by $\prec$ to $y$ or $x = y$; i.e.,
$$
\forall x\, \forall y\, \bigl( (x \in X \land y \in X) \implies (xRy \iff (x \prec y \lor x = y)) \bigr).
$$
