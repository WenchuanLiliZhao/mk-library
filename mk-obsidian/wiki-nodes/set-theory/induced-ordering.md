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
  - Relation Induced By
  - relation induced by
  - Relations Induced By
  - relations induced by
  - Strict Part
  - strict part
  - Strict Parts
  - strict parts
type: definition
lean:
  - lean/MkLib/SetTheory/Definitions/Orderings/OrderingInduced.lean
  - lean/MkLib/SetTheory/Definitions/Orderings/RelationInduced.lean
status: ready
category: Set Theory
sub-category: Ordering
update: 2026-12-15
---

## _Statement_

For any $X$, let $R$ and $\prec$ be [[relation|relations]] on $X$. Then $R$ is the _ordering induced by_ $\prec$ on $X$ if and only if, for all elements $x$ and $y$ of $X$, $x$ is related by $R$ to $y$ if and only if $x$ is related by $\prec$ to $y$ or $x = y$; i.e.,
$$
\forall x\, \forall y\, \bigl( (x \in X \land y \in X) \implies (xRy \iff (x \prec y \lor x = y)) \bigr).
$$

For any $\prec$ and any $X$, the _relation induced by_ $\prec$ on $X$, written $S$, is [[axiom-schema-of-class-comprehension|defined]] as the class of [[ordered-pair|ordered pairs]] $\Tuple{x, y}$ of elements of $X$ for which $\Tuple{x, y} \in \prec$ or $x = y$; i.e.,
$$
S := \Class{\Tuple{x, y} : x \in X \land y \in X \land (\Tuple{x, y} \in \prec \lor x = y)}.
$$

For any $R$ and any $X$, the _strict part_ of $R$ on $X$, written $P$, is [[axiom-schema-of-class-comprehension|defined]] as the class of ordered pairs $\Tuple{x, y}$ of elements of $X$ for which $\Tuple{x, y} \in R$ and $x \ne y$; i.e.,
$$
P := \Class{\Tuple{x, y} : x \in X \land y \in X \land \Tuple{x, y} \in R \land x \ne y}.
$$
