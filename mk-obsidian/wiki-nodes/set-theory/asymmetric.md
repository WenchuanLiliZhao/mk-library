---
aliases:
  - Asymmetric
  - asymmetric
  - Asymmetry
  - asymmetry
type: definition
lean:
  - lean/MkLib/SetTheory/Definitions/RelationProperties/Asymmetric.lean
status: reviewed
category: Set Theory
sub-category: Ordering
update: 2026-12-15
---

## _Statement_

For any $X$, let $R$ be a [[relation|relation]] on $X$. Then $R$ is _asymmetric_ on $X$ if and only if, whenever one element of $X$ is related by $R$ to another, the second is not related by $R$ to the first; i.e.,
$$
\forall x\, \forall y\,((x \in X \land y \in X \land xRy) \implies \neg(yRx)).
$$
