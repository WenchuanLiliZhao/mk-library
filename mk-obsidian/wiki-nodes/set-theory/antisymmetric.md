---
aliases:
  - Antisymmetric
  - antisymmetric
  - Antisymmetry
  - antisymmetry
type: definition
lean:
  - lean/MkLib/SetTheory/Definitions/RelationProperties/Antisymmetric.lean
status: reviewed
category: Set Theory
sub-category: Ordering
update: 2026-12-15
---

## _Statement_

For any $X$, let $R$ be a [[relation|relation]] on $X$. Then $R$ is _antisymmetric_ on $X$ if and only if any two elements of $X$ that are related by $R$ in both directions are equal; i.e.,
$$
\forall x\, \forall y\,((x \in X \land y \in X \land xRy \land yRx) \implies x = y).
$$
