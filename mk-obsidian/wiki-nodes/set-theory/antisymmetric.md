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
update: 2026-12-22
---

## _Statement_

For any class $X$, let $R$ be a [[relation|relation]] on $X$. Then $R$ is _antisymmetric_ on $X$ if and only if, for each $x, y \in X$, $x = y$ whenever $xRy$ and $yRx$; i.e.,
$$
\forall x\, \forall y\,((x \in X \land y \in X \land xRy \land yRx) \implies x = y).
$$
