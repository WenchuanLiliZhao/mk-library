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
update: 2026-12-22
---

## _Statement_

For any class $X$, let $R$ be a [[relation|relation]] on $X$. Then $R$ is _asymmetric_ on $X$ if and only if, for each $x, y \in X$, $xRy$ implies that it is not the case that $yRx$; i.e.,
$$
\forall x\, \forall y\,((x \in X \land y \in X \land xRy) \implies \neg(yRx)).
$$
