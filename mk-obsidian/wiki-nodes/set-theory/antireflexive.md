---
aliases:
  - Antireflexive
  - antireflexive
  - Antireflexivity
  - antireflexivity
type: definition
lean:
  - lean/MkLib/SetTheory/Definitions/RelationProperties/Antireflexive.lean
status: reviewed
category: Set Theory
sub-category: Ordering
update: 2026-12-22
---

## _Statement_

For any class $X$, let $R$ be a [[relation|relation]] on $X$. Then $R$ is _antireflexive_ on $X$ if and only if, for each $x \in X$, it is not the case that $xRx$; i.e.,
$$
\forall x\,(x \in X \implies \neg(xRx)).
$$
