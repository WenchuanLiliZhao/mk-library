---
aliases:
  - Transitive
  - transitive
  - Transitivity
  - transitivity
type: definition
lean:
  - lean/MkLib/SetTheory/Definitions/RelationProperties/Transitive.lean
status: reviewed
category: Set Theory
sub-category: Relations and Functions
update: 2026-12-22
---

## _Statement_

For any class $X$, let $R$ be a [[relation|relation]] on $X$. Then $R$ is _transitive_ if and only if, for all sets $x$, $y$, and $z$, $xRz$ whenever $xRy$ and $yRz$; i.e.,
$$
(xRy \land yRz) \implies xRz.
$$
