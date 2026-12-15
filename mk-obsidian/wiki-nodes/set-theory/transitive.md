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
update: 2026-12-13
---

## _Statement_

For any $X$, let $R$ be a [[relation|relation]] on $X$. Then $R$ is _transitive_ if and only if, for each set $x$, each set $y$, and each set $z$, $xRz$ whenever $x$ is related by $R$ to $y$ and $y$ is related by $R$ to $z$; i.e.,
$$
(xRy \land yRz) \implies xRz.
$$
