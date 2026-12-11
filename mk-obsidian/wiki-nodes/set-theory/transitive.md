---
aliases:
  - Transitive
  - transitive
type: definition
lean:
  - lean/MkLib/SetTheory/Definitions/RelationProperties/Transitive.lean
drafted: true
ready: true
reviewed: false
published: false
update: 2026-12-08
---

## _Statement_

Let $X$ be a class, and let $R$ be a [[relation|relation]] on $X$. Then $R$ is _transitive_ if and only if, $xRz$ whenever $x$ is related by $R$ to $y$ and $y$ is related by $R$ to $z$.; i.e.,
$$
\forall x\, \forall y\, \forall z\,((xRy \land yRz) \implies xRz).
$$
