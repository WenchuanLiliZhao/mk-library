---
aliases:
  - Symmetric
  - symmetric
type: definition
lean:
  - lean/MkLib/SetTheory/Definitions/RelationProperties/Symmetric.lean
drafted: true
ready: true
reviewed: false
published: false
update: 2026-12-08
---

## _Statement_

Let $X$ be a class, and let $R$ be a [[relation|relation]] on $X$. Then $R$ is _symmetric_ if and only if $y$ is related by $R$ to $x$ whenever $x$ is related by $R$ to $y$; i.e.,
$$
\forall x\, \forall y\,(xRy \implies yRx).
$$
