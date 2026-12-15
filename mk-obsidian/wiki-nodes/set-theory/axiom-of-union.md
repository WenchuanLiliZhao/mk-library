---
aliases:
  - Axiom of Union
  - axiom of union
type: axiom
lean:
  - lean/MkLib/SetTheory/Axioms/Union.lean
status: reviewed
category: Set Theory
sub-category: Cartesian product
update: 2026-12-08
---

## _Statement_

If $\mathcal{A}$ is a set, then every class identical to the [[union|union]] $\bigcup \mathcal{A}$ of the members of $\mathcal{A}$ is itself a set. In symbols,
$$
\IsElement(\mathcal{A}) \implies \forall U \left(U = \bigcup \mathcal{A} \implies \IsElement(U) \right).
$$
