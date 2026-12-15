---
aliases:
  - Axiom of Pairing
  - axiom of pairing
  - Pairing
  - pairing
type: axiom
lean:
  - lean/MkLib/SetTheory/Axioms/Pairing.lean
status: reviewed
category: Set Theory
sub-category: Cartesian product
update: 2026-12-08
---

## _Statement_

If $x$ and $y$ are sets, then every class identical to $\Class{x, y}$ is itself a set. In symbols,
$$
(\IsElement(x) \land \IsElement(y)) \implies \forall X\, (X = \Class{x, y} \implies \IsElement(X)).
$$
