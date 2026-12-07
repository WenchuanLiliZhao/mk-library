---
aliases:
  - Axiom of Pairing
  - axiom of pairing
  - Pairing
  - pairing
type: axiom
lean:
  - lean/MkLib/SetTheory/Axioms/Pairing.lean
drafted: true
ready: true
reviewed: false
published: false
update: 2026-12-07
---

## _Statement_

If $x$ and $y$ are sets, then every class with the same members as $\Class{x, y}$ is itself a set. In symbols,
$$
\IsElement(x) \land \IsElement(y) \implies \forall X\,\Bigl(\forall w\,\bigl(w \in X \iff w \in \Class{x, y}\bigr) \implies \IsElement(X)\Bigr).
$$
