---
aliases:
  - Axiom of Foundation
  - axiom of foundation
  - Foundation
  - foundation
type: axiom
lean:
  - lean/MkLib/SetTheory/Axioms/Foundation.lean
drafted: true
ready: true
reviewed: true
published: true
update: 2026-12-07
---

## _Statement_

Every non-[[empty-class|empty]] class has a member disjoint from it. In symbols,
$$
\forall X\,\bigl(X \ne \emptyset \implies \exists y\,(y \in X \land \forall w\,(w \in y \implies w \notin X))\bigr).
$$
