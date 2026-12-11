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
reviewed: false
published: false
update: 2026-12-07
---

## _Statement_

Every non-[[empty-class|empty]] class has a member disjoint from it, that is, a member whose [[intersection|intersection]] with the class is empty. In symbols,
$$
\forall X\,\bigl(X \ne \emptyset \implies \exists y\,(y \in X \land y \cap X = \emptyset)\bigr).
$$
