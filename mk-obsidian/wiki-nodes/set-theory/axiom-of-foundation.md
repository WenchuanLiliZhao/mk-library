---
aliases:
  - Axiom of Foundation
  - axiom of foundation
  - Foundation
  - foundation
type: axiom
lean:
  - lean/MkLib/SetTheory/Axioms/Foundation.lean
status: reviewed
category: Set Theory
sub-category: Classes and Membership
update: 2026-12-07
---

## _Statement_

Every non-[[empty-class|empty]] class has a member disjoint from it, that is, a member whose [[intersection|intersection]] with the class is empty. In symbols,
$$
\forall X\,\bigl(X \ne \emptyset \implies \exists y\,(y \in X \land y \cap X = \emptyset)\bigr).
$$
