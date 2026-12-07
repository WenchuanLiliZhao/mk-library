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

Every nonempty class has a member disjoint from it. In symbols,
$$
\forall X\,\bigl(X \ne \emptyset \implies \exists y\,(y \in X \land \forall w\,(w \in y \implies w \notin X))\bigr).
$$

The schema of membership induction is stated with this axiom. Let $\phi$ be a formula. If $\phi$ holds of a set $z$ whenever it holds of every member of $z$, then $\phi$ holds of every set:
$$
\bigl(\forall z\,\bigl(\IsElement(z) \implies ((\forall w\,(w \in z \implies \phi(w))) \implies \phi(z))\bigr)\bigr) \implies \forall z\,\bigl(\IsElement(z) \implies \phi(z)\bigr).
$$
