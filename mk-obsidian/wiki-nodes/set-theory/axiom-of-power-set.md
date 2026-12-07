---
aliases:
  - Axiom of Power Set
  - axiom of power set
type: axiom
lean:
  - lean/MkLib/SetTheory/Axioms/PowerSet.lean
drafted: true
ready: true
reviewed: false
published: false
update: 2026-12-07
---

## _Statement_

If $X$ is a set, then every class with the same members as $\Power{X}$ is itself a set. In symbols,
$$
\IsElement(X) \implies \forall Y\,\bigl((\forall z\,(z \in Y \iff z \in \Power{X})) \implies \IsElement(Y)\bigr).
$$

In particular, since $\Power{X}$ has the same members as itself, $\Power{X}$ is a set whenever $X$ is a set.
