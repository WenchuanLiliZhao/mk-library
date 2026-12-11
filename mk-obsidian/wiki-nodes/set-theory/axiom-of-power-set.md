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

If $X$ is a set, then every class identical to its [[power-class|power class]] $\Power{X}$ is itself a set. In symbols,
$$
\IsElement(X) \implies \forall Y\, (Y = \Power{X} \implies \IsElement(Y)).
$$

