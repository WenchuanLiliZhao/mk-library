---
aliases:
  - Empty Class
  - empty class
  - Empty Classes
  - empty classes
type: definition
lean:
  - lean/MkLib/SetTheory/Theorems/EmptyClassExists.lean
  - lean/MkLib/SetTheory/Definitions/Classes/EmptyClass.lean
drafted: true
ready: true
reviewed: true
published: false
update: 2026-12-07
---

## _Statement_

The _empty class_ $\emptyset$ is defined by
$$
\emptyset := \Class{x : x \ne x}.
$$

## _Existence_

By the [[axiom-schema-of-class-comprehension|axiom schema of class-comprehension]] applied to the formula $x \ne x$, there is a class $X$ such that, for every class $x$,
$$
x \in X \iff (x \ne x \land \IsElement(x)).
$$

Suppose $x \in X$. Then $x \ne x$, which is impossible. Hence no class belongs to $X$.
