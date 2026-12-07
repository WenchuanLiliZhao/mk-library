---
aliases:
  - Complement
  - complement
  - Complements
  - complements
type: definition
lean:
  - lean/MkLib/SetTheory/Definitions/Classes/Complement.lean
drafted: true
ready: true
reviewed: false
published: false
update: 2026-12-07
---

## _Statement_

If $X$ and $Y$ are classes, the _complement_ of $X$ in $Y$ is defined by
$$
Y \setminus X := \Class{x : x \in Y \land x \notin X}.
$$

## _Notation_

For a class $Y$ and a formula $\psi(x)$, the notation $\Class{x \in Y : \psi(x)}$ abbreviates $\Class{x : x \in Y \land \psi(x)}$.
