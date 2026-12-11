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
update: 2026-12-08
---

## _Statement_

If $X$ and $Y$ are classes, the _complement_ of $X$ in $Y$ is [[axiom-schema-of-class-comprehension|defined]] by
$$
Y \setminus X := \Class{x : x \in Y \land x \notin X}.
$$

## _Convention_

For a class $Y$ and a formula $\psi(x)$, the notation $\Class{x \in Y : \psi(x)}$ abbreviates $\Class{x : x \in Y \land \psi(x)}$.

For a class $X$, we write $X^{\complement}$ for the complement of $X$ in the [[universal-class|universal class]], that is, for $\Universe \setminus X$.
