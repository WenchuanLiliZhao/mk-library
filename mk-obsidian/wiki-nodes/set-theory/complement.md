---
aliases:
  - Complement
  - complement
  - Complements
  - complements
type: definition
lean:
  - lean/MkLib/SetTheory/Definitions/Classes/Complement.lean
status: reviewed
category: Set Theory
sub-category: Classes and Membership
update: 2026-12-13
---

## _Statement_

For any $X$ and $Y$, the _complement_ of $X$ in $Y$ is [[axiom-schema-of-class-comprehension|defined]] by
$$
Y \setminus X := \Class{x : x \in Y \land x \notin X}.
$$

## _Convention_

For any $Y$ and any formula $\psi(x)$, the notation $\Class{x \in Y : \psi(x)}$ abbreviates $\Class{x : x \in Y \land \psi(x)}$.

For any $X$, we write $X^{\complement}$ for the complement of $X$ in the [[universal-class|universal class]], that is, for $\Universe \setminus X$.
