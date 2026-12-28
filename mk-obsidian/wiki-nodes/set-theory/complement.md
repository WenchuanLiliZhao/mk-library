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
update: 2026-12-22
---

## _Statement_

For any classes $X$ and $Y$, the _complement_ of $X$ in $Y$ is [[axiom-schema-of-class-comprehension|defined]] by
$$
Y \setminus X := \Class{x : x \in Y \land x \notin X}.
$$

## _Convention_

For any class $Y$ and any formula $\psi(x)$, the notation $\Class{x \in Y : \psi(x)}$ abbreviates $\Class{x : x \in Y \land \psi(x)}$.

For any class $X$, we write $X^{\complement}$ for the complement of $X$ in the [[universal-class|universal class]], that is, for $\Universe \setminus X$.

## _Verification_

The definition has the parameters $X$ and $Y$. We verify that, for any classes $X$ and $Y$, the class it names exists, and we then determine its members.

For any classes $X$ and $Y$, by the [[axiom-schema-of-class-comprehension|axiom schema of class-comprehension]], there exists a class $Z$ such that, for any class $x$, $x \in Z$ if and only if $x \in Y$, $x \notin X$, and $x$ is a set. The complement $Y \setminus X$ is such a $Z$. Since every member of a class is a set, the condition that $x$ is a set already follows from $x \in Y$; thus, for any class $x$,
$$
x \in Y \setminus X \iff (x \in Y \land x \notin X).
$$
