---
aliases:
  - Power of a Subclass
  - power of a subclass
  - power of subclass
type: theorem
lean:
  - lean/MkLib/SetTheory/Theorems/PowerOfSubclass.lean
status: reviewed
category: Set Theory
sub-category: Classes and Membership
update: 2026-12-22
---

## _Statement_

For any classes $X$ and $Y$, if $X$ is a subclass of $Y$, then the [[power-class|power class]] of $X$ is a subclass of the power class of $Y$; i.e.,
$$
\forall X\, \forall Y\, \bigl( X \subseteq Y \implies \Power{X} \subseteq \Power{Y} \bigr).
$$

## _Proof_

Let $X \subseteq Y$, and let $S \in \Power{X}$. By the definition of the [[power-class|power class]], $S$ is a set and $S \subseteq X$. Let $z \in S$. Then $z \in X$, and the hypothesis gives $z \in Y$. Hence $S \subseteq Y$. Since $S$ is a set, $S \in \Power{Y}$.
