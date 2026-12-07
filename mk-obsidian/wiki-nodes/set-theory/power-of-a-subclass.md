---
aliases:
  - Power of a Subclass
  - power of a subclass
  - power of subclass
type: theorem
lean:
  - lean/MkLib/SetTheory/Theorems/PowerOfSubclass.lean
drafted: true
ready: true
reviewed: false
published: false
update: 2026-12-07
---

## _Statement_

For classes $X$ and $Y$, if $X \subseteq Y$, then $\Power{X} \subseteq \Power{Y}$.

## _Proof_

Let $X$ and $Y$ be classes such that $X \subseteq Y$, and let $S \in \Power{X}$. By the definition of the [[power-class|power class]], $S$ is a set and $S \subseteq X$. Let $z \in S$. Then $z \in X$, and the hypothesis gives $z \in Y$. Hence $S \subseteq Y$. Since $S$ is a set, $S \in \Power{Y}$.
