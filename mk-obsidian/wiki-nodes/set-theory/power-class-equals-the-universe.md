---
aliases:
  - Power Class Equals the Universe
  - power class equals the universe
  - power is identical iff universe
type: theorem
lean:
  - lean/MkLib/SetTheory/Theorems/PowerIsIdenticalIffUniverse.lean
drafted: true
ready: true
reviewed: false
published: false
update: 2026-12-07
---

## _Statement_

For every class $X$,
$$
\Power{X} = X \iff X = \Universe.
$$

## _Proof_

By the definition of the [[power-class|power class]], for every class $X$ and every class $S$,
$$
S \in \Power{X} \iff (S \subseteq X \land \IsElement(S)).
$$

By the definition of the [[universal-class|universal class]], a class belongs to $\Universe$ if and only if it is a set.

($\Rightarrow$) Assume $\Power{X} = X$. Let $z \in X$. Then $z \in \Power{X}$, so $z$ is a set, and therefore $z \in \Universe$.

Let $z \in \Universe$, so $z$ is a set. Membership induction, as stated with the [[axiom-of-foundation|axiom of foundation]], applies to the formula $t \in X$. If $u$ is a set and every member of $u$ belongs to $X$, then $u \subseteq X$, so $u \in \Power{X}$, and the hypothesis gives $u \in X$. Hence every set belongs to $X$, and $z \in X$.

Thus $X$ and $\Universe$ have the same members. By the [[axiom-of-extensionality|axiom of extensionality]], $X = \Universe$.

($\Leftarrow$) Assume $X = \Universe$. Let $z$ be a class. If $z \in \Power{\Universe}$, then $z$ is a set, so $z \in \Universe$. If $z \in \Universe$, then $z$ is a set, and every member of $z$ is a set, hence belongs to $\Universe$. Therefore $z \subseteq \Universe$, and $z \in \Power{\Universe}$.

Thus $\Power{\Universe}$ and $\Universe$ have the same members. By extensionality, $\Power{\Universe} = \Universe$, and so $\Power{X} = X$.
