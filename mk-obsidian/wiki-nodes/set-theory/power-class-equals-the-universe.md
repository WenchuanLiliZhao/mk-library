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
update: 2026-12-08
---

## _Statement_

For every class $X$, the [[power-class|power class]] of $X$ equals $X$ if and only if $X$ is the [[universal-class|universal class]]; i.e.,
$$
\forall X\, \bigl( \Power{X} = X \iff X = \Universe \bigr).
$$

## _Proof_

By the definition of the [[power-class|power class]], for every class $X$ and every class $S$,
$$
S \in \Power{X} \iff (S \subseteq X \land \IsElement(S)).
$$

By the definition of the [[universal-class|universal class]], a class belongs to $\Universe$ if and only if it is a set.

($\Rightarrow$) Assume $\Power{X} = X$. By the definition of the [[power-class|power class]], every set that is a subclass of $X$ belongs to $\Power{X}$, and therefore to $X$. By [[membership-induction|membership induction]], $X = \Universe$.

($\Leftarrow$) Assume $X = \Universe$. Let $z$ be a class. If $z \in \Power{\Universe}$, then $z$ is a set, so $z \in \Universe$. If $z \in \Universe$, then $z$ is a set, and every member of $z$ is a set, hence belongs to $\Universe$. Therefore $z \subseteq \Universe$, and $z \in \Power{\Universe}$.

Thus $\Power{\Universe}$ and $\Universe$ have the same members. By the [[axiom-of-extensionality|axiom of extensionality]], $\Power{\Universe} = \Universe$, and so $\Power{X} = X$.
