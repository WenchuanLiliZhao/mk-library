---
aliases:
  - Union
  - union
  - Unions
  - unions
type: definition
lean:
  - lean/MkLib/SetTheory/Definitions/Classes/ArbitraryUnion.lean
  - lean/MkLib/SetTheory/Definitions/Classes/Union.lean
drafted: true
ready: true
reviewed: false
published: false
update: 2026-12-08
---

## _Statement_

Let $\phi(X)$ be a formula in which the class variable $X$ may occur free, and let $\psi(x, X)$ be a formula in which $x$ and $X$ may occur free. Write $E(X)$ for $\Class{x : \psi(x, X)}$. The _union_ of the classes $E(X)$ for which $\phi(X)$ holds is [[axiom-schema-of-class-comprehension|defined]] by
$$
\bigcup_{\phi(X)} E(X) := \Class{x : \exists X\,(\phi(X) \land x \in E(X))}.
$$

## _Convention_

When $\phi(X)$ is the formula $X \in \mathcal{A}$, for a class $\mathcal{A}$, we write
$$
\bigcup_{X \in \mathcal{A}} E(X) := \bigcup_{\phi(X)} E(X).
$$
When $\psi(x, X)$ is the formula $x \in X$, the class $E(X)$ has the same members as $X$, since every member of $X$ is a set, and so $E(X) = X$ by the [[axiom-of-extensionality|axiom of extensionality]]. The union of the members of $\mathcal{A}$ is then written
$$
\bigcup \mathcal{A} := \bigcup_{X \in \mathcal{A}} X.
$$

For classes $X$ and $Y$, the union of the two classes $Z$ such that $Z = X$ or $Z = Y$ is written
$$
X \cup Y := \bigcup_{Z = X \lor Z = Y} Z.
$$
A class is an element of $X \cup Y$ if and only if it is an element of $X$ or an element of $Y$; i.e.,
$$
\forall X\, \forall Y\, \forall x\, \bigl(x \in X \cup Y \iff (x \in X \lor x \in Y)\bigr).
$$

## _Remark_

### On the two classes

The formula $Z = X \lor Z = Y$ holds of $X$ and of $Y$ whether or not they are sets. The class $X \cup Y$ is therefore not written $\bigcup \mathcal{A}$ for a class $\mathcal{A}$ whose members are $X$ and $Y$: a proper class is a member of no class, so such a class $\mathcal{A}$ exists only when $X$ and $Y$ are both sets.
