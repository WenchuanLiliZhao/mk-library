---
aliases:
  - Intersection
  - intersection
  - Intersections
  - intersections
type: definition
lean:
  - lean/MkLib/SetTheory/Definitions/Classes/ArbitraryIntersection.lean
  - lean/MkLib/SetTheory/Definitions/Classes/Intersection.lean
drafted: true
ready: true
reviewed: true
published: true
update: 2026-12-08
---

## _Statement_

Let $\phi(X)$ be a formula in which the class variable $X$ may occur free, and let $\psi(x, X)$ be a formula in which $x$ and $X$ may occur free. Write $E(X)$ for $\Class{x : \psi(x, X)}$. The _intersection_ of the classes $E(X)$ for which $\phi(X)$ holds is [[axiom-schema-of-class-comprehension|defined]] by
$$
\bigcap_{\phi(X)} E(X) := \Class{x : \forall X\,(\phi(X) \implies x \in E(X))}.
$$

## _Convention_

When $\phi(X)$ is the formula $X \in \mathcal{A}$, for a class $\mathcal{A}$, we write
$$
\bigcap_{X \in \mathcal{A}} E(X) := \bigcap_{\phi(X)} E(X).
$$
When $\psi(x, X)$ is the formula $x \in X$, the class $E(X)$ has the same members as $X$, since every member of $X$ is a set, and so $E(X) = X$ by the [[axiom-of-extensionality|axiom of extensionality]]. The intersection of the members of $\mathcal{A}$ is then written
$$
\bigcap \mathcal{A} := \bigcap_{X \in \mathcal{A}} X.
$$

For classes $X$ and $Y$, the intersection of the two classes $Z$ such that $Z = X$ or $Z = Y$ is written
$$
X \cap Y := \bigcap_{Z = X \lor Z = Y} Z.
$$
A class is an element of $X \cap Y$ if and only if it is an element of $X$ and an element of $Y$; i.e.,
$$
\forall X\, \forall Y\, \forall x\, \bigl(x \in X \cap Y \iff (x \in X \land x \in Y)\bigr).
$$

## _Remark_

### On the two classes

The formula $Z = X \lor Z = Y$ holds of $X$ and of $Y$ whether or not they are sets. The class $X \cap Y$ is therefore not written $\bigcap \mathcal{A}$ for a class $\mathcal{A}$ whose members are $X$ and $Y$: a proper class is a member of no class, so such a class $\mathcal{A}$ exists only when $X$ and $Y$ are both sets.
