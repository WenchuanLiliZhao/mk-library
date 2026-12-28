---
aliases:
  - Intersection
  - intersection
  - Intersections
  - intersections
  - Disjoint
  - disjoint
type: definition
lean:
  - lean/MkLib/SetTheory/Definitions/Classes/ArbitraryIntersection.lean
  - lean/MkLib/SetTheory/Definitions/Classes/Intersection.lean
status: reviewed
category: Set Theory
sub-category: Classes and Membership
update: 2026-12-22
---

## _Statement_

Let $\phi(X)$ be a formula in which the variable $X$ may occur free, and let $E(X)$ be a class-valued expression. The _intersection_ of the classes $E(X)$ for which $\phi(X)$ holds is [[axiom-schema-of-class-comprehension|defined]] by
$$
\bigcap_{\phi(X)} E(X) := \Class{x : \forall X\,(\phi(X) \implies x \in E(X))}.
$$

## _Convention_

When $\phi(X)$ is the formula $X \in \mathcal{A}$, for any class $\mathcal{A}$, we write
$$
\bigcap_{X \in \mathcal{A}} E(X) := \bigcap_{\phi(X)} E(X).
$$
When $E(X)$ is a class-valued expression for the formula $x \in X$, then for any classes $X$ and $u$, $u \in X$ yields that $u$ is a set, and therefore
$$
u \in E(X) \iff u \in X.
$$
Hence, for any class $X$, $E(X) = X$ by the [[axiom-of-extensionality|axiom of extensionality]]. The intersection of the members of $\mathcal{A}$ is then written
$$
\bigcap \mathcal{A} := \bigcap_{X \in \mathcal{A}} X.
$$

For any classes $X$ and $Y$, the intersection of the two classes $Z$ such that $Z = X$ or $Z = Y$ is written
$$
X \cap Y := \bigcap_{Z = X \lor Z = Y} Z.
$$
A class is an element of $X \cap Y$ if and only if it is an element of $X$ and an element of $Y$; i.e.,
$$
\forall X\, \forall Y\, \forall x\, \bigl(x \in X \cap Y \iff (x \in X \land x \in Y)\bigr).
$$
For any classes $X$ and $Y$, $X$ and $Y$ are _disjoint_ when $X \cap Y$ is the [[empty-class|empty class]].

## _Verification_

Let $\phi(X)$ be a formula in which the variable $X$ may occur free, and let $E(X)$ be a class-valued expression. The definition names a class that depends on $\phi(X)$ and $E(X)$; we verify that such a class exists, and we then determine its members.

By the [[axiom-schema-of-class-comprehension|axiom schema of class-comprehension]], there exists a class $Y$ such that, for any class $x$, $x \in Y$ if and only if $\forall X\,(\phi(X) \implies x \in E(X))$ and $x$ is a set. The intersection $\bigcap_{\phi(X)} E(X)$ is such a $Y$; i.e., for any class $x$,
$$
x \in \bigcap_{\phi(X)} E(X) \iff ((\forall X\,(\phi(X) \implies x \in E(X))) \land \IsElement(x)).
$$
