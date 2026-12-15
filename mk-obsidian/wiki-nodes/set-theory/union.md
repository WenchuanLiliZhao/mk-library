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
status: reviewed
category: Set Theory
sub-category: Classes and Membership
update: 2026-12-13
---

## _Statement_

Let $\phi(X)$ be a formula in which the variable $X$ may occur free, and let $E(X)$ be a class-valued expression. The _union_ of the classes $E(X)$ for which $\phi(X)$ holds is [[axiom-schema-of-class-comprehension|defined]] by
$$
\bigcup_{\phi(X)} E(X) := \Class{x : \exists X\,(\phi(X) \land x \in E(X))}.
$$

## _Convention_

When $\phi(X)$ is the formula $X \in \mathcal{A}$, for any $\mathcal{A}$, we write
$$
\bigcup_{X \in \mathcal{A}} E(X) := \bigcup_{\phi(X)} E(X).
$$
When $E(X)$ is a class-valued expression for the formula $x \in X$, then for any $X$ and any $u$, $u \in X$ yields that $u$ is a set, and therefore
$$
u \in E(X) \iff u \in X.
$$
Hence, for any $X$, $E(X) = X$ by the [[axiom-of-extensionality|axiom of extensionality]]. The union of the members of $\mathcal{A}$ is then written
$$
\bigcup \mathcal{A} := \bigcup_{X \in \mathcal{A}} X.
$$

For any $X$ and $Y$, the union of the two classes $Z$ such that $Z = X$ or $Z = Y$ is written
$$
X \cup Y := \bigcup_{Z = X \lor Z = Y} Z.
$$
A class is an element of $X \cup Y$ if and only if it is an element of $X$ or an element of $Y$; i.e.,
$$
\forall X\, \forall Y\, \forall x\, \bigl(x \in X \cup Y \iff (x \in X \lor x \in Y)\bigr).
$$

## _Remark_

### On the two classes

The formula $Z = X \lor Z = Y$ holds of $X$ and of $Y$ whether or not they are sets. The class $X \cup Y$ is therefore not written $\bigcup \mathcal{A}$ for any $\mathcal{A}$ whose members are $X$ and $Y$: a proper class is a member of no class, so such a class $\mathcal{A}$ exists only when $X$ and $Y$ are both sets.
