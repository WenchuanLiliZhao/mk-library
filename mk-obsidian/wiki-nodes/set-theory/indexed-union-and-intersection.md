---
aliases:
  - Indexed Union and Intersection
  - indexed union and intersection
  - Indexed Union
  - indexed union
  - Indexed Unions
  - indexed unions
  - Indexed Intersection
  - indexed intersection
  - Indexed Intersections
  - indexed intersections
type: definition
lean:
  - lean/MkLib/SetTheory/Definitions/Classes/IndexedUnion.lean
  - lean/MkLib/SetTheory/Definitions/Classes/IndexedIntersection.lean
drafted: true
ready: true
reviewed: false
published: false
update: 2026-12-07
---

## _Statement_

Let $\phi(X)$ be a formula in which the class variable $X$ may occur free, and let $E(X)$ be a class determined by $X$. The indexed union and the indexed intersection are [[axiom-schema-of-class-comprehension|defined]] by
$$
\bigcup_{\phi(X)} E(X) := \Class{x : \exists X\,(\phi(X) \land x \in E(X))}
$$
and
$$
\bigcap_{\phi(X)} E(X) := \Class{x : \forall X\,(\phi(X) \implies x \in E(X))}.
$$

## _Notation_

$E(X)$ is a class given by a formula, in the class-builder notation of the [[axiom-schema-of-class-comprehension|axiom schema of class-comprehension]]. It is an abbreviation, eliminated in favor of that formula wherever it is used.

When $\phi(X)$ is $X \in I$ for a fixed class $I$, one writes
$$
\bigcup_{X \in I} E(X), \qquad \bigcap_{X \in I} E(X).
$$

For classes $X$ and $Y$, the binary intersection is the indexed intersection of the members of the [[unordered-pair|unordered pair]] $\Class{X, Y}$, with $E$ the identity:
$$
X \cap Y := \bigcap_{Z \in \Class{X, Y}} Z.
$$

When $X$ and $Y$ are sets, for every class $x$,
$$
x \in X \cap Y \iff (x \in X \land x \in Y).
$$
