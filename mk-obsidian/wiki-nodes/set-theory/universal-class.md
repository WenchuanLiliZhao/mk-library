---
aliases:
  - Universal Class
  - universal class
type: definition
lean:
  - lean/MkLib/SetTheory/Definitions/Classes/UniversalClass.lean
status: reviewed
category: Set Theory
sub-category: Classes and Membership
update: 2026-12-22
---

## _Statement_

The _universal class_ $\Universe$ is [[axiom-schema-of-class-comprehension|defined]] by
$$
\Universe := \Class{x : x = x}.
$$

## _Verification_

The definition has no parameters. We verify that the class it names exists, and we then determine its members.

By the [[axiom-schema-of-class-comprehension|axiom schema of class-comprehension]], there exists a class $Y$ such that, for any class $x$, $x \in Y$ if and only if $x = x$ and $x$ is a set. The universal class $\Universe$ is such a $Y$. Since $x = x$ holds for any class $x$, only the condition that $x$ is a set remains; thus, for any class $x$,
$$
x \in \Universe \iff \IsElement(x).
$$
