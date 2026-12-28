---
aliases:
  - Composition
  - composition
  - Compositions
  - compositions
type: definition
lean:
  - lean/MkLib/SetTheory/Definitions/Relations/RelationCompose.lean
status: reviewed
category: Set Theory
sub-category: Functions
update: 2026-12-27
---

## _Statement_

Let $R$ and $S$ be [[relation|relations]]. Their _composition_, written $R \circ S$, is the class of [[ordered-pair|ordered pairs]] [[axiom-schema-of-class-comprehension|defined]] by
$$
R \circ S := \Class{\Tuple{x, z} : \exists y\, (\IsElement(y) \land xRy \land ySz)}.
$$

## _Verification_

Let $R$ and $S$ be relations. The definition has the parameters $R$ and $S$. We verify that the class it names exists, and we then determine its members.

By the [[axiom-schema-of-class-comprehension|axiom schema of class-comprehension]], there exists a class $Z$ such that, for any class $p$, $p \in Z$ if and only if $p$ is a set and there are sets $x$ and $z$ such that $p$ is the ordered pair $\Tuple{x, z}$ and
$$
\exists y\, \bigl(\IsElement(y) \land \Tuple{x, y} \in R \land \Tuple{y, z} \in S\bigr).
$$
The composition $R \circ S$ is such a $Z$. Since an [[ordered-pair-is-a-set|ordered pair is a set]], the condition that $p$ is a set already follows from the existence of such sets $x$ and $z$; thus, for any class $p$, $p \in R \circ S$ if and only if there are sets $x$ and $z$ such that $p = \Tuple{x, z}$ and the displayed condition holds of $x$ and $z$.

For any sets $x$ and $z$, if $\Tuple{x, z} \in R \circ S$, then there are sets $x'$ and $z'$ such that $\Tuple{x, z} = \Tuple{x', z'}$ and the displayed condition holds of $x'$ and $z'$. By the [[ordered-pair-characterization|ordered pair characterization]], $x = x'$ and $z = z'$, so the condition holds of $x$ and $z$. Conversely, if the condition holds of $x$ and $z$, then $x$ and $z$ are such sets for $p = \Tuple{x, z}$, and hence $\Tuple{x, z} \in R \circ S$. Thus, for any sets $x$ and $z$,
$$
\Tuple{x, z} \in R \circ S \iff \exists y\, \bigl(\IsElement(y) \land \Tuple{x, y} \in R \land \Tuple{y, z} \in S\bigr).
$$
