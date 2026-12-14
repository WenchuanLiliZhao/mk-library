---
aliases:
  - Relation Composition
  - relation composition
  - Relation Compositions
  - relation compositions
  - Composition
  - composition
  - Compositions
  - compositions
type: definition
lean:
  - lean/MkLib/SetTheory/Definitions/Relations/RelationCompose.lean
drafted: true
ready: true
reviewed: false
published: false
update: 2026-12-13
---

## _Statement_

Let $R$ and $S$ be [[relation|relations]]. Their _composition_, written $R \circ S$, is the class of ordered pairs $\Tuple{x, z}$ of sets $x$ and $z$ for which there is a set $y$ such that $xRy$ and $ySz$. It is [[axiom-schema-of-class-comprehension|defined]] by
$$
R \circ S := \Class{\Tuple{x, z} : \exists y\, (xRy \land ySz)}.
$$
