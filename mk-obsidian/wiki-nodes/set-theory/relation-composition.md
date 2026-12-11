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
update: 2026-12-08
---

## _Statement_

Let $R$ and $S$ be [[relation|relations]]. Their _composition_, written $R \circ S$, is [[axiom-schema-of-class-comprehension|defined]] by
$$
R \circ S := \Class{\Tuple{x, z} : \exists y\, (xRy \land ySz)}.
$$
