---
aliases:
  - Relation Restriction
  - relation restriction
  - Relation Restrictions
  - relation restrictions
  - Restriction
  - restriction
  - Restrictions
  - restrictions
type: definition
lean:
  - lean/MkLib/SetTheory/Definitions/Relations/RelationRestrictionToSubclass.lean
drafted: true
ready: true
reviewed: false
published: false
update: 2026-12-08
---

## _Statement_

Let $R$ be a [[relation|relation]] from a class $X$ to a class $Y$, and let $S$ be a class. The _restriction_ of $R$ to $S$, written $R \restriction_S$, is [[axiom-schema-of-class-comprehension|defined]] by
$$
R \restriction_S := \Class{\Tuple{x, y} : \Tuple{x, y} \in R \land x \in S}.
$$
