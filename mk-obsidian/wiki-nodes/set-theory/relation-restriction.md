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
update: 2026-12-13
---

## _Statement_

Let $R$ be a [[relation|relation]]. For any $S$, the _restriction_ of $R$ to $S$, written $R \restriction_S$, is the class of ordered pairs $\Tuple{x, y}$ for which $x \in S$, $y$ is a set, and $xRy$. It is [[axiom-schema-of-class-comprehension|defined]] by
$$
R \restriction_S := \Class{\Tuple{x, y} : xRy \land x \in S}.
$$
