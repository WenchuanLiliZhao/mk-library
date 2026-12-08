---
aliases:
  - Antisymmetric Asymmetric and Antireflexive
  - antisymmetric asymmetric and antireflexive
  - Antisymmetric, Asymmetric, and Antireflexive
  - antisymmetric, asymmetric, and antireflexive
  - Antisymmetric
  - antisymmetric
  - Asymmetric
  - asymmetric
  - Antireflexive
  - antireflexive
type: definition
lean:
  - lean/MkLib/SetTheory/Definitions/RelationProperties/Antisymmetric.lean
  - lean/MkLib/SetTheory/Definitions/RelationProperties/Asymmetric.lean
  - lean/MkLib/SetTheory/Definitions/RelationProperties/Antireflexive.lean
drafted: true
ready: true
reviewed: false
published: false
update: 2026-12-08
---

## _Statement_

Let $X$ be a class, and let $R$ be a [[relation|relation]] on $X$. Then $R$ is _antisymmetric_ on $X$ if and only if any two elements of $X$ that are related by $R$ in both directions are equal; i.e.,
$$
\forall x\, \forall y\,((x \in X \land y \in X \land xRy \land yRx) \implies x = y).
$$

$R$ is _asymmetric_ on $X$ if and only if, whenever one element of $X$ is related by $R$ to another, the second is not related by $R$ to the first; i.e.,
$$
\forall x\, \forall y\,((x \in X \land y \in X \land xRy) \implies \neg(yRx)).
$$

$R$ is _antireflexive_ on $X$ if and only if no element of $X$ is related by $R$ to itself; i.e.,
$$
\forall x\,(x \in X \implies \neg(xRx)).
$$
