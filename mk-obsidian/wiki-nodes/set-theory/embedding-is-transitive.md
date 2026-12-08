---
aliases:
  - Embedding Is Transitive
  - embedding is transitive
type: theorem
lean:
  - lean/MkLib/SetTheory/Theorems/EmbedsIntoTransitive.lean
drafted: true
ready: true
reviewed: false
published: false
update: 2026-12-07
---

## _Statement_

If $X$ [[embedding|embeds into]] $Y$ and $Y$ embeds into $Z$, then $X$ embeds into $Z$; i.e.,
$$
\forall X \forall Y \forall Z\, \bigl( (X \Embedto Y \land Y \Embedto Z) \implies X \Embedto Z \bigr).
$$

## _Proof_

Since $X$ [[embedding|embeds into]] $Y$ and $Y$ embeds into $Z$, there is an [[injective|injective]] [[function|function from]] $X$ to $Y$ and an injective function from $Y$ to $Z$. Denote them by $f$ and $g$. By [[composition-of-functions|composition of functions]], $g \circ f$ is a function from $X$ to $Z$. By [[composition-preserves-injectivity|composition preserves injectivity]], $g \circ f$ is injective. Hence $X$ [[embedding|embeds into]] $Z$.
