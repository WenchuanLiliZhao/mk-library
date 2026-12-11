---
aliases:
  - Embedding Is Transitive
  - embedding is transitive
type: theorem
lean:
  - lean/MkLib/SetTheory/Theorems/EmbedsIntoTransitive.lean
drafted: true
ready: true
reviewed: true
published: true
update: 2026-12-10
---

## _Statement_

If $X$ [[injective|embeds into]] $Y$ and $Y$ embeds into $Z$, then $X$ embeds into $Z$; i.e.,
$$
(X \Embedto Y \land Y \Embedto Z) \implies X \Embedto Z.
$$

## _Proof_

Since $X \Embedto Y$ and $Y \Embedto Z$, there is an [[injective|injection]] mapping from $X$ to $Y$ and an injection mapping from $Y$ to $Z$. Denote them by $f$ and $g$. By [[composition-of-functions|composition of functions]], $g \circ f$ is a function from $X$ to $Z$. By [[composition-preserves-injectivity|composition preserves injectivity]], $g \circ f$ is injective. Hence $X \Embedto Z$.
