---
aliases:
  - Embedding Is Transitive
  - embedding is transitive
type: theorem
lean:
  - lean/MkLib/SetTheory/Theorems/EmbedsIntoTransitive.lean
status: reviewed
category: Set Theory
sub-category: Functions
update: 2026-12-13
---

## _Statement_

If $X$ [[injective|embeds into]] $Y$ and $Y$ embeds into $Z$, then $X$ embeds into $Z$; i.e.,
$$
(X \Embedto Y \land Y \Embedto Z) \implies X \Embedto Z.
$$

## _Proof_

Since $X \Embedto Y$ and $Y \Embedto Z$, there is an [[injective|injection]] between $X$ and $Y$ whose domain is $X$ and an injection between $Y$ and $Z$ whose domain is $Y$. Denote them by $f$ and $g$. By [[composition-of-functions|composition of functions]], $g \circ f$ is a function $\subseteq X \times Z$ whose domain is $X$. By [[composition-preserves-injectivity|composition preserves injectivity]], $g \circ f$ is injective. Hence $X \Embedto Z$.
