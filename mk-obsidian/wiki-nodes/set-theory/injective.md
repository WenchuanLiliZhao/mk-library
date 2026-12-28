---
aliases:
  - Injective
  - injective
  - Injection
  - injection
  - Injections
  - injections
  - Embedding
  - embedding
  - Embeddings
  - embeddings
  - embed into
  - Embed into
  - embeds into
  - Embeds into
  - embedded into
  - Embedded into
  - embedding into
  - Embedding into
type: definition
lean:
  - lean/MkLib/SetTheory/Definitions/Functions/Injective.lean
status: reviewed
category: Set Theory
sub-category: Functions
update: 2026-12-22
---

## _Statement_

A [[function|function]] $f$ is _injective_ (or an *injection*) if and only if
$$
f(x) = f(x') \implies x = x'.
$$
for each $x, x' \in \Dom(f)$, where $\Dom(f)$ is the [[relation|domain]] of $f$.

## _Convention_

For any classes $X$ and $Y$, $X$ _embeds into_ $Y$, written $X \Embedto Y$, when there is an injection between $X$ and $Y$ whose domain is $X$. The phrase reads that existence, and it adds no further assertion.

## _Declaration_

### An injection

- Form: “Let $f$ be an injection”.
- Form: “$f$ is an injection”.
- Expansion: For any class $f$, each form puts in force that $f$ is an injection, and hence that $f$ is a function.
