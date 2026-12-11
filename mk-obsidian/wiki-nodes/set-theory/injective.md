---
aliases:
  - Injective
  - injective
  - Injection
  - injection
  - Injections
  - injections
  - into
  - Into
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
drafted: true
ready: true
reviewed: false
published: false
update: 2026-12-10
---

## _Statement_

A [[function|function]] $f$ is _injective_ (or an *injection*) if and only if
$$
f(x) = f(x') \implies x = x'.
$$
for all elements $x$ and $x'$ of the [[relation|domain]] of $f$.

## _Convention_

For classes $X$ and $Y$, a [[function|function]] from $X$ to $Y$ that is injective is called a function from $X$ _into_ $Y$.

For classes $X$ and $Y$, $X$ _embeds into_ $Y$, written $X \Embedto Y$, when there is an injection from $X$ to $Y$. The phrase reads that existence, and it adds no further assertion.
