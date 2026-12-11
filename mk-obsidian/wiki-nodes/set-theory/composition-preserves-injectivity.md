---
aliases:
  - Composition Preserves Injectivity
  - composition preserves injectivity
  - Injective Composition
  - injective composition
type: theorem
lean:
  - lean/MkLib/SetTheory/Theorems/RelationComposeInjective.lean
drafted: true
ready: true
reviewed: false
published: false
update: 2026-12-08
---

## _Statement_

If $f$ and $g$ are [[injective|injective]], then their [[relation-composition|composition]] $g \circ f$ is injective.

## _Proof_

Let $x$ and $x'$ be elements of the [[relation|domain]] of $g \circ f$, and suppose that the [[function|value]] of $g \circ f$ at $x$ equals its value at $x'$. By the definition of [[relation-composition|composition]] and of the value, $(g \circ f)(x) = g(f(x))$ and $(g \circ f)(x') = g(f(x'))$. Since $g$ is [[injective|injective]], $f(x) = f(x')$. Since $f$ is injective, $x = x'$.
