---
aliases:
  - Order Isomorphism
  - order isomorphism
  - Order Isomorphisms
  - order isomorphisms
type: definition
lean:
  - lean/MkLib/SetTheory/Definitions/Orderings/OrderIsomorphism.lean
status: ready
category: Set Theory
sub-category: Ordering
update: 2026-12-22
---

## _Statement_

For any classes $f$, $X$, $Y$, $R_X$, and $R_Y$, $f$ is an _order isomorphism_ between $X$ and $Y$ with respect to $R_X$ and $R_Y$ if and only if $f$ is a [[bijective|bijection]] between $X$ and $Y$ and, for each $x, y \in X$, $x R_X y$ if and only if $f(x) R_Y f(y)$, where $f(x)$ is the [[function|value]] of $f$ at $x$.
