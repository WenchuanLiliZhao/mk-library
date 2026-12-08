---
aliases:
  - Well-Founded
  - Well Founded
  - well founded
  - well-founded by
  - Well-founded by
type: definition
lean:
  - lean/MkLib/SetTheory/Definitions/Orderings/WellFounded.lean
drafted: true
ready: true
reviewed: false
published: false
update: 2026-12-08
---

## _Statement_

Let $X$ be a class, and let $R$ be a [[relation|relation]] on $X$. Then $X$ is _well-founded by_ $R$ if and only if, for every non-empty subclass $Y$ of $X$, some element $x$ of $Y$ satisfies $xRy$ or $x = y$ for every element $y$ of $Y$; i.e.,
$$
\forall Y\, \bigl( (Y \subseteq X \land \exists y\,(y \in Y)) \implies \exists x\, \bigl( x \in Y \land \forall y\,(y \in Y \implies (xRy \lor x = y)) \bigr) \bigr).
$$
