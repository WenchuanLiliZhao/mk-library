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
status: reviewed
category: Set Theory
sub-category: Ordering
update: 2026-12-27
---

## _Statement_

For any class $X$, let $R$ be a [[relation|relation]] on $X$. Then $X$ is _well-founded by_ $R$ if and only if, for every non-empty subclass $Y$ of $X$, some $x \in Y$ satisfies $xRy$ or $x = y$ for each $y \in Y$; i.e.,
$$
\begin{aligned}
&\forall Y\, \bigl( (Y \subseteq X \land \exists y\,(y \in Y)) \\
&\quad \implies \exists x\, \bigl( x \in Y \land \forall y\,(y \in Y \implies (xRy \lor x = y)) \bigr) \bigr).
\end{aligned}
$$
