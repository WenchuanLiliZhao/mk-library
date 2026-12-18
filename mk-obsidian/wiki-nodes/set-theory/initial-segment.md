---
aliases:
  - Initial Segment
  - initial segment
  - Initial Segments
  - initial segments
type: definition
lean:
  - lean/MkLib/SetTheory/Definitions/Orderings/InitialSegment.lean
status: ready
category: Set Theory
sub-category: Ordering
update: 2026-12-17
---

## _Statement_

For any ${\prec}$, $X$, and $a$, the _initial segment_ of $X$ determined by $a$ under ${\prec}$, written $\Seg_{{\prec}}(a)$, is [[axiom-schema-of-class-comprehension|defined]] as the class of those elements $x$ of $X$ for which $a$ is a set and the [[ordered-pair|ordered pair]] of $x$ and $a$ lies in ${\prec}$; i.e.,
$$
\Seg_{{\prec}}(a) := \Class{x : x \in X \land \IsElement(a) \land \Tuple{x, a} \in {\prec}}.
$$
