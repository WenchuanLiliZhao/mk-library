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
update: 2026-12-27
---

## _Statement_

For any class $X$, let $R$ be a [[relation|relation]] on $X$. For any set $a$, the _initial segment_ of $X$ determined by $a$ under $R$, written $\Seg_{R}(a)$, is [[axiom-schema-of-class-comprehension|defined]] as the class of those elements $x$ of $X$ for which $xRa$; i.e.,
$$
\Seg_{R}(a) := \Class{x : x \in X \land xRa}.
$$

## _Verification_

The definition has the parameters $R$, $X$, and $a$, although the notation $\Seg_{R}(a)$ leaves $X$ unwritten. We verify that, for any class $X$, any relation $R$ on $X$, and any set $a$, the class it names exists, and we then determine its members.

For any class $X$, let $R$ be a relation on $X$. For any set $a$, by the [[axiom-schema-of-class-comprehension|axiom schema of class-comprehension]], there exists a class $Y$ such that, for any class $x$, $x \in Y$ if and only if $x$ is a set, $x \in X$, and the [[ordered-pair|ordered pair]] $\Tuple{x, a}$ belongs to $R$. The initial segment $\Seg_{R}(a)$ is such a $Y$, so, for any class $x$, $x \in \Seg_{R}(a)$ if and only if $x$ is a set, $x \in X$, and $\Tuple{x, a} \in R$. For any $x \in X$, the condition $x \in X$ already holds, and $x$ is a set, since every member of a class is a set; thus
$$
x \in \Seg_{R}(a) \iff xRa.
$$
