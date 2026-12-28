---
aliases:
  - Induced Relation
  - induced relation
  - Induced Relations
  - induced relations
  - Relation Induced by
  - relation induced by
  - Relations Induced by
  - relations induced by
type: definition
lean:
  - lean/MkLib/SetTheory/Definitions/Orderings/RelationInduced.lean
status: reviewed
category: Set Theory
sub-category: Ordering
update: 2026-12-27
---

## _Statement_

For any classes $R$ and $X$, the _relation induced by_ $R$ on $X$, written $S$, is [[axiom-schema-of-class-comprehension|defined]] as the class of [[ordered-pair|ordered pairs]] $\Tuple{x, y}$ of elements of $X$ for which $\Tuple{x, y} \in R$ or $x = y$; i.e.,
$$
S := \Class{\Tuple{x, y} : x \in X \land y \in X \land (\Tuple{x, y} \in R \lor x = y)}.
$$

## _Verification_

The definition has the parameters $R$ and $X$, although the letter $S$ leaves both unwritten. We verify that, for any classes $R$ and $X$, the class it names exists, and we then determine its members.

For any classes $R$ and $X$, by the [[axiom-schema-of-class-comprehension|axiom schema of class-comprehension]], there exists a class $Y$ such that, for any class $p$, $p \in Y$ if and only if $p$ is a set and there are sets $x$ and $y$ such that $p = \Tuple{x, y}$, $x \in X$, $y \in X$, and either $\Tuple{x, y} \in R$ or $x = y$. The relation $S$ induced by $R$ on $X$ is such a $Y$, so, for any class $p$, $p \in S$ if and only if $p$ is a set and there are sets $x$ and $y$ such that $p = \Tuple{x, y}$, $x \in X$, $y \in X$, and either $\Tuple{x, y} \in R$ or $x = y$. For any $x, y \in X$, $x$ and $y$ are sets, since every member of a class is a set. If $\Tuple{x, y} \in S$, this membership law gives $x'$ and $y'$ such that $x'$ and $y'$ are sets, $\Tuple{x, y} = \Tuple{x', y'}$, $x' \in X$, $y' \in X$, and $\Tuple{x', y'} \in R$ or $x' = y'$; the [[ordered-pair-characterization|ordered pair characterization]] gives $x = x'$ and $y = y'$, so $\Tuple{x, y} \in R$ or $x = y$. If $\Tuple{x, y} \in R$ or $x = y$, then $x$ and $y$ are such sets for $p = \Tuple{x, y}$, and $\Tuple{x, y}$ is a set, since an [[ordered-pair-is-a-set|ordered pair is a set]], so $\Tuple{x, y} \in S$. Thus, for any $x, y \in X$,
$$
\Tuple{x, y} \in S \iff (\Tuple{x, y} \in R \lor x = y).
$$
