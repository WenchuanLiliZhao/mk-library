---
aliases:
  - Strict Part
  - strict part
  - Strict Parts
  - strict parts
type: definition
lean:
  - lean/MkLib/SetTheory/Definitions/Orderings/OrderingStrictPart.lean
status: reviewed
category: Set Theory
sub-category: Ordering
update: 2026-12-27
---

## _Statement_

For any classes $R$ and $X$, the _strict part_ of $R$ on $X$, written $P$, is [[axiom-schema-of-class-comprehension|defined]] as the class of [[ordered-pair|ordered pairs]] $\Tuple{x, y}$ of elements of $X$ for which $\Tuple{x, y} \in R$ and $x \ne y$; i.e.,
$$
P := \Class{\Tuple{x, y} : x \in X \land y \in X \land \Tuple{x, y} \in R \land x \ne y}.
$$

## _Verification_

The definition has the parameters $R$ and $X$, although the letter $P$ leaves both unwritten. We verify that, for any classes $R$ and $X$, the class it names exists, and we then determine its members.

For any classes $R$ and $X$, by the [[axiom-schema-of-class-comprehension|axiom schema of class-comprehension]], there exists a class $Y$ such that, for any class $p$, $p \in Y$ if and only if $p$ is a set and there are sets $x$ and $y$ such that $p = \Tuple{x, y}$, $x \in X$, $y \in X$, $x \ne y$, and $\Tuple{x, y} \in R$. The strict part $P$ of $R$ on $X$ is such a $Y$, so, for any class $p$, $p \in P$ if and only if $p$ is a set and there are sets $x$ and $y$ such that $p = \Tuple{x, y}$, $x \in X$, $y \in X$, $x \ne y$, and $\Tuple{x, y} \in R$. For any $x, y \in X$, $x$ and $y$ are sets, since every member of a class is a set. If $\Tuple{x, y} \in P$, this membership law gives $x'$ and $y'$ such that $x'$ and $y'$ are sets, $\Tuple{x, y} = \Tuple{x', y'}$, $x' \in X$, $y' \in X$, $x' \ne y'$, and $\Tuple{x', y'} \in R$; the [[ordered-pair-characterization|ordered pair characterization]] gives $x = x'$ and $y = y'$, so $\Tuple{x, y} \in R$ and $x \ne y$. If $\Tuple{x, y} \in R$ and $x \ne y$, then $x$ and $y$ are such sets for $p = \Tuple{x, y}$, and $\Tuple{x, y}$ is a set, since an [[ordered-pair-is-a-set|ordered pair is a set]], so $\Tuple{x, y} \in P$. Thus, for any $x, y \in X$,
$$
\Tuple{x, y} \in P \iff (\Tuple{x, y} \in R \land x \ne y).
$$
