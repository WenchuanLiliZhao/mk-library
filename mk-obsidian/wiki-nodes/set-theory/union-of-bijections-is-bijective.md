---
aliases:
  - Union of Bijections Is Bijective
  - union of bijections is bijective
type: theorem
lean:
  - lean/MkLib/SetTheory/Theorems/UnionOfBijectionsIsBijective.lean
status: reviewed
category: Set Theory
sub-category: Functions
update: 2026-12-13
---

## _Statement_

Let $f$ be a [[bijective|bijection]] between $X$ and $Y$, and let $g$ be a bijection between $X'$ and $Y'$. If $X$ and $X'$ are [[intersection|disjoint]], and $Y$ and $Y'$ are disjoint, then the [[union|union]] $f \cup g$ is a bijection between $X \cup X'$ and $Y \cup Y'$.

## _Proof_

By the definition of a [[bijective|bijection]], $f$ is an injection between $X$ and $Y$ whose domain is $X$ and a [[function|function]] $\subseteq X \times Y$ whose domain is $X$ and which is surjective onto $Y$, and $g$ is an injection between $X'$ and $Y'$ whose domain is $X'$ and a function $\subseteq X' \times Y'$ whose domain is $X'$ and which is surjective onto $Y'$. Since $X$ and $X'$ are disjoint and $Y$ and $Y'$ are disjoint, the [[union-of-injections-is-injective|union of injections is injective]] gives that $f \cup g$ is an injection between $X \cup X'$ and $Y \cup Y'$ whose domain is $X \cup X'$. Since $X$ and $X'$ are disjoint, the [[union-of-surjections-is-surjective|union of surjections is surjective]] gives that $f \cup g$ is a function $\subseteq (X \cup X') \times (Y \cup Y')$ whose domain is $X \cup X'$ and which is surjective onto $Y \cup Y'$. By the definition of a [[bijective|bijection]], $f \cup g$ is a bijection between $X \cup X'$ and $Y \cup Y'$.
