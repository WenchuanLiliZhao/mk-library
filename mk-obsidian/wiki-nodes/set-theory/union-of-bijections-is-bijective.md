---
aliases:
  - Union of Bijections Is Bijective
  - union of bijections is bijective
type: theorem
lean:
  - lean/MkLib/SetTheory/Theorems/UnionOfBijectionsIsBijective.lean
drafted: true
ready: true
reviewed: false
published: false
update: 2026-12-11
---

## _Statement_

Let $f$ be a [[bijective|bijection]] between a class $X$ and a class $Y$, and let $g$ be a bijection between a class $X'$ and a class $Y'$. If $X$ and $X'$ are [[intersection|disjoint]], and $Y$ and $Y'$ are disjoint, then the [[union|union]] $f \cup g$ is a bijection between $X \cup X'$ and $Y \cup Y'$.

## _Proof_

By the definition of a [[bijective|bijection]], $f$ is an injection between $X$ and $Y$ whose domain is $X$ and a function between $X$ and $Y$ whose domain is $X$ and which is surjective onto $Y$, and $g$ is an injection between $X'$ and $Y'$ whose domain is $X'$ and a function between $X'$ and $Y'$ whose domain is $X'$ and which is surjective onto $Y'$. Since $X$ and $X'$ are disjoint and $Y$ and $Y'$ are disjoint, the [[union-of-injections-is-injective|union of injections is injective]] gives that $f \cup g$ is an injection between $X \cup X'$ and $Y \cup Y'$ whose domain is $X \cup X'$. Since $X$ and $X'$ are disjoint, the [[union-of-surjections-is-surjective|union of surjections is surjective]] gives that $f \cup g$ is a function between $X \cup X'$ and $Y \cup Y'$ whose domain is $X \cup X'$ and which is surjective onto $Y \cup Y'$. By the definition of a [[bijective|bijection]], $f \cup g$ is a bijection between $X \cup X'$ and $Y \cup Y'$.
