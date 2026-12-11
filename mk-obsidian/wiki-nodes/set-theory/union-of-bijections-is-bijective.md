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
update: 2026-12-10
---

## _Statement_

Let $f$ be a [[bijective|bijection]] mapping from a class $X$ to a class $Y$, and let $g$ be a bijection mapping from a class $X'$ to a class $Y'$. If $X$ and $X'$ are [[intersection|disjoint]], and $Y$ and $Y'$ are disjoint, then the [[union|union]] $f \cup g$ is a bijection from $X \cup X'$ to $Y \cup Y'$.

## _Proof_

By the definition of a [[bijective|bijection]], $f$ is an injection mapping from $X$ to $Y$ and a surjection mapping from $X$ onto $Y$, and $g$ is an injection mapping from $X'$ to $Y'$ and a surjection mapping from $X'$ onto $Y'$. Since $X$ and $X'$ are disjoint and $Y$ and $Y'$ are disjoint, the [[union-of-injections-is-injective|union of injections is injective]] gives that $f \cup g$ is an injection from $X \cup X'$ to $Y \cup Y'$. Since $X$ and $X'$ are disjoint, the [[union-of-surjections-is-surjective|union of surjections is surjective]] gives that $f \cup g$ is a surjection from $X \cup X'$ onto $Y \cup Y'$. By the definition of a [[bijective|bijection]], $f \cup g$ is a bijection from $X \cup X'$ to $Y \cup Y'$.
