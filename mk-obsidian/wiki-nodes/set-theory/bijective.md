---
aliases:
  - Bijective
  - bijective
  - Bijection
  - bijection
  - Bijections
  - bijections
  - One-to-One Correspondence
  - one-to-one correspondence
  - One-to-One Correspondences
  - one-to-one correspondences
  - One-One Correspondence
  - one-one correspondence
  - One-One Correspondences
  - one-one correspondences
  - One-to-One
  - one-to-one
  - One-One
  - one-one
  - Equipotent
  - equipotent
type: definition
lean:
  - lean/MkLib/SetTheory/Definitions/Functions/Bijective.lean
status: reviewed
category: Set Theory
sub-category: Functions
update: 2026-12-22
---

## _Statement_

A [[function|function]] $f$ is _bijective_ (or a *bijection*) if and only if $f$ is [[injective|injective]] and $f$ is [[surjective|surjective]].

%%
This comment belongs to the nearest paragraph above, and what follows states that paragraph in full.

A [[function|function]] $f$ is _bijective_ (or a *bijection*) between $X$ and $Y$ if and only if $f$ is a function $\subseteq X \times Y$ whose [[relation|domain]] is $X$, $f$ is [[injective|injective]], and $f$ is [[surjective|surjective]] onto $Y$.
%%

## _Convention_

For any classes $X$ and $Y$, a bijection between $X$ and $Y$ is also called a _one-to-one correspondence_ between $X$ and $Y$, and a _one-one correspondence_ between $X$ and $Y$.

For any classes $X$ and $Y$, $X$ and $Y$ are _equipotent_, written $X \Equipotent Y$, when there is a bijection between $X$ and $Y$. The symbol reads that existence, and it adds no further assertion.

## _Declaration_

### A bijection

- Form: “Let $f$ be a bijection”.
- Form: “$f$ is a bijection”.
- Expansion: For any class $f$, each form puts in force that $f$ is a bijection, and hence that $f$ is a function.

### A bijection between two classes

- Form: “Let $f$ be a bijection between $X$ and $Y$”.
- Form: “$f$ is a bijection between $X$ and $Y$”.
- Expansion: For any classes $f$, $X$, and $Y$, each form puts in force that $f$ is a bijection between $X$ and $Y$, and hence that $f$ is a function.
