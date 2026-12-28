---
aliases:
  - Equivalence Classes Are Equal
  - equivalence classes are equal
type: theorem
lean:
  - lean/MkLib/SetTheory/Theorems/EquivalenceClassCharacterization.lean
status: reviewed
category: Set Theory
sub-category: Relations and Functions
update: 2026-12-27
---

## _Statement_

For any class $X$, let $R$ be an [[equivalence-relation|equivalence relation]] on $X$. Then, for each $x, y \in X$, $x$ and $y$ have the same equivalence class if and only if $xRy$; i.e.,
$$
\Eqclass{x}{R} = \Eqclass{y}{R} \iff xRy.
$$

## _Proof_

Let $R$ be an equivalence relation on $X$, and let $x, y \in X$. By the [[singleton-image-criterion-theorem|singleton image criterion theorem]], $R[\Class{x}] = R[\Class{y}]$ if and only if $xRy$. By the notation for the [[equivalence-relation|equivalence class]], $\Eqclass{x}{R} = R[\Class{x}]$ and $\Eqclass{y}{R} = R[\Class{y}]$. Hence $\Eqclass{x}{R} = \Eqclass{y}{R}$ if and only if $xRy$.
