---
aliases:
  - Equivalence Classes of Related Classes
  - equivalence classes of related classes
  - Equivalence Class of Related Classes
  - equivalence class of related classes
type: theorem
lean:
  - lean/MkLib/SetTheory/Theorems/EquivalenceClassCharacterization.lean
status: reviewed
category: Set Theory
sub-category: Relations and Functions
update: 2026-12-14
---

## _Statement_

If $R$ is an [[equivalence-relation|equivalence relation]] on $X$, then two elements of $X$ have the same [[equivalence-class|equivalence class]] if and only if they are related by $R$; i.e., for each $x,y \in X$,
$$
\Eqclass{x}{R} = \Eqclass{y}{R} \iff xRy.
$$

## _Proof_

Let $R$ be an equivalence relation on $X$, and let $x, y \in X$. By the [[singleton-image-criterion-theorem|singleton image criterion theorem]], $R[\Class{x}] = R[\Class{y}]$ if and only if $xRy$. By the definition of the [[equivalence-class|equivalence class]], $\Eqclass{x}{R} = R[\Class{x}]$ and $\Eqclass{y}{R} = R[\Class{y}]$. Hence $\Eqclass{x}{R} = \Eqclass{y}{R}$ if and only if $xRy$.
