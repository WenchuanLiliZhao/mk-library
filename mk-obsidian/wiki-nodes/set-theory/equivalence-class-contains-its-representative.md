---
aliases:
  - Equivalence Class Contains Its Representative
  - equivalence class contains its representative
type: theorem
lean:
  - lean/MkLib/SetTheory/Theorems/EquivalenceClassSelf.lean
status: reviewed
category: Set Theory
sub-category: Relations and Functions
update: 2026-12-13
---

## _Statement_

If $R$ is an [[equivalence-relation|equivalence relation]] on $X$, then every element of $X$ belongs to its own [[equivalence-class|equivalence class]]; i.e.,
$$
x \in X \implies x \in \Eqclass{x}{R}.
$$

## _Proof_

Let $R$ be an equivalence relation on $X$, and let $x \in X$. By the definition of an [[equivalence-relation|equivalence relation]], $R$ is [[reflexive|reflexive]] on $X$, so $xRx$. Since $x \in X$, $x$ is a set. The [[equivalence-class|equivalence class]] $\Eqclass{x}{R}$ is the [[relation|image]] of the [[axiom-schema-of-class-comprehension|singleton]] $\Class{x}$ under $R$, and the set $x$ belongs to $\Class{x}$. Since $xRx$, $x$ belongs to this image. Hence $x \in \Eqclass{x}{R}$.
