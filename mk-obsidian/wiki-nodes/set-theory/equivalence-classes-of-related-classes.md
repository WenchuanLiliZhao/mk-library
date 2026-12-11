---
aliases:
  - Equivalence Classes of Related Classes
  - equivalence classes of related classes
  - Equivalence Class of Related Classes
  - equivalence class of related classes
type: theorem
lean:
  - lean/MkLib/SetTheory/Theorems/EquivalenceClassCharacterization.lean
drafted: true
ready: true
reviewed: false
published: false
update: 2026-12-08
---

## _Statement_

If $R$ is an [[equivalence-relation|equivalence relation]] on a class $X$, then two elements of $X$ are related by $R$ if and only if they have the same [[equivalence-class|equivalence class]]; i.e.,
$$
(x \in X \land y \in X) \implies (xRy \iff \Eqclass{x}{R} = \Eqclass{y}{R}).
$$

## _Proof_

Let $R$ be an equivalence relation on a class $X$, and let $x, y \in X$. By the definition of an [[equivalence-relation|equivalence relation]], $R$ is [[symmetric|symmetric]] and [[transitive|transitive]]. Since $x \in X$ and $y \in X$, $x$ and $y$ are sets.

For a set $a$, the [[equivalence-class|equivalence class]] $\Eqclass{a}{R}$ is the [[relation|image]] of the [[axiom-schema-of-class-comprehension|singleton]] $\Class{a}$ under $R$, and the only member of $\Class{a}$ is $a$. Hence, for every set $a$ and every class $u$,
$$
u \in \Eqclass{a}{R} \iff (aRu \land \IsElement(u)).
$$
This biconditional is the description of the equivalence class.

($\Rightarrow$) Suppose $xRy$. Since $R$ is [[symmetric|symmetric]], $yRx$. Let $z$ be any class. If $z \in \Eqclass{x}{R}$, the description gives $xRz$ and that $z$ is a set. Since $R$ is [[transitive|transitive]], $yRx$ and $xRz$ give $yRz$, and the description yields $z \in \Eqclass{y}{R}$. If $z \in \Eqclass{y}{R}$, the description gives $yRz$ and that $z$ is a set. Since $R$ is [[transitive|transitive]], $xRy$ and $yRz$ give $xRz$, and the description yields $z \in \Eqclass{x}{R}$. The two equivalence classes therefore have the same members, and the [[axiom-of-extensionality|axiom of extensionality]] gives $\Eqclass{x}{R} = \Eqclass{y}{R}$.

($\Leftarrow$) Suppose $\Eqclass{x}{R} = \Eqclass{y}{R}$. Since an [[equivalence-class-contains-its-representative|equivalence class contains its representative]], $x \in \Eqclass{x}{R}$, and hence $x \in \Eqclass{y}{R}$. The description gives $yRx$, and since $R$ is [[symmetric|symmetric]], $xRy$.
