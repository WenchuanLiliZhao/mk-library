---
aliases:
  - Cartesian Product
  - Cartesian product
  - cartesian product
  - Cartesian Products
  - Cartesian products
  - cartesian products
type: definition
lean:
  - lean/MkLib/SetTheory/Definitions/PairsAndProducts/CartesianProduct.lean
status: reviewed
category: Set Theory
sub-category: Cartesian product
update: 2026-12-27
---

## _Statement_

For any classes $X$ and $Y$, the _Cartesian product_ $X \times Y$ is [[axiom-schema-of-class-comprehension|defined]] as the class of all [[ordered-pair|ordered pairs]] $\Tuple{x, y}$ with $x \in X$ and $y \in Y$; i.e.,
$$
X \times Y := \Class{\Tuple{x, y} : x \in X \land y \in Y}.
$$

## _Verification_

The definition has the parameters $X$ and $Y$. We verify that, for any classes $X$ and $Y$, the class it names exists, and we then determine its members.

For any classes $X$ and $Y$, by the [[axiom-schema-of-class-comprehension|axiom schema of class-comprehension]], there exists a class $Z$ such that, for any class $p$, $p \in Z$ if and only if $p$ is a set and there are sets $x$ and $y$ such that $p = \Tuple{x, y}$, $x \in X$, and $y \in Y$. The Cartesian product $X \times Y$ is such a $Z$. Since an [[ordered-pair-is-a-set|ordered pair is a set]], the condition that $p$ is a set already follows from the existence of such sets $x$ and $y$; thus, for any class $p$,
$$
p \in X \times Y \iff \exists x\, \exists y\, \bigl(\IsElement(x) \land \IsElement(y) \land p = \Tuple{x, y} \land x \in X \land y \in Y\bigr).
$$
