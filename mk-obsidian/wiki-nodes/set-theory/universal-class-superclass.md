---
aliases:
  - Universal Class Superclass
  - universal class superclass
type: theorem
lean:
  - lean/MkLib/SetTheory/Definitions/Classes/UniversalClassSuperclass.lean
status: reviewed
category: Set Theory
sub-category: Classes and Membership
update: 2026-12-22
---

## _Statement_

Every class is a subclass of the [[universal-class|universal class]]; i.e.,
$$
\forall X\, (X \subseteq \Universe).
$$

## _Proof_

For any class $X$, let $x \in X$. Then $x$ is a set. By the definition of the [[universal-class|universal class]], a class belongs to $\Universe$ if and only if it is a set, so $x \in \Universe$. Hence $X \subseteq \Universe$.
