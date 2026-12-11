---
aliases:
  - Universal Class Superclass
  - universal class superclass
type: theorem
lean:
  - lean/MkLib/SetTheory/Definitions/Classes/UniversalClassSuperclass.lean
drafted: true
ready: true
reviewed: false
published: false
update: 2026-12-08
---

## _Statement_

Every class is a subclass of the [[universal-class|universal class]]; i.e.,
$$
\forall X\, (X \subseteq \Universe).
$$

## _Proof_

Let $X$ be a class, and let $x \in X$. Then $x$ is a set. By the definition of the [[universal-class|universal class]], a class belongs to $\Universe$ if and only if it is a set, so $x \in \Universe$. Hence $X \subseteq \Universe$.
