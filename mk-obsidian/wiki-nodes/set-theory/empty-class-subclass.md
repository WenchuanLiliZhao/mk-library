---
aliases:
  - Empty Class Subclass
  - empty class subclass
type: theorem
lean:
  - lean/MkLib/SetTheory/Definitions/Classes/EmptyClassSubclass.lean
drafted: true
ready: true
reviewed: false
published: false
update: 2026-12-07
---

## _Statement_

The [[empty-class|empty class]] is the subclass of all classes; i.e.,
$$
\forall X\, (\emptyset \subseteq X).
$$

## _Proof_

Let $X$ be a class. By the definition of the [[empty-class|empty class]], for every class $x$,
$$
x \in \emptyset \iff (x \ne x \land \IsElement(x)).
$$

No class $x$ satisfies $x \ne x$, so no class belongs to $\emptyset$. Hence $\emptyset \subseteq X$.
