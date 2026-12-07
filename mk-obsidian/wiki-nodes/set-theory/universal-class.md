---
aliases:
  - Universal Class
  - universal class
  - Universal Classes
  - universal classes
type: definition
lean:
  - lean/MkLib/SetTheory/Theorems/UniversalClassExists.lean
  - lean/MkLib/SetTheory/Definitions/Classes/UniversalClass.lean
drafted: true
ready: true
reviewed: false
published: false
update: 2026-12-07
---

## _Statement_

The _universal class_ $\Universe$ is the class of all sets:
$$
\Universe := \Class{x : \IsElement(x)}.
$$

## _Existence_

By the [[axiom-schema-of-class-comprehension|axiom schema of class-comprehension]] applied to the formula $\IsElement(x)$, there is a class $X$ such that, for every class $x$,
$$
x \in X \iff (\IsElement(x) \land \IsElement(x)).
$$

Let $x$ be a class. If $x \in X$, then $\IsElement(x)$, as one conjunct of the right-hand side. If $\IsElement(x)$, then both conjuncts hold, and so $x \in X$. Thus, for every class $x$,
$$
x \in X \iff \IsElement(x).
$$
