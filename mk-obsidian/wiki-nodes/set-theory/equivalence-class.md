---
aliases:
  - Equivalence Class
  - equivalence class
  - Equivalence Classes
  - equivalence classes
type: definition
lean:
  - lean/MkLib/SetTheory/Definitions/RelationProperties/EquivalenceClass.lean
drafted: true
ready: true
reviewed: false
published: false
update: 2026-12-08
---

## _Statement_

Let $X$ be a class, and let $R$ be an [[equivalence-relation|equivalence relation]] on $X$. For a class $x$, the _equivalence class_ of $x$ under $R$ is the [[relation|image]] under $R$ of the [[axiom-schema-of-class-comprehension|singleton]] $\Class{x}$; i.e.,
$$
\Eqclass{x}{R} := R[\Class{x}].
$$

## _Convention_

A _representative_ of an equivalence class is an element of that class. When one element is chosen from each equivalence class, the chosen element is also called the representative of its class.

For an element $x$ of $X$, the class $x$ is the one used to form $\Eqclass{x}{R}$, and it is called the representative of $\Eqclass{x}{R}$. It is a representative in the first sense as well, since $x \in \Eqclass{x}{R}$: this is the theorem that an [[equivalence-class-contains-its-representative|equivalence class contains its representative]], whose ground is that $R$ is [[reflexive|reflexive]] on $X$, so that $xRx$. The statement of that theorem does not use the word, which stands only in its name. The proof of the theorem on [[equivalence-classes-of-related-classes|equivalence classes of related classes]] invokes that name in its direction ($\Leftarrow$), to pass from $\Eqclass{x}{R} = \Eqclass{y}{R}$ to $x \in \Eqclass{y}{R}$.
