---
aliases:
  - Equivalence Relation
  - equivalence relation
  - Equivalence Relations
  - equivalence relations
  - Equivalence Class
  - equivalence class
  - Equivalence Classes
  - equivalence classes
type: definition
lean:
  - lean/MkLib/SetTheory/Definitions/RelationProperties/EquivalenceRelation.lean
status: reviewed
category: Set Theory
sub-category: Relations and Functions
update: 2026-12-27
---

## _Statement_

For any class $X$, let $R$ be a [[relation|relation]] on $X$. Then $R$ is an _equivalence relation_ on $X$ if and only if $R$ is [[reflexive|reflexive]] on $X$, [[symmetric|symmetric]], and [[transitive|transitive]].

## _Convention_

#### The equivalence class

For any class $X$, let $R$ be an equivalence relation on $X$. For any class $x$, the [[relation|image]] under $R$ of the [[axiom-schema-of-class-comprehension|singleton]] $\Class{x}$ is called the _equivalence class_ of $x$ under $R$, and we write
$$
\Eqclass{x}{R} := R[\Class{x}].
$$
For any sets $x$ and $y$, by the definition of the image, $y \in R[\Class{x}]$ if and only if there is an $x' \in \Class{x}$ such that $x'Ry$. Since $x$ is a set, $x$ is the only member of $\Class{x}$, and therefore
$$
y \in \Eqclass{x}{R} \iff xRy.
$$
For any class $x$, if $x$ is a proper class, then $\Class{x}$ has no member, and therefore $\Eqclass{x}{R}$ has no member.

#### Representatives

A _representative_ of an equivalence class is an element of that class. When one element is chosen from each equivalence class, the chosen element is also called the representative of its class.

For any class $X$, let $R$ be an equivalence relation on $X$. For an element $x$ of $X$, the class $x$ is the one used to form $\Eqclass{x}{R}$, and it is called the representative of $\Eqclass{x}{R}$. It is a representative in the first sense as well, since $x \in \Eqclass{x}{R}$: this is the theorem that an [[equivalence-class-contains-its-representative|equivalence class contains its representative]], whose ground is that $R$ is reflexive on $X$, so that $xRx$. The statement of that theorem does not use the word, which stands only in its name. The equivalence class is also the class named in the theorem on [[equivalence-classes-are-equal|equivalence classes are equal]].
