---
aliases:
  - Power Class
  - power class
  - Power Classes
  - power classes
  - power set
  - power sets
  - Power Set
  - Power Sets
type: definition
lean:
  - lean/MkLib/SetTheory/Definitions/Classes/PowerClass.lean
status: reviewed
category: Set Theory
sub-category: Classes and Membership
update: 2026-12-13
---

## _Statement_

For any $X$, the _power class_ $\Power{X}$ of $X$, the class of all sets that are subclasses of $X$, is [[axiom-schema-of-class-comprehension|defined]] by
$$
\Power{X} := \Class{S : S \subseteq X \land \IsElement(S)}.
$$

$\Power{X}$ is called a *power set* when $\Power{X}$ is a set.
