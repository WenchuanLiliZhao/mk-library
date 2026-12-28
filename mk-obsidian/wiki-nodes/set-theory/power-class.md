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
update: 2026-12-22
---

## _Statement_

For any class $X$, the _power class_ $\Power{X}$ of $X$, the class of all sets that are subclasses of $X$, is [[axiom-schema-of-class-comprehension|defined]] by
$$
\Power{X} := \Class{S : S \subseteq X \land \IsElement(S)}.
$$

$\Power{X}$ is called a *power set* when $\Power{X}$ is a set.

## _Verification_

The definition has the parameter $X$. We verify that, for any class $X$, the class it names exists, and we then determine its members.

For any class $X$, by the [[axiom-schema-of-class-comprehension|axiom schema of class-comprehension]], there exists a class $Y$ such that, for any class $S$, $S \in Y$ if and only if $\IsElement(S)$, $S \subseteq X$, and $S$ is a set. The power class $\Power{X}$ is such a $Y$. Since the condition $\IsElement(S) \land S \subseteq X$ already requires that $S$ is a set, the further condition adds nothing; thus, for any class $S$,
$$
S \in \Power{X} \iff (\IsElement(S) \land S \subseteq X).
$$
