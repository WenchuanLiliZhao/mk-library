---
aliases:
  - Russell’s Paradox
  - Russell’s paradox
  - Russell’s Antinomy
  - Russell’s antinomy
type: theorem
lean:
  - lean/MkLib/SetTheory/Theorems/RussellClassNotElement.lean
status: reviewed
category: Set Theory
sub-category: Classes and Membership
update: 2026-12-22
---

## _Statement_

We [[axiom-schema-of-class-comprehension|define]] $R := \Class{x : x \notin x}$. Then, $R$ is not a set; namely, $\lnot \IsElement(R)$.

## _Proof_

By the construction of $R$, for any class $x$,
$$
x \in R \iff (x \notin x \land \IsElement(x)).
$$

For $R$ itself,
$$
R \in R \iff (R \notin R \land \IsElement(R)).
$$

Suppose that $R$ is a set. Then the preceding equivalence yields
$$
R \in R \iff R \notin R.
$$

No statement is equivalent to its negation, so the supposition is false. Hence $R$ is not a set.

## _Remark_

### On the restriction to sets

The proof shows why the schema admits only sets as members of the class it produces. If the conjunct $\IsElement(x)$ were absent, the membership law of $R$ would read, for any class $x$,
$$
x \in R \iff x \notin x,
$$
and its case $x = R$ would be $R \in R \iff R \notin R$, which is impossible. With the conjunct present, $R \in R \iff R \notin R$ follows only from the assumption that $R$ is a set, and the proof refutes that assumption.
