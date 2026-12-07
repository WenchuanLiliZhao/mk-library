---
aliases:
  - Membership Induction
  - membership induction
type: theorem
lean:
  - lean/MkLib/SetTheory/Theorems/MembershipInduction.lean
drafted: true
ready: true
reviewed: false
published: false
update: 2026-12-07
---

## _Statement_

Let $\phi$ be a formula in which the variable $z$ may occur free, possibly together with other free variables, and write $\phi(w)$ for the result of putting $w$ for $z$ in $\phi$. Suppose that $\phi$ holds of a set $z$ whenever it holds of every member of $z$; i.e.,
$$
\forall z\,\bigl((\IsElement(z) \land \forall w\,(w \in z \implies \phi(w))) \implies \phi(z)\bigr).
$$
Then $\phi$ holds of every set; i.e.,
$$
\forall z\,\bigl(\IsElement(z) \implies \phi(z)\bigr).
$$

## _Proof_

The idea is to apply the [[axiom-of-foundation|axiom of foundation]] to the class of sets of which $\phi$ fails.

We [[axiom-schema-of-class-comprehension|define]] $C := \Class{x : \lnot \phi(x)}$, so that, for every class $x$,
$$
x \in C \iff (\lnot \phi(x) \land \IsElement(x)).
$$

Let $z$ be a set. Suppose, for a contradiction, that $\phi(z)$ fails. By the membership law of $C$, $z \in C$. By the definition of the [[empty-class|empty class]], no class belongs to $\emptyset$, and therefore $C \ne \emptyset$.

By the [[axiom-of-foundation|axiom of foundation]], some $y \in C$ has no member in $C$. By the membership law of $C$, $\lnot \phi(y)$, and $y$ is a set. Let $w \in y$. Then $w$ is a set, since it is a member of a class, and $w \notin C$. By the membership law of $C$, $\phi(w)$. Thus $\phi$ holds of every member of $y$, and the hypothesis gives $\phi(y)$, which contradicts $\lnot \phi(y)$. Therefore $\phi(z)$.
