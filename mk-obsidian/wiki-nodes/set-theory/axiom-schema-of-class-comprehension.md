---
aliases:
  - Axiom Schema of Class-Comprehension
  - axiom schema of class-comprehension
  - Schema of Class-Comprehension
  - schema of class-comprehension
  - Class-Comprehension
  - class-comprehension
  - Class Comprehension
  - class comprehension
  - Classification Axiom-Scheme
  - classification axiom-scheme
  - Define
  - define
  - Defines
  - defines
  - Defined
  - defined
  - Defining
  - defining
  - Class-Builder
  - class-builder
  - Class-Builders
  - class-builders
  - Singleton
  - singleton
  - Singletons
  - singletons
type: axiom
lean:
  - lean/MkLib/SetTheory/Axioms/SchemaOfClassComprehension.lean
drafted: true
ready: true
reviewed: false
published: false
update: 2026-12-08
---

## _Statement_

Let $\phi$ be a formula whose free variables are among $v_0, \ldots, v_n$; not every $v_i$ need occur free in $\phi$. For classes $x, x_1, \ldots, x_n$, write $\phi(x, x_1, \ldots, x_n)$ for the result of putting $x$ for $v_0$ and $x_i$ for $v_i$ in $\phi$, for each $i$ with $1 \le i \le n$. Then, for all classes $x_1, \ldots, x_n$, there exists a class $Y$ whose members are exactly the sets $x$ that satisfy $\phi(x, x_1, \ldots, x_n)$. In symbols,
$$
\forall x_1 \ldots \forall x_n\, \exists Y\, \forall x\, \bigl(x \in Y \iff (\phi(x, x_1, \ldots, x_n) \land \IsElement(x))\bigr).
$$

## _Convention_

For all classes $x_1, \ldots, x_n$, the statement provides a class $Y$ such that, for every class $u$,
$$
u \in Y \iff \bigl(\phi(u, x_1, \ldots, x_n) \land \IsElement(u)\bigr).
$$
We write $\Class{x : \phi(x, x_1, \ldots, x_n)}$, the _class-builder notation_, for this class; thus, for all classes $x_1, \ldots, x_n$ and every class $u$,
$$
u \in \Class{x : \phi(x, x_1, \ldots, x_n)} \iff \bigl(\phi(u, x_1, \ldots, x_n) \land \IsElement(u)\bigr).
$$

When $\phi$ has no parameters, that is, when $n = 0$, we write $\Class{x : \phi(x)}$.

For any fixed $k$, the finite enumeration $\Class{a_1, \ldots, a_k}$ abbreviates $\Class{x : x = a_1 \lor \cdots \lor x = a_k}$; thus $\Class{a, b}$ is the case $k = 2$. The case $k = 1$, $\Class{a}$, is the _singleton_ of $a$; its only member is $a$ when $a$ is a set, and it has no member when $a$ is a proper class. A notation such as $\Class{a_1, a_2, \ldots}$, with no fixed final term, is sometimes used informally, but only as a stand-in for some formula $\phi$ that has not been written out. An infinite disjunction $x = a_1 \lor x = a_2 \lor \cdots$ is not itself a formula, since formulas are finite strings of symbols, so infinite enumeration is not formally permitted.

## _Remark_

### On extensionality and the class-builder

The class-builder denotes one class by the [[axiom-of-extensionality|axiom of extensionality]]. For all classes $x_1, \ldots, x_n$, there is at most one class $Y$ such that, for every class $u$,
$$
u \in Y \iff \bigl(\phi(u, x_1, \ldots, x_n) \land \IsElement(u)\bigr),
$$
and the statement provides one.

A formal proof can do without the class-builder and keep only an equivalence. The proof of [[russells-paradox|Russell’s paradox]] can be written in that form. For every class $x$,
$$
x \in R \iff (x \notin x \land \IsElement(x)).
$$
Where a proof is written in this form, the axiom of extensionality is not cited.
