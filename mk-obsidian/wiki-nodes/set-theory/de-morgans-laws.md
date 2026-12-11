---
aliases:
  - De Morgan’s Laws
  - de Morgan’s laws
  - De Morgan’s Law
  - de Morgan’s law
  - de Morgan
type: theorem
lean:
  - lean/MkLib/SetTheory/Theorems/DeMorgan.lean
drafted: true
ready: true
reviewed: false
published: false
update: 2026-12-08
---

## _Statement_

Let $\phi(X)$ be a formula in which the class variable $X$ may occur free, and let $\psi(x, X)$ be a formula in which $x$ and $X$ may occur free. Write $E(X)$ for the class [[axiom-schema-of-class-comprehension|defined]] by $\Class{x : \psi(x, X)}$, and let $Y$ be a class.

(i) If some class satisfies $\phi$, then the [[complement|complement]] of the [[union|union]] in $Y$ equals the [[intersection|intersection]] of the complements of the classes $E(X)$ in $Y$; i.e.,
$$
Y \setminus \bigcup_{\phi(X)} E(X) = \bigcap_{\phi(X)} \bigl(Y \setminus E(X)\bigr).
$$

(ii) The complement of the intersection in $Y$ equals the union of the complements of the classes $E(X)$ in $Y$; i.e.,
$$
Y \setminus \bigcap_{\phi(X)} E(X) = \bigcup_{\phi(X)} \bigl(Y \setminus E(X)\bigr).
$$

## _Proof_

Consider first the complement of the union in $Y$. Suppose that some class satisfies $\phi$. For every class $x$, membership in $Y$ yields that $x$ is a set, and the supposition lets the condition $x \in Y$ pass into and out of the quantifier over those classes $X$ that satisfy $\phi$. By the definitions of the [[complement|complement]], the [[union|union]], and the [[intersection|intersection]],
$$
\begin{aligned}
x \in Y \setminus \bigcup_{\phi(X)} E(X)
&\iff (x \in Y \land x \notin \bigcup_{\phi(X)} E(X)) \\
&\iff (x \in Y \land \lnot\exists X\,(\phi(X) \land x \in E(X))) \\
&\iff (x \in Y \land \forall X\,(\phi(X) \implies x \notin E(X))) \\
&\iff \forall X\,\bigl(\phi(X) \implies (x \in Y \land x \notin E(X))\bigr) \\
&\iff \forall X\,\bigl(\phi(X) \implies x \in Y \setminus E(X)\bigr) \\
&\iff x \in \bigcap_{\phi(X)} \bigl(Y \setminus E(X)\bigr).
\end{aligned}
$$
The two classes have the same members, and by the [[axiom-of-extensionality|axiom of extensionality]] they are equal.

Consider next the complement of the intersection in $Y$. For every class $x$, membership in $Y$ again yields that $x$ is a set, so the set-hood required by the intersection is already at hand. By the definitions of the [[complement|complement]], the [[intersection|intersection]], and the [[union|union]],
$$
\begin{aligned}
x \in Y \setminus \bigcap_{\phi(X)} E(X)
&\iff (x \in Y \land x \notin \bigcap_{\phi(X)} E(X)) \\
&\iff (x \in Y \land \lnot\bigl((\forall X\,(\phi(X) \implies x \in E(X))) \land \IsElement(x)\bigr)) \\
&\iff (x \in Y \land \lnot\forall X\,(\phi(X) \implies x \in E(X))) \\
&\iff (x \in Y \land \exists X\,(\phi(X) \land x \notin E(X))) \\
&\iff \exists X\,\bigl(\phi(X) \land (x \in Y \land x \notin E(X))\bigr) \\
&\iff \exists X\,\bigl(\phi(X) \land x \in Y \setminus E(X)\bigr) \\
&\iff x \in \bigcup_{\phi(X)} \bigl(Y \setminus E(X)\bigr).
\end{aligned}
$$
The two classes have the same members, and by the [[axiom-of-extensionality|axiom of extensionality]] they are equal.

## _Remark_

### When no class satisfies $\phi$

Suppose that no class satisfies $\phi$. By the definition of the [[union|union]], the formula $\exists X\,(\phi(X) \land x \in E(X))$ fails for every class $x$, so no class belongs to the union. By the definition of the [[empty-class|empty class]] and the [[axiom-of-extensionality|axiom of extensionality]],
$$
\bigcup_{\phi(X)} E(X) = \emptyset.
$$
By the definition of the [[complement|complement]],
$$
Y \setminus \emptyset = \Class{x : x \in Y \land x \notin \emptyset}.
$$
The condition $x \notin \emptyset$ holds for every class $x$, and every member of $Y$ is a set. The classes $Y \setminus \emptyset$ and $Y$ therefore have the same members, and the complement of the union in $Y$ equals $Y$.

By the definition of the [[intersection|intersection]],
$$
\bigcap_{\phi(X)} \bigl(Y \setminus E(X)\bigr) = \Class{x : \forall X\,\bigl(\phi(X) \implies x \in Y \setminus E(X)\bigr)}.
$$
The quantified formula holds for every class $x$, and the class-builder retains the sets. By the definition of the [[universal-class|universal class]] and the [[axiom-of-extensionality|axiom of extensionality]], the intersection equals the universal class. Hence, under this supposition,
$$
Y \setminus \bigcup_{\phi(X)} E(X) = \bigcap_{\phi(X)} \bigl(Y \setminus E(X)\bigr) \iff Y = \Universe.
$$
