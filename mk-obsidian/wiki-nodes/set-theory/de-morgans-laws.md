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
update: 2026-12-07
---

## _Statement_

Let $\phi(X)$ and $E(X)$ be as in the definition of [[indexed-union-and-intersection|indexed union and intersection]], and let $Y$ be a class.

(i) If some class satisfies $\phi$, then
$$
Y \setminus \bigcup_{\phi(X)} E(X) = \bigcap_{\phi(X)} \bigl(Y \setminus E(X)\bigr).
$$

(ii) Always,
$$
Y \setminus \bigcap_{\phi(X)} E(X) = \bigcup_{\phi(X)} \bigl(Y \setminus E(X)\bigr).
$$

## _Proof_

Consider first the [[complement|complement]] of the indexed union. Suppose that some class satisfies $\phi$. For every class $x$, membership in the indexed union is existence of a witness, so
$$
x \in Y \setminus \bigcup_{\phi(X)} E(X) \iff \bigl(x \in Y \land \forall X\,(\phi(X) \implies x \notin E(X))\bigr).
$$

A class belongs to the indexed intersection $\bigcap_{\phi(X)} (Y \setminus E(X))$ when the quantified formula holds and the class is a set. If $x \in Y$, then $x$ is a set. If also $x \notin E(X)$ whenever $\phi(X)$, then $x \in Y \setminus E(X)$ for every such $X$, and therefore $x$ belongs to that intersection. Conversely, if $x$ belongs to the intersection, then for every $X$ satisfying $\phi$ one has $x \in Y \setminus E(X)$. The hypothesis supplies one such $X$, and at that class $x \in Y$. The same quantified claim denies $x \in E(X)$ for every $X$ satisfying $\phi$, so $x$ does not belong to the indexed union. The two classes have the same members, and by the [[axiom-of-extensionality|axiom of extensionality]] they are equal.

Consider next the complement of the indexed intersection. No class satisfying $\phi$ is required. A class belongs to the indexed intersection when the quantified formula holds and the class is a set. Thus, for every class $x$,
$$
x \notin \bigcap_{\phi(X)} E(X) \iff \lnot\bigl((\forall X\,(\phi(X) \implies x \in E(X))) \land \IsElement(x)\bigr).
$$

If $x \in Y$ and $x$ does not belong to the intersection, the set-hood of $x$ is already given by $x \in Y$, so the quantified formula fails: some $X$ satisfies $\phi$ and $x \notin E(X)$. Then $x \in Y \setminus E(X)$, and $x$ belongs to the indexed union of those complements. Conversely, if $x$ belongs to that union, then some $X$ satisfies $\phi$ and $x \in Y \setminus E(X)$, so $x \in Y$ and $x \notin E(X)$. The quantified formula therefore fails, and $x$ does not belong to the intersection. The two classes have the same members, and by extensionality they are equal.
