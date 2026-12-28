---
aliases:
  - Cantor’s Theorem
  - Cantor’s theorem
type: theorem
lean:
  - lean/MkLib/SetTheory/Theorems/CantorTheorem.lean
status: ready
category: Set Theory
sub-category: Limitation of size
update: 2026-12-22
---

## _Statement_

If $X$ is a set, then the [[power-class|power class]] of $X$ does not [[injective|embed into]] $X$; i.e.,
$$
\forall X\, \bigl( \IsElement(X) \implies \lnot (\Power{X} \Embedto X) \bigr).
$$

## _Proof_

We [[axiom-schema-of-class-comprehension|define]] $e$ by
$$
e := \Class{\Tuple{x, \Class{x}} : x \in X}.
$$
For any sets $x$ and $y$,
$$
\Tuple{x, y} \in e \iff (x \in X \land y = \Class{x}).
$$

Let $x \in X$. A set belongs to $\Class{x}$ if and only if it equals $x$, so $\Class{x} \subseteq X$. Since $x$ is a set, the [[axiom-of-pairing|axiom of pairing]] gives that $\Class{x, x}$ is a set. By the [[axiom-of-extensionality|axiom of extensionality]], $\Class{x} = \Class{x, x}$, so $\Class{x}$ is a set. By the definition of the [[power-class|power class]], $\Class{x} \in \Power{X}$. By the definition of the [[cartesian-product|Cartesian product]], every member of $e$ lies in $X \times \Power{X}$, so $e$ is a [[relation|relation]] $\subseteq X \times \Power{X}$.

The class $e$ is a [[function|function]]. For any sets $x$, $y$, and $y'$, if $\Tuple{x, y} \in e$ and $\Tuple{x, y'} \in e$, then $y = \Class{x} = y'$.

The [[relation|domain]] of $e$ is $X$. By the definition of the [[relation|domain]], if $x \in \Dom(e)$, then $\Tuple{x, y} \in e$ for some set $y$, and the membership law of $e$ gives $x \in X$. If $x \in X$, then $x$ is a set and $\Tuple{x, \Class{x}} \in e$, so $x \in \Dom(e)$. By the [[axiom-of-extensionality|axiom of extensionality]], $\Dom(e) = X$.

The class $e$ is [[injective|injective]]. If $x$ and $x'$ lie in the domain of $e$ and the [[function|value]] of $e$ at $x$ equals its value at $x'$, then $\Class{x} = \Class{x'}$. Since $x \in X$, the set $x$ equals itself, and a set belongs to $\Class{x}$ if and only if it equals $x$, so $x \in \Class{x}$, hence $x \in \Class{x'}$, and therefore $x = x'$. Thus $e$ is an injective [[function|function]] $\subseteq X \times \Power{X}$ whose domain is $X$, and $X$ [[injective|embeds into]] $\Power{X}$.

Suppose that $\Power{X}$ embeds into $X$. By the [[schröder–bernstein-theorem|Schröder–Bernstein theorem]], there is a [[bijective|bijection]] between $X$ and $\Power{X}$. Let $f$ be such a bijection. Then $f$ is a [[function|function]] $\subseteq X \times \Power{X}$ whose domain is $X$, and $f$ is [[surjective|surjective]] [[surjective|onto]] $\Power{X}$, so $\Ran(f) = \Power{X}$.

We [[axiom-schema-of-class-comprehension|define]] $D$ by
$$
D := \Class{z : z \in X \land z \notin f(z)}.
$$
For any class $z$,
$$
z \in D \iff \bigl( z \in X \land z \notin f(z) \bigr).
$$

In particular $D \subseteq X$. Since $X$ is a set, the [[subset-of-a-set|subset theorem]] gives that $D$ is a set. By the definition of the [[power-class|power class]], $D \in \Power{X}$. Since $\Ran(f) = \Power{X}$, the set $D$ lies in the range of $f$, so $f(a) = D$ for some $a \in X$.

Suppose that $a \in D$. The membership law of $D$ gives $a \notin f(a)$. Since $f(a) = D$, one has $a \notin D$.

Suppose that $a \notin D$. The set $a$ lies in $X$, and $f(a) = D$, so $a \notin f(a)$. The membership law of $D$ then gives $a \in D$.

Either supposition contradicts itself. Hence $\Power{X}$ does not embed into $X$.
