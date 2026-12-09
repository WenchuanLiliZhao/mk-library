---
aliases:
  - Schröder–Bernstein Theorem
  - Schröder–Bernstein theorem
  - Schroeder–Bernstein Theorem
  - Schroeder–Bernstein theorem
  - Schroder-Bernstein Theorem
  - Schroder-Bernstein theorem
  - Cantor–Bernstein–Schröder Theorem
  - Cantor–Bernstein–Schröder theorem
  - Cantor–Bernstein–Schroeder Theorem
  - Cantor–Bernstein–Schroeder theorem
type: theorem
lean:
  - lean/MkLib/SetTheory/Theorems/SchroederBernstein.lean
drafted: true
ready: true
reviewed: false
published: false
update: 2026-12-09
---

## _Statement_

If $X$ [[embedding|embeds into]] $Y$ and $Y$ embeds into $X$, then there is a [[bijective|bijection from]] $X$ to $Y$.

## _Proof_

Since $X$ [[embedding|embeds into]] $Y$ and $Y$ embeds into $X$, there is an [[injective|injective]] [[function|function from]] $X$ to $Y$ and an injective function from $Y$ to $X$. Denote them by $f$ and $g$. The bijection sends along $f$ each member of the least class $C$ such that $X \setminus \Ran(g) \subseteq C$ and the [[relation|image]] $g[f[C]]$ is a subclass of $C$, and it pairs each remaining member of $X$ with the member of $Y$ that $g$ sends to that member.

Define $D$ by
$$
D := X \setminus \Ran(g).
$$
By the definition of the [[complement|complement]], for every class $x$,
$$
x \in D \iff (x \in X \land x \notin \Ran(g)).
$$

A class $C$ is closed if and only if $D \subseteq C$ and $g[f[C]] \subseteq C$. We [[axiom-schema-of-class-comprehension|define]] $A$ as the [[intersection|intersection]] of all closed classes, by
$$
A := \Class{x : \forall C\,\bigl((D \subseteq C \land g[f[C]] \subseteq C) \implies x \in C\bigr)},
$$
where $C$ is a class. For every class $x$, $x \in A$ if and only if $x$ is a set and $x$ lies in every closed class; i.e.,
$$
x \in A \iff \bigl(\IsElement(x) \land \forall C\,\bigl((D \subseteq C \land g[f[C]] \subseteq C) \implies x \in C\bigr)\bigr),
$$
where $C$ is a class.

The description of $A$ gives that $A$ is a subclass of every closed class. If $x \in D$, then the description of $D$ gives $x \in X$, so $x$ is a set. Since $D$ is a subclass of every closed class, $x$ belongs to every closed class, and the description of $A$ gives $x \in A$. Thus $D \subseteq A$.

If $S \subseteq T$, then $R[S] \subseteq R[T]$ for a relation $R$, since, by the definition of the [[relation|image]], for any $y \in R[S]$ there is an $x \in S$ with $xRy$, and $S \subseteq T$ gives $x \in T$, so $y \in R[T]$. For every closed class $C$, $A \subseteq C$, and therefore $f[A] \subseteq f[C]$ and $g[f[A]] \subseteq g[f[C]]$; since $C$ is closed, $g[f[C]] \subseteq C$, so $g[f[A]] \subseteq C$. An element of $g[f[A]]$ is a set and belongs to every closed class, and the description of $A$ gives $g[f[A]] \subseteq A$. Thus $A$ is closed.

Let $B$ be the [[union|union]] of $D$ and $g[f[A]]$; i.e.,
$$
B := D \cup g[f[A]].
$$
By that definition, a class is an element of $B$ if and only if it is an element of $D$ or an element of $g[f[A]]$. Since $D \subseteq A$ and $g[f[A]] \subseteq A$, every element of $B$ belongs to $A$, so $B \subseteq A$. Since $B \subseteq A$, $f[B] \subseteq f[A]$ and $g[f[B]] \subseteq g[f[A]]$. The definition of $B$ gives $D \subseteq B$ and $g[f[A]] \subseteq B$, so $g[f[B]] \subseteq B$. Thus $B$ is closed. Since $B$ is closed, $A \subseteq B$. If $x \in A$ and $x \notin D$, then $x \in B$, and therefore $x \in g[f[A]]$.

If $x \in X$ and $x \notin A$, then $x$ lies in the range of $g$. If $x \notin \Ran(g)$, the description of $D$ gives $x \in D$, and $D \subseteq A$ then gives $x \in A$, which contradicts $x \notin A$. Thus $x \in \Ran(g)$.

If $y \in Y$ and $y \notin f[A]$, then the [[function|value]] $g(y)$ does not lie in $A$. Since $g$ is a [[function|function from]] $Y$ to $X$ and $y \in Y$, $y$ is a set and $g(y)$ is defined. Let $x = g(y)$. By the definition of the [[function|value]] and of the [[relation|range]], $x \in \Ran(g)$. Suppose $x \in A$. Since $x \in \Ran(g)$, the description of $D$ gives $x \notin D$. Since $x \in A$ and $x \notin D$, the claim already established for an element of $A$ outside $D$ gives $x \in g[f[A]]$. By the definition of the [[relation|image]], there is some $z \in f[A]$ with $g(z) = x$. Since $g(z) = g(y)$ and $g$ is [[injective|injective]], $z = y$, and therefore $y \in f[A]$, which contradicts $y \notin f[A]$. Thus $x \notin A$.

We [[axiom-schema-of-class-comprehension|define]] $h$ by
$$
h := \Class{\Tuple{x, y} : (x \in A \land \Tuple{x, y} \in f) \lor (x \notin A \land \Tuple{y, x} \in g)}.
$$

For all sets $x$ and $y$, the description of $h$ is
$$
\Tuple{x, y} \in h \iff \bigl( (x \in A \land \Tuple{x, y} \in f) \lor (x \notin A \land \Tuple{y, x} \in g) \bigr).
$$

The class $h$ is a [[relation|relation]] from $X$ to $Y$. Let $\Tuple{x, y} \in h$. By the description of $h$, either $\Tuple{x, y} \in f$, and then $\Tuple{x, y}$ lies in the [[cartesian-product|Cartesian product]] $X \times Y$ because $f$ is a [[relation|relation]] from $X$ to $Y$, or else $\Tuple{y, x} \in g$. In the second case $g$ is a [[relation|relation]] from $Y$ to $X$, so $x \in X$ and $y \in Y$, and therefore $\Tuple{x, y}$ lies in the [[cartesian-product|Cartesian product]] $X \times Y$.

The class $h$ is a function. Suppose $\Tuple{x, y} \in h$ and $\Tuple{x, y'} \in h$. By the description of $h$, the two pairs fall under the same alternative, since one alternative requires $x \in A$ and the other requires $x \notin A$. If $x \in A$, then $f(x) = y$ and $f(x) = y'$. Since $f$ is a [[function|function]], $y = y'$. If $x \notin A$, then $g(y) = x$ and $g(y') = x$. Since $g$ is [[injective|injective]], $y = y'$.

The domain of $h$ is $X$. If $x \in \Dom(h)$, then $\Tuple{x, y} \in h$ for some $y$. By the description of $h$, either $\Tuple{x, y} \in f$, and then $x \in X$ because $f$ is a [[relation|relation]] from $X$ to $Y$, or else $\Tuple{y, x} \in g$, and then $x \in X$ because $g$ is a [[relation|relation]] from $Y$ to $X$. Conversely, let $x \in X$. Then $x$ is a set. If $x \in A$, then $x \in \Dom(f)$, because $f$ is a [[function|function from]] $X$ to $Y$, so the [[function|value]] $f(x)$ is defined. The description of $h$ gives that the pair of $x$ with $f(x)$ lies in $h$. If $x \notin A$, the claim already established for a member of $X$ outside $A$ gives $x \in \Ran(g)$, so $x = g(y)$ for some $y$, and the description of $h$ gives that the pair of $x$ with $y$ lies in $h$. The classes $\Dom(h)$ and $X$ have the same members, and by the [[axiom-of-extensionality|axiom of extensionality]] they are equal.

The class $h$ is injective. Let $x$ and $x'$ lie in the domain of $h$, and suppose that the [[function|value]] of $h$ at $x$ equals its value at $x'$. Write $y$ for this common value. By the description of $h$, either $x \in A$ and $f(x) = y$, or $x \notin A$ and $g(y) = x$, and likewise for $x'$. If $x \in A$ and $x' \in A$, then $f(x) = f(x')$. Since $f$ is [[injective|injective]], $x = x'$. If $x \in A$ and $x' \notin A$, then $f(x) = y$ and $g(y) = x'$. By the definition of the [[relation|image]], $y \in f[A]$ and $x' \in g[f[A]]$. Since $A$ is closed, $g[f[A]] \subseteq A$, and therefore $x' \in A$, which contradicts $x' \notin A$. The case in which $x \notin A$ and $x' \in A$ is the same argument with $x$ and $x'$ exchanged. If $x \notin A$ and $x' \notin A$, then $g(y) = x$ and $g(y) = x'$. Since $g$ is a [[function|function]], $x = x'$.

The range of $h$ is $Y$. If $y \in \Ran(h)$, then $\Tuple{x, y} \in h$ for some $x$. By the description of $h$, either $\Tuple{x, y} \in f$, and then $y \in Y$ because $f$ is a [[relation|relation]] from $X$ to $Y$, or else $\Tuple{y, x} \in g$, and then $y \in Y$ because $g$ is a [[relation|relation]] from $Y$ to $X$. Conversely, let $y \in Y$. If $y$ lies in the image $f[A]$, then $f(x) = y$ for some $x \in A$, so the description of $h$ gives that the pair of $x$ with $y$ lies in $h$. If $y \notin f[A]$, the claim already established for a member of $Y$ outside that image gives $g(y) \notin A$. Set $x = g(y)$. Then $x \notin A$, so the description of $h$ gives that the pair of $x$ with $y$ lies in $h$. The classes $\Ran(h)$ and $Y$ have the same members, and by the [[axiom-of-extensionality|axiom of extensionality]] they are equal.

Thus $h$ is a [[function|function from]] $X$ to $Y$, $h$ is [[injective|injective]], and $h$ is [[surjective|surjective]] [[surjective|onto]] $Y$. Therefore $h$ is a [[bijective|bijection from]] $X$ to $Y$.
