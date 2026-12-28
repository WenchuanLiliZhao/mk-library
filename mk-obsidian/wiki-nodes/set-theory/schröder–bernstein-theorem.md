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
status: reviewed
category: Set Theory
sub-category: Functions
update: 2026-12-22
---

## _Statement_

For any classes $X$ and $Y$, if $X$ [[injective|embeds into]] $Y$ and $Y$ embeds into $X$, then $X$ is [[bijective|equipotent]] to $Y$; i.e.,
$$
(X \Embedto Y \land Y \Embedto X) \implies X \Equipotent Y
$$

## _Proof_

Since $X$ [[injective|embeds into]] $Y$ and $Y$ embeds into $X$, there is an [[injective|injection]] between $X$ and $Y$ whose domain is $X$ and an injection between $Y$ and $X$ whose domain is $Y$. Denote them by $f$ and $g$. The proof finds a subclass $A$ of $X$ such that the [[relation|image]] $f[A]$ and the preimage $g^{-1}[X \setminus A]$ are [[intersection|disjoint]] and their [[union|union]] is $Y$. The bijection is then the union of the [[relation|restriction]] of $f$ to $A$, which is a [[bijective|bijection]] between $A$ and $f[A]$, and the restriction of the inverse relation $g^{-1}$ to $X \setminus A$, which is a bijection between $X \setminus A$ and $g^{-1}[X \setminus A]$.

#### The intersection

Define $D$ by
$$
D := X \setminus \Ran(g).
$$
By the definition of the [[complement|complement]], for any class $x$,
$$
x \in D \iff (x \in X \land x \notin \Ran(g)).
$$

Let $\phi(C)$ be the formula $D \subseteq C \land g[f[C]] \subseteq C$, where $C$ is a class. Let $A$ be the [[intersection|intersection]] of the classes $C$ for which $\phi(C)$ holds; i.e.,
$$
A := \bigcap_{\phi(C)} C.
$$
By the definition of the [[intersection|intersection]], for any class $x$, $x \in A$ if and only if $x$ is a set and $x \in C$ for every class $C$ such that $\phi(C)$.

The description of $A$ gives that $A$ is a subclass of every class $C$ such that $\phi(C)$. If $x \in D$, then the description of $D$ gives $x \in X$, so $x$ is a set. Whenever $\phi(C)$, $D \subseteq C$, so $x$ belongs to every such class, and the description of $A$ gives $x \in A$. Thus $D \subseteq A$.

Let $R$ be a relation. For any classes $S$ and $T$, if $S \subseteq T$, then $R[S] \subseteq R[T]$, since, by the definition of the [[relation|image]], for any $y \in R[S]$ there is an $x \in S$ with $xRy$, and $S \subseteq T$ gives $x \in T$, so $y \in R[T]$. For every class $C$ such that $\phi(C)$, $A \subseteq C$, and therefore $f[A] \subseteq f[C]$ and $g[f[A]] \subseteq g[f[C]]$; since $\phi(C)$, $g[f[C]] \subseteq C$, so $g[f[A]] \subseteq C$. An element of $g[f[A]]$ is a set and belongs to every class $C$ such that $\phi(C)$, and the description of $A$ gives $g[f[A]] \subseteq A$. Thus $\phi(A)$.

The formula $\phi(X)$ holds. The description of $D$ gives $D \subseteq X$, and $g[f[X]] \subseteq X$ because $g$ is a [[relation|relation]] $\subseteq Y \times X$, so that every element of an image under $g$ lies in $X$. Since $A$ is a subclass of every class $C$ such that $\phi(C)$, $A \subseteq X$.

#### Every member of $A$ outside $D$ lies in $g[f[A]]$

Let $B$ be the union of $D$ and $g[f[A]]$; i.e.,
$$
B := D \cup g[f[A]].
$$
By the definition of the [[union|union]], a class is an element of $B$ if and only if it is an element of $D$ or an element of $g[f[A]]$. Since $D \subseteq A$ and $g[f[A]] \subseteq A$, every element of $B$ belongs to $A$, so $B \subseteq A$. Since $B \subseteq A$, $f[B] \subseteq f[A]$ and $g[f[B]] \subseteq g[f[A]]$. The definition of $B$ gives $D \subseteq B$ and $g[f[A]] \subseteq B$, so $g[f[B]] \subseteq B$. Thus $\phi(B)$, and therefore $A \subseteq B$. If $x \in A$ and $x \notin D$, then $x \in B$, and therefore $x \in g[f[A]]$.

#### The restriction of $f$ to $A$

The restriction $f \restriction_A$ is a [[bijective|bijection]] between $A$ and $f[A]$. By the definition of the [[relation|restriction]], for any sets $x$ and $y$,
$$
\Tuple{x, y} \in f \restriction_A \iff (\Tuple{x, y} \in f \land x \in A).
$$

Every element of $f \restriction_A$ is an element of $f$, and $f$ is a [[function|function]]; hence $f \restriction_A$ is a function. For any sets $x$ and $y$, if $\Tuple{x, y} \in f \restriction_A$, then $x \in A$, and $y \in f[A]$ by the definition of the [[relation|image]]; thus $f \restriction_A$ is a relation $\subseteq A \times f[A]$. If $x \in A$, then $x \in X$ because $A \subseteq X$, so the [[function|value]] $f(x)$ is defined, and the pair of $x$ with $f(x)$ lies in $f \restriction_A$. By the definition of the [[relation|domain]], $x$ lies in the domain of $f \restriction_A$. If $x$ lies in that domain, the membership law of the restriction gives $x \in A$. The domain and $A$ have the same members, and by the [[axiom-of-extensionality|axiom of extensionality]] they are equal. Thus $f \restriction_A$ takes the value $f(x)$ at each $x \in A$.

If $x$ and $x'$ lie in $A$ and $f \restriction_A$ takes the same value at both, then $f(x) = f(x')$, and since $f$ is [[injective|injective]], $x = x'$. For each set $y$, $y$ lies in $f[A]$ if and only if $\Tuple{x, y} \in f$ for some $x \in A$, that is, if and only if $\Tuple{x, y} \in f \restriction_A$ for some set $x$. The range of $f \restriction_A$ and $f[A]$ therefore have the same members, and by the [[axiom-of-extensionality|axiom of extensionality]] they are equal.

#### The restriction of $g^{-1}$ to $X \setminus A$

Every member of $X$ outside $A$ lies in the range of $g$. If $x \in X$ and $x \notin A$, and if $x \notin \Ran(g)$, the description of $D$ gives $x \in D$, and $D \subseteq A$ then gives $x \in A$, which contradicts $x \notin A$.

Since $g$ is an injection between $Y$ and $X$ whose domain is $Y$, the theorem on the [[inverse-of-an-injective-function|inverse of an injective function]] gives that $g^{-1}$ is a function $\subseteq \Ran(g) \times Y$ whose domain is $\Ran(g)$. The restriction $g^{-1} \restriction_{X \setminus A}$ is a bijection between $X \setminus A$ and $g^{-1}[X \setminus A]$. By the definition of the [[relation|restriction]] and by the [[inverse-relation-characterization|inverse relation characterization]], for any sets $x$ and $y$,
$$
\Tuple{x, y} \in g^{-1} \restriction_{X \setminus A} \iff (\Tuple{y, x} \in g \land x \in X \setminus A).
$$

Every element of $g^{-1} \restriction_{X \setminus A}$ is an element of the function $g^{-1}$; hence $g^{-1} \restriction_{X \setminus A}$ is a function. For any sets $x$ and $y$, if $\Tuple{x, y} \in g^{-1} \restriction_{X \setminus A}$, then $x \in X \setminus A$, and $y \in g^{-1}[X \setminus A]$ by the definition of the image; thus $g^{-1} \restriction_{X \setminus A}$ is a relation $\subseteq (X \setminus A) \times g^{-1}[X \setminus A]$. If $x \in X \setminus A$, then $x \in \Ran(g)$, so $g(y) = x$ for some $y \in Y$, and the pair of $x$ with $y$ lies in $g^{-1} \restriction_{X \setminus A}$. By the definition of the [[relation|domain]], $x$ lies in the domain of $g^{-1} \restriction_{X \setminus A}$. If $x$ lies in that domain, the membership law of the restriction gives $x \in X \setminus A$. The domain and $X \setminus A$ have the same members, and by the [[axiom-of-extensionality|axiom of extensionality]] they are equal. Thus $g^{-1} \restriction_{X \setminus A}$ takes at each $x \in X \setminus A$ the unique value $y \in Y$ with $g(y) = x$.

If $x$ and $x'$ lie in $X \setminus A$ and $g^{-1} \restriction_{X \setminus A}$ takes the same value $y$ at both, then $g(y) = x$ and $g(y) = x'$, and since $g$ is a function, $x = x'$. For each set $y$, $y$ lies in $g^{-1}[X \setminus A]$ if and only if $\Tuple{x, y} \in g^{-1}$ for some $x \in X \setminus A$, that is, if and only if $\Tuple{x, y} \in g^{-1} \restriction_{X \setminus A}$ for some set $x$. The range of $g^{-1} \restriction_{X \setminus A}$ and $g^{-1}[X \setminus A]$ therefore have the same members, and by the [[axiom-of-extensionality|axiom of extensionality]] they are equal.

#### $f[A]$ and $g^{-1}[X \setminus A]$ divide $Y$

The classes $f[A]$ and $g^{-1}[X \setminus A]$ are disjoint. Suppose that $y \in f[A]$ and $y \in g^{-1}[X \setminus A]$. Then $f(x) = y$ for some $x \in A$, and $g(y) = x'$ for some $x' \in X \setminus A$. Since $g(y) = g(f(x))$, $x'$ lies in $g[f[A]]$, and $g[f[A]] \subseteq A$ because $\phi(A)$. Thus $x' \in A$, which contradicts $x' \in X \setminus A$.

The union of $f[A]$ and $g^{-1}[X \setminus A]$ is $Y$. Since $f$ is a relation $\subseteq X \times Y$, $f[A] \subseteq Y$. If $y \in g^{-1}[X \setminus A]$, then $\Tuple{y, x} \in g$ for some set $x$, and $y \in Y$ because $g$ is a relation $\subseteq Y \times X$. Conversely, let $y \in Y$ with $y \notin f[A]$. Since $g$ is a [[function|function]] $\subseteq Y \times X$ whose domain is $Y$, $y$ is a set, the value $g(y)$ is defined, and $g(y) \in X$. Let $x = g(y)$, and suppose that $x \in A$. By the definition of the [[relation|range]], $x \in \Ran(g)$, so the description of $D$ gives $x \notin D$, and the step on the members of $A$ outside $D$ gives $x \in g[f[A]]$. By the definition of the image, there is some $z \in f[A]$ with $g(z) = x$. Since $g(z) = g(y)$ and $g$ is [[injective|injective]], $z = y$, and therefore $y \in f[A]$, which contradicts $y \notin f[A]$. Thus $x \in X \setminus A$, and since $g(y) = x$, $y \in g^{-1}[X \setminus A]$. The two classes have the same members, and by the [[axiom-of-extensionality|axiom of extensionality]] they are equal.

#### The union of the two restrictions

Let
$$
h := f \restriction_A \cup g^{-1} \restriction_{X \setminus A}.
$$
By the definition of the [[complement|complement]], $A$ and $X \setminus A$ are disjoint, and the preceding step shows that $f[A]$ and $g^{-1}[X \setminus A]$ are disjoint. Since $A \subseteq X$, $A \cup (X \setminus A) = X$, and the preceding step gives $f[A] \cup g^{-1}[X \setminus A] = Y$. By the [[union-of-bijections-is-bijective|union of bijections is bijective]], $h$ is a bijection between $X$ and $Y$, so $X$ is [[bijective|equipotent]] to $Y$.


## _Remark_

### The idea of the proof

The proof turns on a bijection $h$ between $X$ and $Y$, built from the injections $f$ and $g$. If $f$ is already a bijection between $X$ and $Y$, then $f$ meets the claim; if $g$ is already a bijection between $Y$ and $X$, then $g^{-1}$ meets the claim. What follows is the case in which neither $f$ nor $g$ is a bijection.

For a picture, take $X$ and $Y$ to be the closed intervals $[0, a]$ and $[0, b]$ for positive real numbers $a$ and $b$, and take $f$ and $g$ to be divisions by integers $m, n \geq 1$; i.e.,
$$
f(x) := x/m \quad \text{and} \quad g(y) := y/n,
$$
where $a/m < b$ and $b/n < a$. The first inequality makes $f$ a function $\subseteq X \times Y$ whose domain is $X$ and whose range misses $b$, and the second does the same for $g$, so that neither is a bijection.

The figure draws the case $a = b$ and $m = n = 2$. It marks $0$ and $a$ on $X$, and $0$ and $b$ on $Y$, and it sets the images $f(a)$ and $g(b)$ a little apart. In this picture $D$ is the part of $X$ from $g(b)$ to $a$, with the endpoint $g(b)$ omitted; $f[X]$ is the part of $Y$ from $0$ to $f(a)$, and $g[Y]$ is the part of $X$ from $0$ to $g(b)$.

> [!figure] The intervals $X$ and $Y$, the injections $f$ and $g$, and the class $D$
> ![[../../figures/set-theory/schroeder-bernstein/schroeder-bernstein-segments.svg]]

Define $D_0 := D$, and $D_{i + 1} := g[f[D_i]]$ for each natural number $i$. The union of these classes is
$$
A := \bigcup_{i = 0}^{\infty} D_i.
$$

The class $A$ of the proof is this union, described without induction.

On this choice of $f$ and $g$, $A$ meets $X$ in a sequence of dashes, and each dash is one $D_i$. The image $f[A]$ meets $Y$ in a sequence of the same kind.

> [!figure] The dashes of $A$ on $X$, and of $f[A]$ on $Y$
> ![[../../figures/set-theory/schroeder-bernstein/schroeder-bernstein-iterates.svg]]

Let
$$
h := f \restriction_A \cup g^{-1} \restriction_{X \setminus A}.
$$

The restriction of $f$ to $A$ is a bijection between $A$ and $f[A]$, and the restriction of $g^{-1}$ to $X \setminus A$ is a bijection between $X \setminus A$ and $g^{-1}[X \setminus A]$. The classes $A$ and $X \setminus A$ are disjoint, and their union is $X$; the classes $f[A]$ and $g^{-1}[X \setminus A]$ are disjoint, and their union is $Y$. By the [[union-of-bijections-is-bijective|union of bijections is bijective]], $h$ is a bijection between $X$ and $Y$.
