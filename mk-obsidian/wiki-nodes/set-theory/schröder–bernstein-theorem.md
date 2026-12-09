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

Since $X$ [[embedding|embeds into]] $Y$ and $Y$ embeds into $X$, there is an [[injective|injection]] $f: X \to Y$ and another injection $g: Y \to X$. The proof finds a subclass $A$ of $X$ such that the [[relation|image]] $f[A]$ and the preimage $g^{-1}[X \setminus A]$ have no common member and their [[union|union]] is $Y$. The bijection is then the union of the [[relation-restriction|restriction]] of $f$ to $A$, which carries $A$ onto $f[A]$, and the restriction of the inverse relation $g^{-1}$ to $X \setminus A$, which carries $X \setminus A$ onto $g^{-1}[X \setminus A]$.

#### The least closed class

Define $D$ by
$$
D := X \setminus \Ran(g).
$$
By the definition of the [[complement|complement]], for every class $x$,
$$
x \in D \iff (x \in X \land x \notin \Ran(g)).
$$

A class $C$ is closed if and only if $D \subseteq C$ and $g[f[C]] \subseteq C$. The least such class $A$ is the [[intersection|intersection]] of all closed classes; i.e.,
$$
A := \bigcap_{D \subseteq C \land g[f[C]] \subseteq C} C,
$$
where $C$ is a class. By the definition of the [[intersection|intersection]], for every class $x$, $x \in A$ if and only if $x$ is a set and $x$ lies in every closed class.

The description of $A$ gives that $A$ is a subclass of every closed class. If $x \in D$, then the description of $D$ gives $x \in X$, so $x$ is a set. Since $D$ is a subclass of every closed class, $x$ belongs to every closed class, and the description of $A$ gives $x \in A$. Thus $D \subseteq A$.

If $S \subseteq T$, then $R[S] \subseteq R[T]$ for a relation $R$, since, by the definition of the [[relation|image]], for any $y \in R[S]$ there is an $x \in S$ with $xRy$, and $S \subseteq T$ gives $x \in T$, so $y \in R[T]$. For every closed class $C$, $A \subseteq C$, and therefore $f[A] \subseteq f[C]$ and $g[f[A]] \subseteq g[f[C]]$; since $C$ is closed, $g[f[C]] \subseteq C$, so $g[f[A]] \subseteq C$. An element of $g[f[A]]$ is a set and belongs to every closed class, and the description of $A$ gives $g[f[A]] \subseteq A$. Thus $A$ is closed.

The class $X$ is closed. The description of $D$ gives $D \subseteq X$, and $g[f[X]] \subseteq X$ because $g$ is a [[relation|relation]] from $Y$ to $X$, so that every element of an image under $g$ lies in $X$. Since $A$ is a subclass of every closed class, $A \subseteq X$.

#### Every member of $A$ outside $D$ lies in $g[f[A]]$

Let $B$ be the union of $D$ and $g[f[A]]$; i.e.,
$$
B := D \cup g[f[A]].
$$
By the definition of the [[union|union]], a class is an element of $B$ if and only if it is an element of $D$ or an element of $g[f[A]]$. Since $D \subseteq A$ and $g[f[A]] \subseteq A$, every element of $B$ belongs to $A$, so $B \subseteq A$. Since $B \subseteq A$, $f[B] \subseteq f[A]$ and $g[f[B]] \subseteq g[f[A]]$. The definition of $B$ gives $D \subseteq B$ and $g[f[A]] \subseteq B$, so $g[f[B]] \subseteq B$. Thus $B$ is closed, and therefore $A \subseteq B$. If $x \in A$ and $x \notin D$, then $x \in B$, and therefore $x \in g[f[A]]$.

#### The restriction of $f$ to $A$

The restriction $f \restriction_A$ is a [[bijective|bijection from]] $A$ to $f[A]$. By the definition of the [[relation-restriction|restriction]], for all sets $x$ and $y$,
$$
\Tuple{x, y} \in f \restriction_A \iff (\Tuple{x, y} \in f \land x \in A).
$$

Every element of $f \restriction_A$ is an element of $f$, and $f$ is a [[function|function]]; hence $f \restriction_A$ is a function. If $\Tuple{x, y} \in f \restriction_A$, then $x \in A$, and $y \in f[A]$ by the definition of the [[relation|image]]; thus $f \restriction_A$ is a relation from $A$ to $f[A]$. If $x \in A$, then $x \in X$ because $A \subseteq X$, so the [[function|value]] $f(x)$ is defined, and the pair of $x$ with $f(x)$ lies in $f \restriction_A$. Hence the domain of $f \restriction_A$ is $A$, and $f \restriction_A$ takes the value $f(x)$ at each $x \in A$.

If $x$ and $x'$ lie in $A$ and $f \restriction_A$ takes the same value at both, then $f(x) = f(x')$, and since $f$ is [[injective|injective]], $x = x'$. A set $y$ lies in $f[A]$ if and only if $\Tuple{x, y} \in f$ for some $x \in A$, that is, if and only if $\Tuple{x, y} \in f \restriction_A$ for some $x$. The range of $f \restriction_A$ and $f[A]$ therefore have the same members, and by the [[axiom-of-extensionality|axiom of extensionality]] they are equal.

#### The restriction of $g^{-1}$ to $X \setminus A$

Every member of $X$ outside $A$ lies in the range of $g$. If $x \in X$ and $x \notin A$, and if $x \notin \Ran(g)$, the description of $D$ gives $x \in D$, and $D \subseteq A$ then gives $x \in A$, which contradicts $x \notin A$.

Since $g$ is an injection from $Y$ to $X$, the theorem on the [[inverse-of-an-injective-function|inverse of an injective function]] gives that $g^{-1}$ is a function from $\Ran(g)$ to $Y$. The restriction $g^{-1} \restriction_{X \setminus A}$ is a bijection from $X \setminus A$ to $g^{-1}[X \setminus A]$. By the definitions of the restriction and of the [[relation|inverse relation]], for all sets $x$ and $y$,
$$
\Tuple{x, y} \in g^{-1} \restriction_{X \setminus A} \iff (\Tuple{y, x} \in g \land x \in X \setminus A).
$$

Every element of $g^{-1} \restriction_{X \setminus A}$ is an element of the function $g^{-1}$; hence $g^{-1} \restriction_{X \setminus A}$ is a function. If $\Tuple{x, y} \in g^{-1} \restriction_{X \setminus A}$, then $x \in X \setminus A$, and $y \in g^{-1}[X \setminus A]$ by the definition of the image; thus $g^{-1} \restriction_{X \setminus A}$ is a relation from $X \setminus A$ to $g^{-1}[X \setminus A]$. If $x \in X \setminus A$, then $x \in \Ran(g)$, so $g(y) = x$ for some $y \in Y$, and the pair of $x$ with $y$ lies in $g^{-1} \restriction_{X \setminus A}$. Hence the domain of $g^{-1} \restriction_{X \setminus A}$ is $X \setminus A$, and $g^{-1} \restriction_{X \setminus A}$ takes at each $x \in X \setminus A$ the unique value $y \in Y$ with $g(y) = x$.

If $x$ and $x'$ lie in $X \setminus A$ and $g^{-1} \restriction_{X \setminus A}$ takes the same value $y$ at both, then $g(y) = x$ and $g(y) = x'$, and since $g$ is a function, $x = x'$. A set $y$ lies in $g^{-1}[X \setminus A]$ if and only if $\Tuple{x, y} \in g^{-1}$ for some $x \in X \setminus A$, that is, if and only if $\Tuple{x, y} \in g^{-1} \restriction_{X \setminus A}$ for some $x$. The range of $g^{-1} \restriction_{X \setminus A}$ and $g^{-1}[X \setminus A]$ therefore have the same members, and by the [[axiom-of-extensionality|axiom of extensionality]] they are equal.

#### $f[A]$ and $g^{-1}[X \setminus A]$ divide $Y$

The classes $f[A]$ and $g^{-1}[X \setminus A]$ have no common member. Suppose that $y \in f[A]$ and $y \in g^{-1}[X \setminus A]$. Then $f(x) = y$ for some $x \in A$, and $g(y) = x'$ for some $x' \in X \setminus A$. Since $g(y) = g(f(x))$, $x'$ lies in $g[f[A]]$, and $g[f[A]] \subseteq A$ because $A$ is closed. Thus $x' \in A$, which contradicts $x' \in X \setminus A$.

The union of $f[A]$ and $g^{-1}[X \setminus A]$ is $Y$. Since $f$ is a relation from $X$ to $Y$, $f[A] \subseteq Y$. If $y \in g^{-1}[X \setminus A]$, then $\Tuple{y, x} \in g$ for some $x$, and $y \in Y$ because $g$ is a relation from $Y$ to $X$. Conversely, let $y \in Y$ with $y \notin f[A]$. Since $g$ is a [[function|function from]] $Y$ to $X$, $y$ is a set, the value $g(y)$ is defined, and $g(y) \in X$. Let $x = g(y)$, and suppose that $x \in A$. By the definition of the [[relation|range]], $x \in \Ran(g)$, so the description of $D$ gives $x \notin D$, and the step on the members of $A$ outside $D$ gives $x \in g[f[A]]$. By the definition of the image, there is some $z \in f[A]$ with $g(z) = x$. Since $g(z) = g(y)$ and $g$ is [[injective|injective]], $z = y$, and therefore $y \in f[A]$, which contradicts $y \notin f[A]$. Thus $x \in X \setminus A$, and since $g(y) = x$, $y \in g^{-1}[X \setminus A]$. The two classes have the same members, and by the [[axiom-of-extensionality|axiom of extensionality]] they are equal.

#### The union of the two restrictions

Let $F$ be a bijection from a class $S$ to a class $T$, and let $G$ be a bijection from a class $S'$ to a class $T'$, where $S$ and $S'$ have no common member and $T$ and $T'$ have no common member. Then $F \cup G$ is a bijection from $S \cup S'$ to $T \cup T'$.

> [!todo]
> 
> 将这个部分单独拆成3个 theorems:
> 
> 1. $F \cup G$ is an injection (Let $F$ and $G$ be injections);
> 2. $F \cup G$ is an surjection (Let $F$ and $G$ be surjections);
> 3. $F \cup G$ is an bijection (Let $F$ and $G$ be bijections);
>
> 3 可通过 1 和 2 直接给出。但是，定理的叙述上不要用 $F,S,T$ 等字母，独立定理完全可以用更合适的符号，既然不会与当前文档冲突。
> 
> 证明后，我们就可以大大简化当前这一段证明。

Every element of $F \cup G$ lies in $F$ or in $G$, so it lies in $S \times T$ or in $S' \times T'$, and in either case in the [[cartesian-product|Cartesian product]] $(S \cup S') \times (T \cup T')$. Suppose that $\Tuple{x, y}$ and $\Tuple{x, y'}$ lie in $F \cup G$. If one of them lies in $F$ and the other in $G$, then $x \in S$ and $x \in S'$, which is impossible; so both lie in $F$ or both lie in $G$, and since $F$ and $G$ are functions, $y = y'$. Thus $F \cup G$ is a function. A set lies in the domain of $F \cup G$ if and only if it lies in the domain of $F$ or in that of $G$, so the domain of $F \cup G$ is $S \cup S'$, and in the same way its range is $T \cup T'$. Suppose that $F \cup G$ takes the same value $y$ at $x$ and at $x'$. If the pairs of $x$ and of $x'$ with $y$ both lie in $F$, or both in $G$, then $x = x'$ because $F$ and $G$ are injective. Otherwise $y \in T$ and $y \in T'$, which is impossible. Thus $F \cup G$ is injective, and it is a bijection from $S \cup S'$ to $T \cup T'$.

Let
$$
h := f \restriction_A \cup g^{-1} \restriction_{X \setminus A}.
$$
Take $F = f \restriction_A$, $S = A$, $T = f[A]$, $G = g^{-1} \restriction_{X \setminus A}$, $S' = X \setminus A$, and $T' = g^{-1}[X \setminus A]$. By the definition of the complement, $A$ and $X \setminus A$ have no common member, and the preceding step shows that $f[A]$ and $g^{-1}[X \setminus A]$ have none. Since $A \subseteq X$, $A \cup (X \setminus A) = X$, and the preceding step gives $f[A] \cup g^{-1}[X \setminus A] = Y$. Therefore $h$ is a bijection from $X$ to $Y$.
