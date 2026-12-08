---
aliases:
  - Schroder-Bernstein
  - Schröder–Bernstein
  - schröder–bernstein
  - Schroeder–Bernstein
  - schroeder–bernstein
  - Schroeder-Bernstein
  - schroeder-bernstein
type: theorem
lean:
  - lean/MkLib/SetTheory/Theorems/SchroederBernstein.lean
drafted: true
ready: true
reviewed: false
published: false
update: 2026-12-08
---

## _Statement_

If $X$ [[embedding|embeds into]] $Y$ and $Y$ embeds into $X$, then there is a [[bijective|bijection from]] $X$ to $Y$.

## _Proof_

Since $X$ [[embedding|embeds into]] $Y$ and $Y$ embeds into $X$, there is an [[injective|injective]] [[function|function from]] $X$ to $Y$ and an injective function from $Y$ to $X$. Denote them by $f$ and $g$. The bijection sends along $f$ each member of the class generated from $X \setminus \Ran(g)$ by iterating the operation that carries a class $S$ to the [[relation|image]] $g[f[S]]$, and it pairs each remaining member of $X$ with the member of $Y$ that $g$ sends to that member.

For each natural number $n$, define classes $A_n$ by
$$
\begin{aligned}
A_0 &:= X \setminus \Ran(g), \\
A_{n+1} &:= g[f[A_n]].
\end{aligned}
$$

We [[axiom-schema-of-class-comprehension|define]] $A$ by
$$
A := \Class{x : \exists n\, (x \in A_n)},
$$
where $n$ is a natural number. For every class $x$,
$$
x \in A \iff \exists n\, (x \in A_n),
$$
where $n$ is a natural number.

We [[axiom-schema-of-class-comprehension|define]] $h$ by
$$
h := \Class{\Tuple{x, y} : (x \in A \land \Tuple{x, y} \in f) \lor (x \notin A \land \Tuple{y, x} \in g)}.
$$

For all sets $x$ and $y$, the description of $h$ is
$$
\Tuple{x, y} \in h \iff \bigl( (x \in A \land \Tuple{x, y} \in f) \lor (x \notin A \land \Tuple{y, x} \in g) \bigr).
$$

If $x \in X$ and $x \notin A$, then $x$ lies in the range of $g$. The description of $A$ gives $x \notin A_0$. By the definition of the [[complement|complement]],
$$
x \in A_0 \iff (x \in X \land x \notin \Ran(g)).
$$
Since $x \in X$ and $x \notin A_0$, it follows that $x \in \Ran(g)$.

Let $n$ be a natural number, and suppose $x \in A_{n+1}$ and $g(y) = x$. Then $y$ lies in the [[relation|image]] $f[A]$. Since $A_{n+1} = g[f[A_n]]$, the definition of the [[relation|image]] gives some $z \in f[A_n]$ with $g(z) = x$. As $g$ is [[injective|injective]], $z = y$, and therefore $y \in f[A_n]$. By the description of $A$, every member of $A_n$ lies in $A$, so $y$ lies in the image $f[A]$.

If $y \in Y$ and $y \notin f[A]$, then the [[function|value]] $g(y)$ does not lie in $A$. Since $g$ is a [[function|function from]] $Y$ to $X$ and $y \in Y$, $y$ is a set and $g(y)$ is defined. Let $x = g(y)$. By the definition of the [[function|value]] and of the [[relation|range]], $x \in \Ran(g)$. Suppose $x \in A$. Then $x \in A_n$ for some natural number $n$. If $n = 0$, then $x \in A_0$, so, by the description of $A_0$, $x \in X$ and $x \notin \Ran(g)$. This is impossible. If $n = k + 1$ for a natural number $k$, the claim just shown yields $y \in f[A]$, which contradicts $y \notin f[A]$. Thus $x \notin A$.

The class $h$ is a [[relation|relation]] from $X$ to $Y$. Let $\Tuple{x, y} \in h$. By the description of $h$, either $\Tuple{x, y} \in f$, and then $\Tuple{x, y}$ lies in the [[cartesian-product|Cartesian product]] $X \times Y$ because $f$ is a [[relation|relation]] from $X$ to $Y$, or else $\Tuple{y, x} \in g$. In the second case $g$ is a [[relation|relation]] from $Y$ to $X$, so $x \in X$ and $y \in Y$, and therefore $\Tuple{x, y}$ lies in the [[cartesian-product|Cartesian product]] $X \times Y$.

The class $h$ is a function. Suppose $\Tuple{x, y} \in h$ and $\Tuple{x, y'} \in h$. By the description of $h$, the two pairs fall under the same alternative, since one alternative requires $x \in A$ and the other requires $x \notin A$. If $x \in A$, then $f(x) = y$ and $f(x) = y'$. Since $f$ is a [[function|function]], $y = y'$. If $x \notin A$, then $g(y) = x$ and $g(y') = x$. Since $g$ is [[injective|injective]], $y = y'$.

The domain of $h$ is $X$. If $x \in \Dom(h)$, then $\Tuple{x, y} \in h$ for some $y$. By the description of $h$, either $\Tuple{x, y} \in f$, and then $x \in X$ because $f$ is a [[relation|relation]] from $X$ to $Y$, or else $\Tuple{y, x} \in g$, and then $x \in X$ because $g$ is a [[relation|relation]] from $Y$ to $X$. Conversely, let $x \in X$. Then $x$ is a set. If $x \in A$, then $x \in \Dom(f)$, because $f$ is a [[function|function from]] $X$ to $Y$, so the [[function|value]] $f(x)$ is defined. The description of $h$ gives that the pair of $x$ with $f(x)$ lies in $h$. If $x \notin A$, the claim already established for a member of $X$ outside $A$ gives $x \in \Ran(g)$, so $x = g(y)$ for some $y$, and the description of $h$ gives that the pair of $x$ with $y$ lies in $h$. The classes $\Dom(h)$ and $X$ have the same members, and by the [[axiom-of-extensionality|axiom of extensionality]] they are equal.

The class $h$ is injective. Let $x$ and $x'$ lie in the domain of $h$, and suppose that the [[function|value]] of $h$ at $x$ equals its value at $x'$. Write $y$ for this common value. By the description of $h$, either $x \in A$ and $f(x) = y$, or $x \notin A$ and $g(y) = x$, and likewise for $x'$. If $x \in A$ and $x' \in A$, then $f(x) = f(x')$. Since $f$ is [[injective|injective]], $x = x'$. If $x \in A$ and $x' \notin A$, then $x \in A_n$ for some natural number $n$, and $f(x) = y$, so $y \in f[A_n]$. Since $g(y) = x'$ and $A_{n+1} = g[f[A_n]]$, it follows that $x' \in A_{n+1}$, and therefore $x' \in A$, which contradicts $x' \notin A$. The case in which $x \notin A$ and $x' \in A$ is the same argument with $x$ and $x'$ exchanged. If $x \notin A$ and $x' \notin A$, then $g(y) = x$ and $g(y) = x'$. Since $g$ is a [[function|function]], $x = x'$.

The range of $h$ is $Y$. If $y \in \Ran(h)$, then $\Tuple{x, y} \in h$ for some $x$. By the description of $h$, either $\Tuple{x, y} \in f$, and then $y \in Y$ because $f$ is a [[relation|relation]] from $X$ to $Y$, or else $\Tuple{y, x} \in g$, and then $y \in Y$ because $g$ is a [[relation|relation]] from $Y$ to $X$. Conversely, let $y \in Y$. If $y$ lies in the image $f[A]$, then $f(x) = y$ for some $x \in A$, so the description of $h$ gives that the pair of $x$ with $y$ lies in $h$. If $y \notin f[A]$, the claim already established for a member of $Y$ outside that image gives $g(y) \notin A$. Set $x = g(y)$. Then $x \notin A$, so the description of $h$ gives that the pair of $x$ with $y$ lies in $h$. The classes $\Ran(h)$ and $Y$ have the same members, and by the [[axiom-of-extensionality|axiom of extensionality]] they are equal.

Thus $h$ is a [[function|function from]] $X$ to $Y$, $h$ is [[injective|injective]], and $h$ is [[surjective|surjective]] [[surjective|onto]] $Y$. Therefore $h$ is a [[bijective|bijection from]] $X$ to $Y$.
