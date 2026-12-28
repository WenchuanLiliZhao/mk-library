---
aliases:
  - Proper Restriction of an Order Isomorphism
  - proper restriction of an order isomorphism
type: theorem
lean:
  - lean/MkLib/SetTheory/Theorems/CorollaryProperRestrictionOrderIsomorphism.lean
status: ready
category: Set Theory
sub-category: Ordering
update: 2026-12-27
---

## _Statement_

For any classes $X$, $Y$, $R_X$, and $R_Y$, let $f$ be an [[order-isomorphism|order isomorphism]] between $X$ and $Y$ with respect to $R_X$ and $R_Y$, and let $S$ be a proper subclass of $X$. Then the [[relation|restriction]] $f \restriction_S$ of $f$ to $S$ is an order isomorphism between $S$ and the [[relation|image]] $f[S]$ of $S$ under $f$, with respect to $R_X$ and $R_Y$, and $f[S]$ is a proper subclass of $Y$.

## _Proof_

By the definition of the [[relation|restriction]], for any sets $x$ and $y$,
$$
\Tuple{x, y} \in f \restriction_S \iff (\Tuple{x, y} \in f \land x \in S).
$$

The domain of the restriction is $S$. For any sets $x$ and $y$, if $\Tuple{x, y}$ lies in the restriction, then $x \in S$. Suppose $x \in S$. Then $x \in X$, because $S \subseteq X$. Since $f$ is a [[function|function]] $\subseteq X \times Y$ whose domain is $X$, the [[function|value]] $f(x)$ is defined. The membership law puts the pair of $x$ with $f(x)$ in the restriction, so $x$ lies in the domain of the restriction. The two classes have the same members, and by the [[axiom-of-extensionality|axiom of extensionality]] the domain of the restriction is $S$.

The restriction is a [[function|function]], because a pair in it is a pair in $f$ and $f$ is a function. It is a relation $\subseteq S \times f[S]$. The first entry of a pair in the restriction lies in $S$. The second lies in the image $f[S]$, because it is the second entry of a pair in $f$ whose first entry lies in $S$. Together with the domain, the restriction is a function $\subseteq S \times f[S]$ whose domain is $S$.

The restriction is [[injective|injective]]. If $x$ and $x'$ lie in $S$ and the [[function|value]] of the restriction at $x$ equals its value at $x'$, then $f(x) = f(x')$, so $x = x'$ because $f$ is [[injective|injective]].

The range of the restriction is $f[S]$. For each set $z$, $z$ lies in that range if and only if the restriction sends some $s \in S$ to $z$, if and only if $f(s) = z$, if and only if $z \in f[S]$, by the definition of the [[relation|image]]. Thus the restriction is [[surjective|surjective]] [[surjective|onto]] $f[S]$, and it is a [[bijective|bijection]] between $S$ and $f[S]$. For $s \in S$, the [[function|value]] of the restriction at $s$ equals $f(s)$.

Let $x, y \in S$. The value of the restriction at $x$ equals $f(x)$, and the value at $y$ equals $f(y)$. Since $f$ is an [[order-isomorphism|order isomorphism]], $x R_X y$ if and only if $f(x) R_Y f(y)$. Therefore $x R_X y$ if and only if the value of the restriction at $x$ and its value at $y$ give $f(x) R_Y f(y)$. The restriction is an order isomorphism between $S$ and $f[S]$ with respect to $R_X$ and $R_Y$.

It remains to show $f[S] \subsetneq Y$. Since $S \subsetneq X$, one has $S \subseteq X$ and $S \ne X$. Suppose there is no class $x$ such that $x \in X$ and $x \notin S$. For any class $x$, if $x \in S$, then $x \in X$, because $S \subseteq X$. If $x \in X$, then $x \in S$, since otherwise $x \in X$ and $x \notin S$. By the [[axiom-of-extensionality|axiom of extensionality]], $S = X$, which contradicts $S \ne X$. Hence some $x_0 \in X$ satisfies $x_0 \notin S$.

Since $f$ is a [[function|function]] $\subseteq X \times Y$ whose domain is $X$ and $x_0 \in X$, the [[function|value]] $f(x_0)$ lies in $Y$. If $y \in f[S]$, then $y = f(x)$ for some $x \in S$, so $y \in Y$. Thus $f[S] \subseteq Y$. If $f(x_0) \in f[S]$, then $f(s) = f(x_0)$ for some $s \in S$. Since $f$ is [[injective|injective]], $x_0 = s$, and therefore $x_0 \in S$, which contradicts $x_0 \notin S$. Hence $f(x_0) \notin f[S]$. Therefore $f[S] \ne Y$, and $f[S] \subsetneq Y$.
