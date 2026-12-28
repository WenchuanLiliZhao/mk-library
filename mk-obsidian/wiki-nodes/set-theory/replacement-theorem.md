---
aliases:
  - Replacement Theorem
  - replacement theorem
type: theorem
lean:
  - lean/MkLib/SetTheory/Theorems/Replacement.lean
status: ready
category: Set Theory
sub-category: Limitation of size
update: 2026-12-27
---

## _Statement_

If $F$ is a [[function|function]] and the [[relation|domain]] of $F$ is a set, then the range of $F$ is a set; i.e.,
$$
\begin{aligned}
&\forall F\, \Bigl( (\bigl( \forall x \forall y \forall y'\, \bigl( (\IsElement(x) \land \IsElement(y) \land \IsElement(y') \land \Tuple{x, y} \in F \land \Tuple{x, y'} \in F) \\
&\quad \quad \quad \implies y = y' \bigr) \bigr) \\
&\quad \quad {} \land \IsElement(\Dom(F))) \\
&\quad \implies \IsElement(\Ran(F)) \Bigr).
\end{aligned}
$$

## _Proof_

Let $F$ be a function whose domain is a set. Suppose that $\Ran(F)$ is not a set. By the [[axiom-of-limitation-of-size|axiom of limitation of size]], the [[universal-class|universal class]] [[injective|embeds into]] $\Ran(F)$, so there is an [[injective|injection]] $I$ between $\Universe$ and $\Ran(F)$ whose domain is $\Universe$.

By the definition of the [[universal-class|universal class]], a class belongs to $\Universe$ if and only if it is a set. By the definition of a [[function|function]] $\subseteq \Universe \times \Ran(F)$ whose domain is $\Universe$, the domain of $I$ is $\Universe$. For each set $v$, one therefore has $v \in \Universe$, so $I(v)$ is defined, and we [[axiom-schema-of-class-comprehension|define]] $S_v$, the fibre of $I(v)$, by
$$
S_v := \Class{x : x \in \Dom(F) \land F(x) = I(v)}.
$$
For any class $x$,
$$
x \in S_v \iff \bigl( x \in \Dom(F) \land F(x) = I(v) \bigr).
$$

The membership law gives $S_v \subseteq \Dom(F)$. Since $\Dom(F)$ is a set, the [[subset-of-a-set|subset theorem]] gives that $S_v$ is a set.

We [[axiom-schema-of-class-comprehension|define]] $G$ by
$$
G := \Class{\Tuple{v, S} : \IsElement(v) \land \IsElement(S) \land \forall x\, \bigl( x \in S \iff x \in S_v \bigr)}.
$$
For any sets $v$ and $S$,
$$
\Tuple{v, S} \in G \iff \forall x\, \bigl( x \in S \iff x \in S_v \bigr).
$$

By the definition of $G$, every element of $G$ is an ordered pair $\Tuple{v, S}$ of sets $v$ and $S$, and the membership law of $G$ gives that $S$ and $S_v$ have the same members. Since $S_v \subseteq \Dom(F)$, one has $S \subseteq \Dom(F)$. By the definition of the [[power-class|power class]], $S \in \Power{\Dom(F)}$. Since $v$ is a set, $v \in \Universe$. By the definition of the [[cartesian-product|Cartesian product]], $\Tuple{v, S} \in \Universe \times \Power{\Dom(F)}$. Thus $G$ is a [[relation|relation]] $\subseteq \Universe \times \Power{\Dom(F)}$.

For any sets $v$, $S$, and $S'$, suppose $\Tuple{v, S} \in G$ and $\Tuple{v, S'} \in G$. The membership law of $G$ gives that $S$ and $S'$ have the same members as $S_v$, and therefore the same members as one another. By the [[axiom-of-extensionality|axiom of extensionality]], $S = S'$. For each set $v$, there is therefore at most one set $S$ such that $\Tuple{v, S} \in G$. The class $G$ is a relation. By the definition of a [[function|function]], $G$ is a function.

The domain of $G$ is $\Universe$. By the definition of the [[relation|domain]], for any class $v$, $v \in \Dom(G)$ if and only if $v$ is a set and $\Tuple{v, S} \in G$ for some set $S$. If $v \in \Dom(G)$, then $v$ is a set, so $v \in \Universe$. If $v \in \Universe$, then $v$ is a set and $S_v$ is a set, so the membership law of $G$ gives $\Tuple{v, S_v} \in G$, and therefore $v \in \Dom(G)$. The two classes have the same members, and the [[axiom-of-extensionality|axiom of extensionality]] gives $\Dom(G) = \Universe$.

By the definition of a [[function|function]] $\subseteq \Universe \times \Power{\Dom(F)}$ whose domain is $\Universe$, $G$ is a function $\subseteq \Universe \times \Power{\Dom(F)}$ whose domain is $\Universe$.

The class $G$ is injective. For any sets $v$ and $v'$, suppose $G(v) = G(v')$. Since $\Dom(G) = \Universe$, both sets lie in $\Dom(G)$. By the definition of the [[function|value]], $\Tuple{v, G(v)} \in G$ and $\Tuple{v', G(v)} \in G$, so the membership law of $G$ gives that $G(v)$ has the same members as $S_v$ and as $S_{v'}$. Since $I$ is a [[relation|relation]] $\subseteq \Universe \times \Ran(F)$, one has $I(v) \in \Ran(F)$. By the definition of the [[relation|range]], there is a set $x$ with $\Tuple{x, I(v)} \in F$; then $x \in \Dom(F)$, and $F(x) = I(v)$ by the definition of the value. The membership law of $S_v$ therefore gives $x \in S_v$. Since $x \in S_v$ and $G(v)$ has the same members as $S_v$, one has $x \in G(v)$. Since $G(v)$ has the same members as $S_{v'}$, one has $x \in S_{v'}$, and therefore $F(x) = I(v')$. Hence $I(v) = F(x) = I(v')$. Since $I$ is [[injective|injective]], $v = v'$.

Thus $G$ is an [[injective|injection]] between $\Universe$ and $\Power{\Dom(F)}$ whose domain is $\Universe$, and the universal class [[injective|embeds into]] $\Power{\Dom(F)}$. By the [[axiom-of-limitation-of-size|axiom of limitation of size]], $\Power{\Dom(F)}$ is not a set. Since $\Dom(F)$ is a set, the [[axiom-of-power-set|axiom of power set]] gives that $\Power{\Dom(F)}$ is a set. This contradiction shows that $\Ran(F)$ is a set.
