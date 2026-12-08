---
aliases:
  - Replacement
  - replacement
  - Replacement Theorem
  - replacement theorem
type: theorem
lean:
  - lean/MkLib/SetTheory/Theorems/Replacement.lean
drafted: true
ready: true
reviewed: false
published: false
update: 2026-12-08
---

## _Statement_

If $F$ is a [[function|function]] and the [[relation|domain]] of $F$ is a set, then the range of $F$ is a set; i.e.,
$$
\forall F\, \Bigl( (\bigl( \forall x \forall y \forall y'\, \bigl( (\IsElement(x) \land \IsElement(y) \land \IsElement(y') \land \Tuple{x, y} \in F \land \Tuple{x, y'} \in F) \implies y = y' \bigr) \bigr) \land \IsElement(\Dom(F))) \implies \IsElement(\Ran(F)) \Bigr).
$$

## _Proof_

If the range of $F$ is not a set, an [[injective|injective]] [[function|function]] from the [[universal-class|universal class]] into that range yields, by a choice of preimages under $F$, an injective function from the universal class into the domain, which contradicts the hypothesis that the domain is a set.

If $\Ran(F)$ is a set, the conclusion holds. Suppose that $\Ran(F)$ is not a set. By the [[axiom-of-limitation-of-size|axiom of limitation of size]], the [[universal-class|universal class]] [[embedding|embeds into]] $\Ran(F)$. Thus there is an [[injective|injective]] [[function|function from]] $I : \Universe \to \Ran(F)$.

For each set $v$, the definition of the [[universal-class|universal class]] gives $v \in \Universe$. The domain of $I$ is $\Universe$, so the [[function|value]] $I(v)$ is defined, and $I(v)$ lies in the range of $F$. Thus there is a set $a$ in the domain of $F$ such that $F(a) = I(v)$. Choose one such set and denote it by $a_v$, so that $F(a_v) = I(v)$.

We [[axiom-schema-of-class-comprehension|define]] $G$ by
$$
G := \Class{\Tuple{v, a} : \IsElement(v) \land a = a_v}.
$$
For all sets $v$ and $a$,
$$
\Tuple{v, a} \in G \iff a = a_v.
$$
Whenever $v$ is a set, $\Tuple{v, a_v} \in G$.

The class $G$ is a [[function|function]]. If $\Tuple{v, a} \in G$ and $\Tuple{v, a'} \in G$, then $a = a_v = a'$.

The domain of $G$ is the universe. By the definition of the [[relation|domain]], a set lies in the domain of a class if and only if it is the first entry of some ordered pair in that class. If $v \in \Dom(G)$, then $\Tuple{v, a} \in G$ for some $a$, so the membership law of $G$ gives that $v$ is a set, and therefore $v \in \Universe$. If $v \in \Universe$, then $v$ is a set, so $G(v) = a_v$ and $v \in \Dom(G)$. The two classes have the same members, and the [[axiom-of-extensionality|axiom of extensionality]] gives $\Dom(G) = \Universe$.

The class $G$ is a [[relation|relation]] from $\Universe$ to $\Dom(F)$. If $\Tuple{v, a} \in G$, then $v \in \Universe$ and $a = a_v$. The choice of $a_v$ gives $F(a) = I(v)$, so $a \in \Dom(F)$. By the definition of the [[cartesian-product|Cartesian product]], $\Tuple{v, a} \in \Universe \times \Dom(F)$.

The class $G$ is [[injective|injective]]. Let $v$ and $v'$ be sets, and suppose that the [[function|value]] of $G$ at $v$ equals its value at $v'$. The membership law of $G$ gives $G(v) = a_v$ and $G(v') = a_{v'}$, so $a_v = a_{v'}$. The choice of these preimages gives $F(a_v) = I(v)$ and $F(a_{v'}) = I(v')$. Since $F$ is a [[function|function]], $I(v) = I(v')$. Since $I$ is [[injective|injective]], $v = v'$.

Thus $G$ is an [[injective|injective]] [[function|function from]] $\Universe$ to $\Dom(F)$, and the universal class [[embedding|embeds into]] $\Dom(F)$. By the [[axiom-of-limitation-of-size|axiom of limitation of size]], $\Dom(F)$ is not a set, contrary to the hypothesis that $\Dom(F)$ is a set.
