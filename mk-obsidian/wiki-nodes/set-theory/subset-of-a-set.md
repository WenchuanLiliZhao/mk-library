---
aliases:
  - Subset of a Set
  - subset of a set
  - Subsets of a Set
  - subsets of a set
  - Subset Theorem
  - subset theorem
type: theorem
lean:
  - lean/MkLib/SetTheory/Theorems/SubsetOfElement.lean
drafted: true
ready: true
reviewed: false
published: false
update: 2026-12-08
---

## _Statement_

A subclass of a set is a set; i.e.,
$$
\forall X \forall Y\, \bigl( (\IsElement(X) \land Y \subseteq X) \implies \IsElement(Y) \bigr).
$$

## _Proof_

Suppose that $Y$ has no members. By the definition of the [[empty-class|empty class]],
$$
\emptyset = \Class{x : x \ne x},
$$
and for every class $x$,
$$
x \in \emptyset \iff (x \ne x \land \IsElement(x)).
$$
No class $x$ satisfies $x \ne x$, so no class belongs to $\emptyset$. The class $Y$ likewise has no members. Thus $Y$ and $\emptyset$ have the same members, and the [[axiom-of-extensionality|axiom of extensionality]] gives $Y = \emptyset$.

It remains to show that $\emptyset$ is a set, using that $X$ is a set. If $\emptyset$ is a set, then $Y$ is a set. Suppose that $\emptyset$ is not a set. By the [[axiom-of-limitation-of-size|axiom of limitation of size]], the [[universal-class|universal class]] [[embedding|embeds into]] $\emptyset$, so there is a [[function|function from]] $I : \Universe \to \emptyset$. Then $I$ is a [[relation|relation]] from $\Universe$ to $\emptyset$, and the domain of $I$ is $\Universe$. Since $X$ is a set, the definition of the [[universal-class|universal class]] gives $X \in \Universe$. $I(X)$ is therefore defined. Since $I$ is a [[relation|relation]] from $\Universe$ to $\emptyset$, that value lies in $\emptyset$. No class belongs to $\emptyset$. This contradiction shows that $\emptyset$ is a set, and therefore that $Y$ is a set.

Suppose that $Y$ has a member, and let $a \in Y$. We [[axiom-schema-of-class-comprehension|define]] $G$ by
$$
G := \Class{\Tuple{x, y} : x \in X \land \bigl( (x \in Y \land y = x) \lor (x \notin Y \land y = a) \bigr)}.
$$
For all sets $x$ and $y$,
$$
\Tuple{x, y} \in G \iff \bigl( x \in X \land \bigl( (x \in Y \land y = x) \lor (x \notin Y \land y = a) \bigr) \bigr).
$$

The class $G$ is a [[function|function]]. Let $\Tuple{x, y}$ and $\Tuple{x, y'}$ lie in $G$. If $x \in Y$, the membership law of $G$ gives $y = x$ and $y' = x$. If $x \notin Y$, it gives $y = a$ and $y' = a$. The two alternatives cannot hold together, since one requires $x \in Y$ and the other requires $x \notin Y$.

The domain of $G$ is $X$. By the definition of the [[relation|domain]], $x \in \Dom(G)$ if and only if $\Tuple{x, y} \in G$ for some set $y$. If $x \in \Dom(G)$, the membership law of $G$ gives $x \in X$. If $x \in X$ and $x \in Y$, then $x$ is a set and $G(x) = x$. If $x \in X$ and $x \notin Y$, then $a$ is a set because $a \in Y$, and $G(x) = a$. In either case $x \in \Dom(G)$. By the [[axiom-of-extensionality|axiom of extensionality]], $\Dom(G) = X$.

The range of $G$ is $Y$. By the definition of the [[relation|range]] and of the value, $z \in \Ran(G)$ if and only if $G(x) = z$ for some set $x$. If $z \in \Ran(G)$, then either $z = x$ with $x \in Y$, or $z = a$ with $a \in Y$; in both cases $z \in Y$. If $z \in Y$, then $z \in X$ because $Y \subseteq X$, and $G(z) = z$, so $z \in \Ran(G)$. By the [[axiom-of-extensionality|axiom of extensionality]], $\Ran(G) = Y$.

Since $G$ is a function and $\Dom(G) = X$ is a set, the [[replacement|replacement theorem]] gives that $\Ran(G)$ is a set. Therefore $Y$ is a set.
