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
status: ready
category: Set Theory
sub-category: Limitation of size
update: 2026-12-13
---

## _Statement_

A subclass of a set is a set; i.e.,
$$
\forall X \forall Y\, \bigl( (\IsElement(X) \land Y \subseteq X) \implies \IsElement(Y) \bigr).
$$

## _Proof_

Suppose that $X$ is a set, that $Y \subseteq X$, and that $Y$ is not a set. By the [[axiom-of-limitation-of-size|axiom of limitation of size]], the [[universal-class|universal class]] [[injective|embeds into]] $Y$, so there is an [[injective|injective]] [[function|function]] $I \subseteq \Universe \times Y$ whose domain is $\Universe$.

By the definition of a [[function|function]] $\subseteq \Universe \times Y$, the class $I$ is a [[relation|relation]] $\subseteq \Universe \times Y$, so $I$ is contained in the [[cartesian-product|Cartesian product]] $\Universe \times Y$. Let $p \in I$. Then $p \in \Universe \times Y$, so, by the definition of the [[cartesian-product|Cartesian product]], there are sets $x$ and $y$ such that $p = \Tuple{x, y}$, $x \in \Universe$, and $y \in Y$. Since $Y \subseteq X$, one has $y \in X$, and, by the definition of the [[cartesian-product|Cartesian product]], $p \in \Universe \times X$. Thus $I$ is a relation $\subseteq \Universe \times X$.

Since $I$ is a function $\subseteq \Universe \times Y$ whose domain is $\Universe$, the class $I$ is a function and the domain of $I$ is $\Universe$. The class $I$ is a relation $\subseteq \Universe \times X$. By the definition of a [[function|function]] $\subseteq \Universe \times X$ whose domain is $\Universe$, one has that $I$ is a function $\subseteq \Universe \times X$ whose domain is $\Universe$. The class $I$ is still injective, so, by the definition of an [[injective|embedding]], the universal class embeds into $X$.

By the [[axiom-of-limitation-of-size|axiom of limitation of size]], $X$ is not a set. This contradicts the hypothesis that $X$ is a set, so $Y$ is a set.
