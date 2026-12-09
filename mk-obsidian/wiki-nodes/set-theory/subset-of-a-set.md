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
update: 2026-12-09
---

## _Statement_

A subclass of a set is a set; i.e.,
$$
\forall X \forall Y\, \bigl( (\IsElement(X) \land Y \subseteq X) \implies \IsElement(Y) \bigr).
$$

## _Proof_

Suppose that $X$ is a set, that $Y \subseteq X$, and that $Y$ is not a set. By the [[axiom-of-limitation-of-size|axiom of limitation of size]], the [[universal-class|universal class]] [[embedding|embeds into]] $Y$, so there is an [[injective|injective]] [[function|function]] $I$ from $\Universe$ to $Y$.

By the definition of a [[function|function from]] $\Universe$ to $Y$, the class $I$ is a [[relation|relation]] from $\Universe$ to $Y$, so $I$ is contained in the [[cartesian-product|Cartesian product]] $\Universe \times Y$. Let $p \in I$. Then $p \in \Universe \times Y$, so, by the definition of the [[cartesian-product|Cartesian product]], there are sets $x$ and $y$ such that $p = \Tuple{x, y}$, $x \in \Universe$, and $y \in Y$. Since $Y \subseteq X$, one has $y \in X$, and, by the definition of the [[cartesian-product|Cartesian product]], $p \in \Universe \times X$. Thus $I$ is a relation from $\Universe$ to $X$.

Since $I : \Universe \to Y$, the class $I$ is a function and the domain of $I$ is $\Universe$. The class $I$ is a relation from $\Universe$ to $X$. By the definition of a [[function|function from]] $\Universe$ to $X$, one has $I : \Universe \to X$. The class $I$ is still injective, so, by the definition of an [[embedding|embedding]], the universal class embeds into $X$.

By the [[axiom-of-limitation-of-size|axiom of limitation of size]], $X$ is not a set. This contradicts the hypothesis that $X$ is a set, so $Y$ is a set.
