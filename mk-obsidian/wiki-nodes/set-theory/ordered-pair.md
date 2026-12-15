---
aliases:
  - Ordered Pair
  - ordered pair
  - Ordered Pairs
  - ordered pairs
  - Kuratowski Ordered Pair
  - Kuratowski ordered pair
type: definition
lean:
  - lean/MkLib/SetTheory/Definitions/PairsAndProducts/OrderedPair.lean
status: reviewed
category: Set Theory
sub-category: Cartesian product
update: 2026-12-13
---

## _Statement_

For any sets $x$ and $y$, the _ordered pair_ $\Tuple{x, y}$ is [[axiom-schema-of-class-comprehension|defined]] by
$$
\Tuple{x, y} := \Class{\Class{x}, \Class{x, y}}.
$$

## _Remark_

### On the choice of definition

An ordered pair can be built as a set whose members tell its entries apart. Several such definitions were proposed within a few years of one another. Wiener, in 1914, took
$$
\Class{\Class{\Class{x}, \emptyset}, \Class{\Class{y}}}.
$$

Hausdorff, in the same year, took $\Class{\Class{x, 1}, \Class{y, 2}}$, where $1$ and $2$ are two distinct objects different from $x$ and $y$. Taking $\emptyset$ and $\Class{\emptyset}$ for them gives
$$
\Class{\Class{x, \emptyset}, \Class{y, \Class{\emptyset}}},
$$
which still tells the entries apart when $x$ or $y$ is one of these two sets. Kuratowski, in 1921, took $\Class{\Class{x}, \Class{x, y}}$: the first entry is the one that lies in both members, and the second is whatever else $\Class{x, y}$ contains, or $x$ again when $x = y$. This development adopts Kuratowski’s definition, which is built from the two entries by finite enumeration alone. Any of the three would serve, because a definition of the ordered pair is judged by one property only: two pairs are identical if and only if their first entries are identical and their second entries are identical. For Kuratowski’s definition this property is the [[ordered-pair-characterization|ordered pair characterization]]. What else the pair contains as a set is an artifact of the chosen definition, and nothing later depends on it.
