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
update: 2026-12-27
---

## _Statement_

For any sets $x$ and $y$, the _ordered pair_ $\Tuple{x, y}$ is [[axiom-schema-of-class-comprehension|defined]] by
$$
\Tuple{x, y} := \Class{\Class{x}, \Class{x, y}}.
$$

## _Convention_

#### The class-builder for ordered pairs

Let $\phi(x, y, x_1, \ldots, x_n)$ be a formula in which the variables $x$, $y$, $x_1, \ldots, x_n$ may occur free. For any classes $x_1, \ldots, x_n$, we write $\Class{\Tuple{x, y} : \phi(x, y, x_1, \ldots, x_n)}$ for the class of all ordered pairs $\Tuple{x, y}$ of sets $x$ and $y$ that satisfy $\phi(x, y, x_1, \ldots, x_n)$; i.e., in the [[axiom-schema-of-class-comprehension|class-builder]] notation,
$$
\begin{aligned}
&\Class{\Tuple{x, y} : \phi(x, y, x_1, \ldots, x_n)} \\
&\quad := \Class{p : \exists x\, \exists y\, \bigl(\IsElement(x) \land \IsElement(y) \land p = \Tuple{x, y} \land \phi(x, y, x_1, \ldots, x_n)\bigr)}.
\end{aligned}
$$
The notation itself thus puts in force that $x$ and $y$ are sets, and $\phi$ need not repeat it. The variables that it binds are those written in the pair. When an entry is an expression in the other entry, only the variable of that expression is bound; for example, for any class $X$,
$$
\Class{\Tuple{x, \Class{x}} : x \in X} := \Class{p : \exists x\, \bigl(\IsElement(x) \land p = \Tuple{x, \Class{x}} \land x \in X\bigr)}.
$$

## _Verification_

The definition has the parameters $x$ and $y$. We verify that, for any sets $x$ and $y$, the class it names exists, and we then determine its members.

For any sets $x$ and $y$, by the [[axiom-schema-of-class-comprehension|axiom schema of class-comprehension]], there exists a class $Z$ such that, for any class $w$, $w \in Z$ if and only if $(w = \Class{x} \lor w = \Class{x, y})$ and $w$ is a set. The ordered pair $\Tuple{x, y}$ is such a $Z$. Since $x$ and $y$ are sets, the [[axiom-of-pairing|axiom of pairing]] gives that $\Class{x, x}$ and $\Class{x, y}$ are sets. By the [[axiom-of-extensionality|axiom of extensionality]], $\Class{x} = \Class{x, x}$, so $\Class{x}$ is a set. The condition that $w$ is a set therefore already follows from $w = \Class{x} \lor w = \Class{x, y}$; thus, for any class $w$,
$$
w \in \Tuple{x, y} \iff (w = \Class{x} \lor w = \Class{x, y}).
$$

## _Remark_

### On the choice of definition

For any sets $x$ and $y$, an ordered pair of $x$ and $y$ can be built as a set whose members tell its entries apart. Several such definitions were proposed within a few years of one another. Wiener, in 1914, took
$$
\Class{\Class{\Class{x}, \emptyset}, \Class{\Class{y}}}.
$$

Hausdorff, in the same year, took $\Class{\Class{x, 1}, \Class{y, 2}}$, where $1$ and $2$ are two distinct objects different from $x$ and $y$. Taking $\emptyset$ and $\Class{\emptyset}$ for them gives
$$
\Class{\Class{x, \emptyset}, \Class{y, \Class{\emptyset}}},
$$
which still tells the entries apart when $x$ or $y$ is one of these two sets. Kuratowski, in 1921, took $\Class{\Class{x}, \Class{x, y}}$: the first entry is the one that lies in both members, and the second is whatever else $\Class{x, y}$ contains, or $x$ again when $x = y$. This development adopts Kuratowski’s definition, which is built from the two entries by finite enumeration alone. Any of the three would serve, because a definition of the ordered pair is judged by one property only: two pairs are identical if and only if their first entries are identical and their second entries are identical. For Kuratowski’s definition this property is the [[ordered-pair-characterization|ordered pair characterization]]. What else the pair contains as a set is an artifact of the chosen definition, and nothing later depends on it.
