---
aliases:
  - Ordered Pair Is a Set
  - ordered pair is a set
  - Ordered Pairs Are Sets
  - ordered pairs are sets
type: theorem
lean:
  - lean/MkLib/SetTheory/Theorems/OrderedPairIsElement.lean
status: reviewed
category: Set Theory
sub-category: Cartesian product
update: 2026-12-22
---

## _Statement_

For any sets $x$ and $y$, the [[ordered-pair|ordered pair]] $\Tuple{x, y}$ is a set; i.e.,
$$
(\IsElement(x) \land \IsElement(y)) \implies \IsElement(\Tuple{x, y}).
$$

## _Proof_

The [[axiom-of-pairing|axiom of pairing]] gives that $\Class{x, y}$ is a set. By the [[axiom-of-extensionality|axiom of extensionality]], $\Class{x} = \Class{x, x}$, so the [[axiom-of-pairing|axiom of pairing]] gives that $\Class{x}$ is a set, and therefore that $\Class{\Class{x}, \Class{x, y}}$ is a set. Hence $\Tuple{x, y}$ is a set, by the definition of the [[ordered-pair|ordered pair]],
$$
\Tuple{x, y} = \Class{\Class{x}, \Class{x, y}}.
$$
