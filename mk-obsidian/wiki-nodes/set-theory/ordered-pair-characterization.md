---
aliases:
  - Ordered Pair Characterization
  - ordered pair characterization
type: theorem
lean:
  - lean/MkLib/SetTheory/Theorems/OrderedPairCharacterization.lean
status: reviewed
category: Set Theory
sub-category: Cartesian product
update: 2026-12-27
---

## _Statement_

For any sets $x$ and $y$, and any sets $x'$ and $y'$, the [[ordered-pair|ordered pairs]] $\Tuple{x, y}$ and $\Tuple{x', y'}$ are identical if and only if $x = x'$ and $y = y'$; i.e.,
$$
\Tuple{x, y} = \Tuple{x', y'} \iff (x = x' \land y = y').
$$

## _Proof_

($\Leftarrow$) If $x = x'$ and $y = y'$, then $\Class{x} = \Class{x'}$ and $\Class{x, y} = \Class{x', y'}$, and hence $\Tuple{x, y} = \Tuple{x', y'}$, by the definition of the [[ordered-pair|ordered pair]].

($\Rightarrow$) Suppose $\Tuple{x, y} = \Tuple{x', y'}$. By the definition of the [[ordered-pair|ordered pair]],
$$
\Class{\Class{x}, \Class{x, y}} = \Class{\Class{x'}, \Class{x', y'}}.
$$
By the [[axiom-schema-of-class-comprehension|class-builder]], a set that belongs to $\Class{a, b}$ equals $a$ or $b$. Call this the membership law of a pair. Since $\Class{x} \in \Tuple{x, y}$, one has $\Class{x} \in \Tuple{x', y'}$, and the membership law gives $\Class{x} = \Class{x'}$ or $\Class{x} = \Class{x', y'}$.

If $\Class{x} = \Class{x'}$, then $x = x'$, because the only member of a [[axiom-schema-of-class-comprehension|singleton]] is its element. Also $\Class{x, y} \in \Tuple{x, y}$, so $\Class{x, y} \in \Tuple{x', y'}$, and the membership law gives $\Class{x, y} = \Class{x'}$ or $\Class{x, y} = \Class{x', y'}$. Suppose $\Class{x, y} = \Class{x'}$. If $y \ne x'$, then $y \ne x$, so $\Class{x, y}$ contains two distinct elements while $\Class{x'}$ contains only one, and this alternative is impossible. Thus $y = x'$, and hence $y = x$. It follows that $\Tuple{x', y'} = \Tuple{x, y} = \Class{\Class{x}}$, since $\Class{x, x} = \Class{x}$ by the [[axiom-of-extensionality|axiom of extensionality]]. Since $\Class{x} = \Class{x'}$, this gives $\Tuple{x', y'} = \Class{\Class{x'}}$. Therefore $\Class{x', y'} \in \Class{\Class{x'}}$, so $\Class{x', y'} = \Class{x'}$, and hence $x' = y'$. Thus $y = y'$.

Suppose $\Class{x, y} = \Class{x', y'}$, still under $\Class{x} = \Class{x'}$. Then $y \in \Class{x', y'}$, so $y = x'$ or $y = y'$. If $y = y'$, then $x = x'$ and $y = y'$. If $y = x'$, then $y = x$, so $\Class{x, y} = \Class{x'}$, and therefore $\Class{x', y'} = \Class{x'}$, and hence $y' = y$.

If $\Class{x} = \Class{x', y'}$, then $x'$ and $y'$ are members of $\Class{x}$, which contains only one element, so $x' = y'$. Hence $\Class{x', y'} = \Class{x'}$, and therefore $\Class{x} = \Class{x'}$. The preceding case then yields $x = x'$ and $y = y'$.

## _Remark_

### On counting elements

In the proof, alternatives are set aside by comparing numbers of elements. Under the assumptions $\Class{x} = \Class{x'}$ and hence $x = x'$, the equality $\Class{x, y} = \Class{x'}$ is declared impossible when $y \ne x'$, because $\Class{x, y}$ then contains two distinct elements while $\Class{x'}$ contains only one. The equality $\Class{x} = \Class{x', y'}$ is read in the same way, and yields $x' = y'$ at once. These comparisons are intuitive steps. The language of the development gives them no formal support: nothing yet says of a class that it has two elements, or one, and the resources in force are membership and identity.

The same exclusion is proved from those resources. For any sets $x$, $y$, and $x'$, assume $x = x'$ and $y \ne x'$. Suppose $\Class{x, y} = \Class{x'}$. By the [[axiom-schema-of-class-comprehension|class-builder]], $y \in \Class{x, y}$, since $y = y$ and $\IsElement(y)$. Identical classes have the same members, so $y \in \Class{x'}$. Reading the [[axiom-schema-of-class-comprehension|class-builder]] at $\Class{x'}$ gives
$$
\forall w\,(w \in \Class{x'} \iff (w = x' \land \IsElement(w))).
$$
Hence $y = x'$, which contradicts $y \ne x'$. Therefore $\Class{x, y} \ne \Class{x'}$, and the alternative $\Class{x, y} = \Class{x'}$ forces $y = x'$. Similarly, $\Class{x} = \Class{x', y'}$ forces $x' = y'$.

The same reliance is ordinary in a mathematical proof. A written proof may use an intuition that the language of its system does not underwrite, and a formalized proof is the later check.
