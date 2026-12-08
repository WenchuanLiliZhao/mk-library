---
aliases:
  - Ordered Pair Characterization
  - ordered pair characterization
type: theorem
lean:
  - lean/MkLib/SetTheory/Theorems/OrderedPairCharacterization.lean
drafted: true
ready: true
reviewed: true
published: true
update: 2026-12-08
---

## _Statement_

Let $x$, $y$, $x'$, and $y'$ be sets. The [[ordered-pair|ordered pairs]] $\Tuple{x, y}$ and $\Tuple{x', y'}$ are identical if and only if $x = x'$ and $y = y'$; i.e.,
$$
\Tuple{x, y} = \Tuple{x', y'} \iff (x = x' \land y = y').
$$

## _Proof_

($\Leftarrow$) If $x = x'$ and $y = y'$, then $\Tuple{x, y} = \Tuple{x', y'}$, by the definition of the [[ordered-pair|ordered pair]].

($\Rightarrow$) Suppose $\Tuple{x, y} = \Tuple{x', y'}$. By the definition of the [[ordered-pair|ordered pair]], and by the [[axiom-of-extensionality|axiom of extensionality]] in the form $\Class{x, x} = \Class{x}$,
$$
\Class{\Class{x, x}, \Class{x, y}} = \Class{\Class{x', x'}, \Class{x', y'}}.
$$
Write $A$, $B$, $A'$, and $B'$ for the four classes $\Class{x, x}$, $\Class{x, y}$, $\Class{x', x'}$, and $\Class{x', y'}$. The [[axiom-of-pairing|axiom of pairing]] gives that all four are sets. For classes $a$ and $b$, a set belongs to $\Class{a, b}$ if and only if it equals $a$ or $b$; this membership law is used throughout. By it, each of $A$ and $B$ belongs to $\Class{A', B'}$, and each of $A'$ and $B'$ belongs to $\Class{A, B}$. The combinations of those memberships are $A = A'$ and $B = B'$, or else $A = B'$ and $B = A'$.

Suppose $A = A'$ and $B = B'$. By the membership law, $x \in A$, hence $x \in A'$, and therefore $x = x'$. The membership law, applied to $B = B'$, gives $x = x'$ and $y = y'$, or else $x = y'$ and $y = x'$. In the second alternative, $y = x' = x = y'$, so $y = y'$.

Suppose $A = B'$ and $B = A'$. Then $B = \Class{x', x'}$, so the membership law gives $x = x'$ and $y = x'$. Hence $A = \Class{x', x'}$. Together with $A = B'$ this is $\Class{x', x'} = \Class{x', y'}$. Since $y'$ is a set, $y' \in \Class{x', y'}$, so $y' \in \Class{x', x'}$, and therefore $y' = x'$. Thus $x = x'$ and $y = y'$.
