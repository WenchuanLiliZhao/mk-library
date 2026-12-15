---
aliases:
  - Inverse Relation Characterization
  - inverse relation characterization
type: theorem
lean:
  - lean/MkLib/SetTheory/Theorems/RelationInverseCharacterization.lean
status: reviewed
category: Set Theory
sub-category: Relations and Functions
update: 2026-12-13
---

## _Statement_

Let $R$ be a [[relation|relation]]. For each set $a$ and each set $b$, the [[ordered-pair|ordered pair]] $\Tuple{a, b}$ belongs to the inverse relation $R^{-1}$ if and only if the ordered pair $\Tuple{b, a}$ belongs to $R$; i.e.,
$$
\Tuple{a, b} \in R^{-1} \iff \Tuple{b, a} \in R.
$$

## _Proof_

By the definition of the [[relation|inverse relation]], for each set $a$ and each set $b$, $\Tuple{a, b} \in R^{-1}$ if and only if there are sets $x$ and $y$ such that $\Tuple{a, b} = \Tuple{y, x}$ and $\Tuple{x, y} \in R$. This is the membership law of the inverse relation.

($\Rightarrow$) Suppose $\Tuple{a, b} \in R^{-1}$. The membership law of the inverse relation gives sets $x$ and $y$ such that $\Tuple{a, b} = \Tuple{y, x}$ and $\Tuple{x, y} \in R$. The [[ordered-pair-characterization|ordered pair characterization]] gives $a = y$ and $b = x$, so $\Tuple{b, a} \in R$.

($\Leftarrow$) Suppose $\Tuple{b, a} \in R$. Take $x = b$ and $y = a$. Then $\Tuple{a, b} = \Tuple{y, x}$ and $\Tuple{x, y} \in R$, and the membership law of the inverse relation gives $\Tuple{a, b} \in R^{-1}$.
