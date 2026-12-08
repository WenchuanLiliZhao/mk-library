---
aliases:
  - Equivalence Relation Is a Symmetric Preorder
  - equivalence relation is a symmetric preorder
type: theorem
lean:
  - lean/MkLib/SetTheory/Theorems/EquivalenceRelationIsSymmetricPreorder.lean
drafted: true
ready: true
reviewed: false
published: false
update: 2026-12-08
---

## _Statement_

For classes $R$ and $X$, $R$ is an [[equivalence-relation|equivalence relation]] on $X$ if and only if $R$ is a [[preorder|preorder]] on $X$ that is [[symmetric|symmetric]].

## _Proof_

($\Rightarrow$) Suppose $R$ is an equivalence relation on $X$. By the definition of an [[equivalence-relation|equivalence relation]], $R$ is a [[relation|relation]] on $X$, $R$ is [[reflexive|reflexive]] on $X$, $R$ is [[symmetric|symmetric]], and $R$ is [[transitive|transitive]]. By the definition of a [[preorder|preorder]], $R$ is a preorder on $X$, and $R$ is symmetric.

($\Leftarrow$) Suppose $R$ is a preorder on $X$ and $R$ is symmetric. By the definition of a [[preorder|preorder]], $R$ is a [[relation|relation]] on $X$, $R$ is [[reflexive|reflexive]] on $X$, and $R$ is [[transitive|transitive]]. By the definition of an [[equivalence-relation|equivalence relation]], $R$ is an equivalence relation on $X$.
