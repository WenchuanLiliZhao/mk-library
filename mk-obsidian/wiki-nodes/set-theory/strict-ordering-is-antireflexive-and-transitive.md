---
aliases:
  - Strict Ordering Is Antireflexive and Transitive
  - strict ordering is antireflexive and transitive
type: theorem
lean:
  - lean/MkLib/SetTheory/Theorems/StrictOrderingAntireflexive.lean
drafted: true
ready: true
reviewed: false
published: false
update: 2026-12-08
---

## _Statement_

For classes $R$ and $X$, $R$ is a [[strict-ordering|strict ordering]] on $X$ if and only if $R$ is a [[relation|relation]] on $X$ that is [[antisymmetric-asymmetric-and-antireflexive|antireflexive]] on $X$ and [[transitive|transitive]].

## _Proof_

($\Rightarrow$) Suppose $R$ is a strict ordering on $X$. By the definition of a [[strict-ordering|strict ordering]], $R$ is a [[relation|relation]] on $X$, $R$ is [[antisymmetric-asymmetric-and-antireflexive|asymmetric]] on $X$, and $R$ is [[transitive|transitive]]. Let $x \in X$, and suppose $xRx$. Since $R$ is asymmetric on $X$, $\neg(xRx)$, which contradicts the supposition. By the definition of [[antisymmetric-asymmetric-and-antireflexive|antireflexive]], $R$ is antireflexive on $X$.

($\Leftarrow$) Suppose $R$ is a relation on $X$, $R$ is antireflexive on $X$, and $R$ is transitive. Let $x, y \in X$, and suppose $xRy$ and $yRx$. Since $R$ is [[transitive|transitive]], $xRx$. Since $R$ is [[antisymmetric-asymmetric-and-antireflexive|antireflexive]] on $X$, $\neg(xRx)$. This contradicts $xRx$. Therefore $xRy$ excludes $yRx$, so $R$ is [[antisymmetric-asymmetric-and-antireflexive|asymmetric]] on $X$. By the definition of a [[strict-ordering|strict ordering]], $R$ is a strict ordering on $X$.
