---
aliases:
  - Ordering Characterization
  - ordering characterization
type: theorem
lean:
  - lean/MkLib/SetTheory/Theorems/OrderingCharacterization.lean
drafted: true
ready: true
reviewed: false
published: false
update: 2026-12-08
---

## _Statement_

For classes $R$ and $X$, $R$ is an [[ordering|ordering]] on $X$ if and only if there is a [[strict-ordering|strict ordering]] $\prec$ on $X$ such that $R$ is the [[induced-ordering|ordering induced by]] $\prec$ on $X$.

## _Proof_

($\Rightarrow$) Suppose $R$ is an ordering on $X$. By the [[axiom-schema-of-class-comprehension|axiom schema of class-comprehension]], there is a class $\prec$ whose members are the [[ordered-pair|ordered pairs]] $\Tuple{x, y}$ of elements of $X$ for which $xRy$ and $x \ne y$; i.e.,
$$
\prec := \Class{\Tuple{x, y} : x \in X \land y \in X \land xRy \land x \ne y}.
$$
Since an [[ordered-pair-is-a-set|ordered pair is a set]], each such pair may belong to a class. For $x, y \in X$, the membership law of $\prec$ is
$$
x \prec y \iff (xRy \land x \ne y).
$$

Every member of $\prec$ is an ordered pair of elements of $X$, so $\prec$ is a [[relation|relation]] on $X$.

The relation $\prec$ is [[antisymmetric-asymmetric-and-antireflexive|asymmetric]] on $X$. Let $x, y \in X$, and suppose $x \prec y$ and $y \prec x$. The membership law gives $xRy$, $yRx$, and $x \ne y$. Since $R$ is [[antisymmetric-asymmetric-and-antireflexive|antisymmetric]], $x = y$, which contradicts $x \ne y$.

The relation $\prec$ is [[transitive|transitive]]. Suppose $x \prec y$ and $y \prec z$. Then $x, y, z \in X$, the membership law gives $xRy$ and $yRz$, and $x \ne y$. Since $R$ is [[transitive|transitive]], $xRz$. If $x = z$, then $y \prec x$, so $yRx$. Thus $xRy$ and $yRx$, and since $R$ is [[antisymmetric-asymmetric-and-antireflexive|antisymmetric]], $x = y$, contradicting $x \ne y$. Hence $x \ne z$, and the membership law gives $x \prec z$.

Therefore $\prec$ is a [[strict-ordering|strict ordering]] on $X$. Let $x, y \in X$. If $xRy$, then $x = y$ or $x \ne y$. If $x = y$, the disjunction $x \prec y \lor x = y$ holds. If $x \ne y$, the membership law gives $x \prec y$. Conversely, if $x \prec y$, then $xRy$ by the membership law. If $x = y$, then $xRx$, because $R$ is [[reflexive|reflexive]] on $X$. Thus $xRy$ if and only if $x \prec y$ or $x = y$. Since $R$ is a relation on $X$ and $\prec$ is a relation on $X$, $R$ is the [[induced-ordering|ordering induced by]] $\prec$ on $X$.

($\Leftarrow$) Suppose $\prec$ is a strict ordering on $X$ and $R$ is the ordering induced by $\prec$ on $X$. Then $R$ is a relation on $X$, and for $x, y \in X$ one has $xRy$ if and only if $x \prec y$ or $x = y$.

The relation $R$ is reflexive on $X$. If $x \in X$, then $x = x$, so the inducing equivalence gives $xRx$.

The relation $R$ is transitive. Suppose $xRy$ and $yRz$. Since $R$ is a [[relation|relation]] on $X$, one has $x, y, z \in X$. The inducing equivalence divides the hypothesis into four cases. If $x \prec y$ and $y \prec z$, then, since $\prec$ is [[transitive|transitive]], $x \prec z$, and therefore $xRz$. If $x \prec y$ and $y = z$, then $xRy$ is $xRz$. If $x = y$ and $y \prec z$, then $yRz$ is $xRz$. If $x = y$ and $y = z$, then $x = x$, so the inducing equivalence gives $xRx$, which is $xRz$.

The relation $R$ is antisymmetric. Suppose $x, y \in X$, $xRy$, and $yRx$. The inducing equivalence applied to $xRy$ gives $x \prec y$ or $x = y$. If $x = y$, the elements are equal. If $x \prec y$, the same equivalence applied to $yRx$ gives $y \prec x$ or $y = x$. Since $\prec$ is [[antisymmetric-asymmetric-and-antireflexive|asymmetric]] on $X$, $y \prec x$ is excluded, so $y = x$.

Therefore $R$ is an ordering on $X$.
