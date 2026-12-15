---
aliases:
  - Singleton Image Criterion Theorem
  - singleton image criterion theorem
type: theorem
lean:
  - lean/MkLib/SetTheory/Theorems/SingletonImageCriterion.lean
status: reviewed
category: Set Theory
sub-category: Relations and Functions
update: 2026-12-14
---

## _Statement_

For any $X$, let $R$ be a [[relation|relation]] on $X$. Then $R$ is an [[equivalence-relation|equivalence relation]] on $X$ if and only if, for each $x, y \in X$, the image under $R$ of the [[axiom-schema-of-class-comprehension|singleton]] of $x$ equals the image under $R$ of the singleton of $y$ if and only if $x$ is related by $R$ to $y$; i.e.,
$$
R[\Class{x}] = R[\Class{y}] \iff xRy.
$$

## _Proof_

For a set $a$, $R[\Class{a}]$ is the [[relation|image]] of the singleton $\Class{a}$ under $R$, and the only member of $\Class{a}$ is $a$. Hence, for every set $a$ and any $u$,
$$
u \in R[\Class{a}] \iff (aRu \land \IsElement(u)).
$$
This biconditional is the description of the image of a singleton.

($\Rightarrow$) Suppose $R$ is an equivalence relation on $X$. By the definition of an [[equivalence-relation|equivalence relation]], $R$ is [[reflexive|reflexive]] on $X$, $R$ is [[symmetric|symmetric]], and $R$ is [[transitive|transitive]]. Let $x, y \in X$. Since $x \in X$ and $y \in X$, $x$ and $y$ are sets.

Suppose $R[\Class{x}] = R[\Class{y}]$. Since $R$ is reflexive on $X$, $xRx$. The description gives $x \in R[\Class{x}]$, and hence $x \in R[\Class{y}]$. The description gives $yRx$, and since $R$ is symmetric, $xRy$.

Suppose $xRy$. Since $R$ is symmetric, $yRx$. For any $z$, if $z \in R[\Class{x}]$, the description gives $xRz$ and that $z$ is a set. Since $R$ is transitive, $yRx$ and $xRz$ give $yRz$, and the description yields $z \in R[\Class{y}]$. If $z \in R[\Class{y}]$, the description gives $yRz$ and that $z$ is a set. Since $R$ is transitive, $xRy$ and $yRz$ give $xRz$, and the description yields $z \in R[\Class{x}]$. The two images therefore have the same members, and the [[axiom-of-extensionality|axiom of extensionality]] gives $R[\Class{x}] = R[\Class{y}]$.

($\Leftarrow$) Suppose that for each $x, y \in X$, $R[\Class{x}] = R[\Class{y}]$ if and only if $xRy$.

Let $x \in X$. Then $R[\Class{x}] = R[\Class{x}]$, so the supposition gives $xRx$. Thus $R$ is reflexive on $X$.

Let $x$ and $y$ be sets, and suppose $xRy$. Since $R$ is a relation on $X$, $\Tuple{x, y} \in X \times X$. By the definition of the [[cartesian-product|Cartesian product]], $\Tuple{x, y} = \Tuple{x', y'}$ for some $x' \in X$ and some $y' \in X$. By the [[ordered-pair-characterization|ordered pair characterization]], $x = x'$ and $y = y'$, so $x \in X$ and $y \in X$. The supposition gives $R[\Class{x}] = R[\Class{y}]$. Since $x \in X$, the preceding paragraph gives $xRx$. The description gives $x \in R[\Class{x}]$, and hence $x \in R[\Class{y}]$. The description gives $yRx$. Thus $R$ is symmetric.

Let $x$, $y$, and $z$ be sets, and suppose $xRy$ and $yRz$. Since $xRy$, $\Tuple{x, y} \in X \times X$, so the definition of the [[cartesian-product|Cartesian product]] and the [[ordered-pair-characterization|ordered pair characterization]] give $x \in X$ and $y \in X$. Since $yRz$, the same two grounds give $z \in X$. The supposition gives $R[\Class{x}] = R[\Class{y}]$ and $R[\Class{y}] = R[\Class{z}]$, so $R[\Class{x}] = R[\Class{z}]$, and hence $xRz$. Thus $R$ is transitive.

By the definition of an [[equivalence-relation|equivalence relation]], $R$ is an equivalence relation on $X$.

## _Remark_

### On extensionality for the relation

For any $X$, let $R$ be a relation on $X$, and let $x, y \in X$. By the [[axiom-of-extensionality|axiom of extensionality]], agreement of membership implies equality of the images $R[\Class{x}]$ and $R[\Class{y}]$. The converse, from that equality to agreement of membership, is the logic of equality, as the remark of that axiom records. The two directions give
$$
R[\Class{x}] = R[\Class{y}] \iff \forall z\,(z \in R[\Class{x}] \iff z \in R[\Class{y}]).
$$
The criterion in the statement is $R[\Class{x}] = R[\Class{y}] \iff xRy$. With the biconditional just given, the criterion is equivalent to
$$
\forall z\,(z \in R[\Class{x}] \iff z \in R[\Class{y}]) \iff xRy.
$$
Hence $R$ is an equivalence relation on $X$ if and only if, for each $x, y \in X$, this membership biconditional holds.

> [!issue] Prove the fiber characterization in model theory
> After model theory has been constructed, prove that for a binary relation on a domain, the relation is an equivalence relation if and only if two elements are related exactly when they have the same successors.

In the picture, the direction from agreement of membership in the two singleton images to $xRy$ has the form of the direction the axiom states, from agreement of membership to equality. The axiom states that direction only. Under ($\Rightarrow$) the direction is proved by reflexivity and symmetry. Reflexivity gives $xRx$. Since $x \in X$, $x$ is a set, and the description of the image of a singleton places $x$ in $R[\Class{x}]$. Equality of the images places $x$ in $R[\Class{y}]$. The description gives $yRx$, and symmetry gives $xRy$. The other direction, from $xRy$ to the agreement, has the form of the converse. Under ($\Rightarrow$), symmetry and transitivity show that the two images have the same members. Where ($\Rightarrow$) concludes that the images are equal, the axiom gives that equality from the agreement.

In the picture, ($\Leftarrow$) recovers reflexivity, symmetry, and transitivity from the criterion. Reflexivity is the case of one element of $X$: the agreement $\forall z\,(z \in R[\Class{x}] \iff z \in R[\Class{x}])$ holds by the logic of equality, and the membership biconditional gives $xRx$. The proof records the same step from the criterion, since $R[\Class{x}] = R[\Class{x}]$. Symmetry and transitivity use that $R$ is a relation on $X$, so that sets related by $R$ belong to $X$.

In the same picture, a relation that meets the membership biconditional need not be the equality pictured in the remark on equality and membership in [[relation|Relation]]. Let $x$ and $y$ be sets with $x \ne y$, let $X$ be the [[universal-class|universal class]], and let $R$ be the Cartesian product $X \times X$. By the definition of the [[universal-class|universal class]], every set belongs to $X$. Since $R$ is $X \times X$, every member of $R$ is a member of $X \times X$, so $R \subseteq X \times X$, and $R$ is a [[relation|relation]] on $X$. For each set $a$ and each set $b$, $a \in X$ and $b \in X$, so by the definition of the [[cartesian-product|Cartesian product]], $\Tuple{a, b} \in X \times X$, and $aRb$. Thus $aRa$, and $bRa$ as well, so $aRb$ implies $bRa$. For each set $c$, $aRc$ holds as well, so $aRb$ and $bRc$ imply $aRc$. Every element of $X$ is a set, and $aRa$ for each set $a$, so $R$ is [[reflexive|reflexive]] on $X$. It is [[symmetric|symmetric]], and it is [[transitive|transitive]]. By the definition of an [[equivalence-relation|equivalence relation]], $R$ is an equivalence relation on $X$, and the membership biconditional holds for each pair of elements of $X$. Thus $xRy$, and $x \ne y$.
