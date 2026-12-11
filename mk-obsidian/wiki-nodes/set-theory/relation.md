---
aliases:
  - Relation
  - relation
  - Relations
  - relations
  - Domain
  - domain
  - Domains
  - domains
  - Range
  - range
  - Ranges
  - ranges
  - Image
  - image
  - Images
  - images
  - Preimage
  - preimage
  - Preimages
  - preimages
  - Inverse
  - inverse
  - Inverses
  - inverses
  - Inverse Relation
  - inverse relation
  - Inverse Relations
  - inverse relations
type: definition
lean:
  - lean/MkLib/SetTheory/Definitions/Relations/RelationFrom.lean
  - lean/MkLib/SetTheory/Definitions/Relations/RelationDomain.lean
  - lean/MkLib/SetTheory/Definitions/Relations/RelationRange.lean
  - lean/MkLib/SetTheory/Definitions/Relations/RelationInverse.lean
  - lean/MkLib/SetTheory/Definitions/Relations/RelationImage.lean
drafted: true
ready: true
reviewed: false
published: false
update: 2026-12-11
---

## _Statement_

A class $R$ is a _relation_ if and only if there are classes $X$ and $Y$ such that $R$ is a subclass of the [[cartesian-product|Cartesian product]] of $X$ and $Y$; i.e.,
$$
\exists X\, \exists Y\,(R \subseteq X \times Y).
$$

For classes $X$, $Y$, and $R$, $R$ is a _relation between_ $X$ _and_ $Y$ if and only if $R \subseteq X \times Y$, and $R$ is a _relation on_ $X$ if and only if $R \subseteq X \times X$.

Let $R$ be a relation. The _domain_ of $R$ is [[axiom-schema-of-class-comprehension|defined]] by
$$
\Dom(R) := \Class{x : \exists y\,(\Tuple{x, y} \in R)}.
$$

The _range_ of $R$ is [[axiom-schema-of-class-comprehension|defined]] by
$$
\Ran(R) := \Class{y : \exists x\,(\Tuple{x, y} \in R)}.
$$

For a class $A$, the _image_ of $A$ under $R$ is [[axiom-schema-of-class-comprehension|defined]] by
$$
R[A] := \Class{y : \exists x\,(x \in A \land xRy)}.
$$

The _inverse relation_ $R^{-1}$ is the class of [[ordered-pair|ordered pairs]] $\Tuple{y, x}$ for which $xRy$; i.e., it is [[axiom-schema-of-class-comprehension|defined]] by
$$
R^{-1} := \Class{\Tuple{y, x} : xRy}.
$$

The _preimage_ of $A$ under $R$ is the image of $A$ under the inverse relation $R^{-1}$.

## _Convention_

For classes $x$, $y$, and $R$, write $xRy$ for $\Tuple{x, y} \in R$, where $\Tuple{x, y}$ is the [[ordered-pair|ordered pair]] of $x$ and $y$. In the same way, the ordering of the real numbers is written $x \le y$, and parallelism of lines in the plane is written $\ell \parallel m$.

## _Remark_

### On equality and membership

In exposition, equality and membership are often called relations as well. Strictly, equality is the class of ordered pairs $\Tuple{x, y}$ for which $x = y$, and membership is the class of ordered pairs $\Tuple{x, y}$ for which $x \in y$; i.e.,
$$
\Class{\Tuple{x, y} : x = y} \text{ and } \Class{\Tuple{x, y} : x \in y}.
$$
Where the context does not confuse the predicate with the class, the text treats them as the same relation.

### On the order of the classes

In “a relation between $X$ and $Y$”, the class named first is the first factor of $X \times Y$, and the two classes are not exchanged. A relation between $X$ and $Y$ need not be a relation between $Y$ and $X$, although the preposition is symmetric in ordinary English.
