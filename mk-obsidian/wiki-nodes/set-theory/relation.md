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
  - Restriction
  - restriction
  - Restrictions
  - restrictions
type: definition
lean:
  - lean/MkLib/SetTheory/Definitions/Relations/RelationFrom.lean
  - lean/MkLib/SetTheory/Definitions/Relations/RelationDomain.lean
  - lean/MkLib/SetTheory/Definitions/Relations/RelationRange.lean
  - lean/MkLib/SetTheory/Definitions/Relations/RelationInverse.lean
  - lean/MkLib/SetTheory/Definitions/Relations/RelationImage.lean
  - lean/MkLib/SetTheory/Definitions/Relations/RelationRestrictionToSubclass.lean
status: reviewed
category: Set Theory
sub-category: Relations and Functions
update: 2026-12-18
---

## _Statement_

A class $R$ is a _relation_ if and only if there are $X$ and $Y$ such that $R$ is a subclass of the [[cartesian-product|Cartesian product]] $X \times Y$; i.e.,
$$
\exists X\, \exists Y\,(R \subseteq X \times Y).
$$

Let $R$ be a relation. The _domain_ of $R$ is [[axiom-schema-of-class-comprehension|defined]] by
$$
\Dom(R) := \Class{x : \exists y\,(\Tuple{x, y} \in R)}.
$$

The _range_ of $R$ is [[axiom-schema-of-class-comprehension|defined]] by
$$
\Ran(R) := \Class{y : \exists x\,(\Tuple{x, y} \in R)}.
$$

For any $A$, the _image_ of $A$ under $R$ is [[axiom-schema-of-class-comprehension|defined]] by
$$
R[A] := \Class{y : \exists x\,(x \in A \land xRy)}.
$$

The _inverse relation_ $R^{-1}$ is the class of [[ordered-pair|ordered pairs]] $\Tuple{y, x}$ for which $xRy$; i.e., it is [[axiom-schema-of-class-comprehension|defined]] by
$$
R^{-1} := \Class{\Tuple{y, x} : xRy}.
$$

For any $S$, the _restriction_ of $R$ to $S$ is the class of ordered pairs $\Tuple{x, y}$ for which $xRy$ and $x \in S$; i.e., it is [[axiom-schema-of-class-comprehension|defined]] by
$$
R \restriction_S := \Class{\Tuple{x, y} : xRy \land x \in S}.
$$

## _Convention_

#### The notation $xRy$

For each $x$ and $y$, and a relation $R$, write $xRy$ for $\Tuple{x, y} \in R$, where $\Tuple{x, y}$ is the [[ordered-pair|ordered pair]] of $x$ and $y$. In the same way, the ordering of the real numbers is written $x \le y$, and parallelism of lines in the plane is written $\ell \parallel m$.

To avoid introducing too many terms, we do not use the readings “related”, “is related by”, and “are related”. We state the condition directly, as in “for each $x$ and $y$, $xRy$”.

#### Relations on a class

For any $X$, a relation $\subseteq X \times X$ is called a _relation on_ $X$.

#### The preimage

For a relation $R$ and any $A$, the image $R^{-1}[A]$ of $A$ under the inverse relation $R^{-1}$ is called the _preimage_ of $A$ under $R$.

## _Declaration_

### A relation contained in a Cartesian product

- Form: “Let $R \subseteq X \times Y$ be a relation”.
- Form: “If $R \subseteq X \times Y$ is a relation”.
- Form: “$R$ is a relation $\subseteq X \times Y$”.
- Expansion: For any $R$, $X$, and $Y$, each form puts in force that $R$ is a relation and that $R \subseteq X \times Y$, where $X \times Y$ is the Cartesian product of $X$ and $Y$. Where a note links the definition of a relation, a passage that uses one of these forms need not also read $X \times Y$ as the Cartesian product, and need not link that note.
- Applies when: The classes $X$ and $Y$ need not be sets.
- Does not include: For a relation $R \subseteq X \times Y$, the conditions $\Dom(R) = X$ and $\Ran(R) = Y$ are not required. A passage that requires either of them writes it.
- Not used: “$R$ is a relation between $X$ and $Y$”; a form of this entry is written instead.
- Not used: “$R$ is a relation from $X$ to $Y$”; a form of this entry is written instead. The reason is given in the remark “On between and from”.

## _Remark_

### On between and from

The forms “Let $R \subseteq X \times Y$ be a relation” and “If $R \subseteq X \times Y$ is a relation” say both that $R \subseteq X \times Y$ and that $R$ is a relation. For any $R$, $X$, and $Y$, if $R \subseteq X \times Y$, then $R$ is a relation, by the statement of this node, so the wording repeats a consequence of the subclass. It is kept because that is the ordinary way of introducing such a relation. Where the prose leans on natural language, this library writes “$R$ is a relation $\subseteq X \times Y$”. It does not write “$R$ is a relation between $X$ and $Y$”, and it does not write “$R$ is a relation from $X$ to $Y$”. For any $X$ and $Y$, the class written first in the Cartesian product $X \times Y$ is its first factor. A reading by “from … to” is declined for the reason given in [[function|Function]], under the remark on the arrow notation: for any $R$, $X$, and $Y$, that reading is taken to put in force that the domain of $R$ is $X$, which $R \subseteq X \times Y$ does not give.

### On equality and membership

In exposition, equality and membership are often called relations as well. Intuitively, equality is pictured as the class of ordered pairs $\Tuple{x, y}$ for which $x = y$, and membership as the class of ordered pairs $\Tuple{x, y}$ for which $x \in y$; i.e.,
$$
\Class{\Tuple{x, y} : x = y} \text{ and } \Class{\Tuple{x, y} : x \in y}.
$$
In that picture, where the context does not confuse the predicate with the class, the text treats them as the same relation.

