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
update: 2026-12-27
---

## _Statement_

A class $R$ is a _relation_ if and only if there are classes $X$ and $Y$ such that $R$ is a subclass of the [[cartesian-product|Cartesian product]] $X \times Y$; i.e.,
$$
\exists X\, \exists Y\,(R \subseteq X \times Y).
$$

Let $R$ be a relation. The _domain_ of $R$ is [[axiom-schema-of-class-comprehension|defined]] by
$$
\Dom(R) := \Class{x : \exists y\,(\IsElement(y) \land \Tuple{x, y} \in R)}.
$$

The _range_ of $R$ is [[axiom-schema-of-class-comprehension|defined]] by
$$
\Ran(R) := \Class{y : \exists x\,(\IsElement(x) \land \Tuple{x, y} \in R)}.
$$

For any class $A$, the _image_ of $A$ under $R$ is [[axiom-schema-of-class-comprehension|defined]] by
$$
R[A] := \Class{y : \exists x\,(x \in A \land xRy)}.
$$

The _inverse relation_ $R^{-1}$ is the class of [[ordered-pair|ordered pairs]] $\Tuple{y, x}$ of sets $y$ and $x$ for which $xRy$; i.e., it is [[axiom-schema-of-class-comprehension|defined]] by
$$
R^{-1} := \Class{\Tuple{y, x} : xRy}.
$$

For any class $S$, the _restriction_ of $R$ to $S$ is the class of ordered pairs $\Tuple{x, y}$ of sets $x$ and $y$ for which $xRy$ and $x \in S$; i.e., it is [[axiom-schema-of-class-comprehension|defined]] by
$$
R \restriction_S := \Class{\Tuple{x, y} : xRy \land x \in S}.
$$

## _Convention_

#### The notation $xRy$

For any sets $x$ and $y$, and a relation $R$, write $xRy$ for $\Tuple{x, y} \in R$, where $\Tuple{x, y}$ is the [[ordered-pair|ordered pair]] of $x$ and $y$. In the same way, the ordering of the real numbers is written $x \le y$, and parallelism of lines in the plane is written $\ell \parallel m$.

To avoid introducing too many terms, we do not use the readings “related”, “is related by”, and “are related”. We state the condition directly, as in “for all sets $x$ and $y$, $xRy$”.

#### Relations on a class

For any class $X$, a relation $\subseteq X \times X$ is called a _relation on_ $X$.

#### The preimage

For a relation $R$ and any class $A$, the image $R^{-1}[A]$ of $A$ under the inverse relation $R^{-1}$ is called the _preimage_ of $A$ under $R$.

## _Declaration_

### A relation contained in a Cartesian product

- Form: “Let $R \subseteq X \times Y$ be a relation”.
- Form: “If $R \subseteq X \times Y$ is a relation”.
- Form: “$R$ is a relation $\subseteq X \times Y$”.
- Expansion: For any classes $R$, $X$, and $Y$, each form puts in force that $R$ is a relation and that $R \subseteq X \times Y$, where $X \times Y$ is the Cartesian product of $X$ and $Y$. Where a note links the definition of a relation, a passage that uses one of these forms need not also read $X \times Y$ as the Cartesian product, and need not link that note.
- Applies when: The classes $X$ and $Y$ need not be sets.
- Does not include: For a relation $R \subseteq X \times Y$, the conditions $\Dom(R) = X$ and $\Ran(R) = Y$ are not required. A passage that requires either of them writes it.
- Not used: “$R$ is a relation between $X$ and $Y$”; a form of this entry is written instead.
- Not used: “$R$ is a relation from $X$ to $Y$”; a form of this entry is written instead. The reason is given in the remark “On between and from”.

## _Verification_

The definitions of the domain, the range, and the inverse relation have the parameter $R$, the definition of the image $R[A]$ has the parameters $R$ and $A$, and the definition of the restriction $R \restriction_S$ has the parameters $R$ and $S$. For each of these definitions in turn, we verify that, if $R$ is a relation, then, for any classes $A$ and $S$, the class it names exists, and we then determine its members.

For any class $R$, by the [[axiom-schema-of-class-comprehension|axiom schema of class-comprehension]], there exists a class $Z$ such that, for any class $x$, $x \in Z$ if and only if $x$ is a set and
$$
\exists y\,\bigl(\IsElement(x) \land \IsElement(y) \land \Tuple{x, y} \in R\bigr).
$$
If $R$ is a relation, the domain $\Dom(R)$ is such a $Z$. Since the displayed condition implies that $x$ is a set, the condition that $x$ is a set already follows from it; thus, for any class $x$, $x \in \Dom(R)$ if and only if the displayed condition holds of $x$.

For any class $R$, by the [[axiom-schema-of-class-comprehension|axiom schema of class-comprehension]], there exists a class $Z$ such that, for any class $y$, $y \in Z$ if and only if $y$ is a set and
$$
\exists x\,\bigl(\IsElement(x) \land \IsElement(y) \land \Tuple{x, y} \in R\bigr).
$$
If $R$ is a relation, the range $\Ran(R)$ is such a $Z$. Since the displayed condition implies that $y$ is a set, the condition that $y$ is a set already follows from it; thus, for any class $y$, $y \in \Ran(R)$ if and only if the displayed condition holds of $y$.

For any class $R$, by the [[axiom-schema-of-class-comprehension|axiom schema of class-comprehension]], there exists a class $Z$ such that, for any class $p$, $p \in Z$ if and only if $p$ is a set and there are sets $x$ and $y$ such that $p = \Tuple{y, x}$ and $\Tuple{x, y} \in R$. For any classes $X$ and $Y$, if $R \subseteq X \times Y$ is a relation, the inverse relation $R^{-1}$ is such a $Z$. Since an [[ordered-pair-is-a-set|ordered pair is a set]], the condition that $p$ is a set already follows from the existence of such sets $x$ and $y$; thus, for any class $p$,
$$
p \in R^{-1} \iff \exists x\,\exists y\,\bigl(\IsElement(x) \land \IsElement(y) \land p = \Tuple{y, x} \land \Tuple{x, y} \in R\bigr).
$$

For any classes $R$ and $A$, by the [[axiom-schema-of-class-comprehension|axiom schema of class-comprehension]], there exists a class $Z$ such that, for any class $y$, $y \in Z$ if and only if $y$ is a set and
$$
\exists x\,\bigl(\IsElement(x) \land \IsElement(y) \land x \in A \land \Tuple{x, y} \in R\bigr).
$$
For any classes $X$ and $Y$, if $R \subseteq X \times Y$ is a relation, the image $R[A]$ is such a $Z$. Since the displayed condition implies that $y$ is a set, the condition that $y$ is a set already follows from it; thus, for any class $y$, $y \in R[A]$ if and only if the displayed condition holds of $y$.

For any classes $R$ and $S$, by the [[axiom-schema-of-class-comprehension|axiom schema of class-comprehension]], there exists a class $Z$ such that, for any class $p$, $p \in Z$ if and only if $p$ is a set and there are sets $x$ and $y$ such that $p = \Tuple{x, y}$, $\Tuple{x, y} \in R$, and $x \in S$. If $R$ is a relation, the restriction $R \restriction_S$ is such a $Z$. For any sets $x$ and $y$, if $\Tuple{x, y} \in R \restriction_S$, then there are sets $x'$ and $y'$ such that $\Tuple{x, y} = \Tuple{x', y'}$, $\Tuple{x', y'} \in R$, and $x' \in S$, and the [[ordered-pair-characterization|ordered pair characterization]] gives $x = x'$ and $y = y'$, so $\Tuple{x, y} \in R$ and $x \in S$. If instead $\Tuple{x, y} \in R$ and $x \in S$, then $x$ and $y$ are such sets for $p = \Tuple{x, y}$, and since an [[ordered-pair-is-a-set|ordered pair is a set]], $\Tuple{x, y}$ is a set, so $\Tuple{x, y} \in R \restriction_S$. Thus, for any sets $x$ and $y$,
$$
\Tuple{x, y} \in R \restriction_S \iff \bigl(\Tuple{x, y} \in R \land x \in S\bigr).
$$

## _Remark_

### On between and from

The forms “Let $R \subseteq X \times Y$ be a relation” and “If $R \subseteq X \times Y$ is a relation” say both that $R \subseteq X \times Y$ and that $R$ is a relation. For any classes $R$, $X$, and $Y$, if $R \subseteq X \times Y$, then $R$ is a relation, by the statement of this node, so the wording repeats a consequence of the subclass. It is kept because that is the ordinary way of introducing such a relation. Where the prose leans on natural language, this library writes “$R$ is a relation $\subseteq X \times Y$”. It does not write “$R$ is a relation between $X$ and $Y$”, and it does not write “$R$ is a relation from $X$ to $Y$”. For any classes $X$ and $Y$, the class written first in the Cartesian product $X \times Y$ is its first factor. A reading by “from … to” is declined for the reason given in [[function|Function]], under the remark on the arrow notation: for any classes $R$, $X$, and $Y$, that reading is taken to put in force that the domain of $R$ is $X$, which $R \subseteq X \times Y$ does not give.

### On equality and membership

In exposition, equality and membership are often called relations as well. Intuitively, equality is pictured as the class of ordered pairs $\Tuple{x, y}$ of sets $x$ and $y$ for which $x = y$, and membership as the class of ordered pairs $\Tuple{x, y}$ of sets $x$ and $y$ for which $x \in y$; i.e.,
$$
\Class{\Tuple{x, y} : x = y} \text{ and } \Class{\Tuple{x, y} : x \in y}.
$$
In that picture, where the context does not confuse the predicate with the class, the text treats them as the same relation.

