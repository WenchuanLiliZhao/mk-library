---
aliases:
  - Classes and Sets
  - class
  - classes
  - Class
  - Classes
  - member
  - members
  - Member
  - Members
  - membership
  - Membership
  - belongs to
  - belong to
  - set
  - sets
  - Set
  - Sets
  - proper class
  - proper classes
  - Proper Class
  - Proper Classes
  - subclass
  - subclasses
  - Subclass
  - Subclasses
  - superclass
  - superclasses
  - Superclass
  - Superclasses
  - proper subclass
  - proper subclasses
  - Proper Subclass
  - Proper Subclasses
  - proper superclass
  - proper superclasses
  - Proper Superclass
  - Proper Superclasses
  - subset
  - subsets
  - Subset
  - Subsets
  - superset
  - supersets
  - Superset
  - Supersets
  - proper subset
  - proper subsets
  - Proper Subset
  - Proper Subsets
  - proper superset
  - proper supersets
  - Proper Superset
  - Proper Supersets
type: opening
lean:
  - lean/MkLib/Primitives.lean
  - lean/MkLib/IsElement.lean
  - lean/MkLib/MemImpliesIsElement.lean
drafted: true
ready: true
reviewed: false
published: false
update: 2026-12-08
---

Morse–Kelley set theory (MK) is a theory in classical first-order logic with equality, and it is single-sorted: every variable ranges over one and the same domain. The formulas of its language are built from the atomic formulas $x \in Y$ and $x = Y$, where $x$ and $Y$ are variables, by the connectives $\lnot$, $\land$, $\lor$, $\implies$, and $\iff$ and by the quantifiers $\forall$ and $\exists$. A formula is a finite string of symbols. The logical axioms and rules are those of classical first-order logic with equality. In particular, every formula of the form $\phi \lor \lnot \phi$ is provable, and equal classes satisfy the same formulas: for every formula $\phi$ and all variables $x$ and $Y$,
$$
x = Y \implies \bigl(\phi(x) \iff \phi(Y)\bigr),
$$
where $\phi(x)$ and $\phi(Y)$ are obtained from $\phi$ by putting $x$ and $Y$, respectively, for the free occurrences of one and the same variable, with bound variables renamed so that neither is captured.

The axioms of MK are formulas of this language, and an axiom schema stands for the infinitely many axioms obtained from it by putting a formula of the language in place of its schematic letter.

The objects of the domain are called _classes_. Intuitively, a class is a collection of objects. The theory, however, does not define the word: every object of which MK speaks is a class, and there are no objects of another kind, such as individuals or urelements. The use of uppercase letters for classes in general and of lowercase letters for their members is a convention of reading; it marks no second sort, and every variable ranges over all classes.

The sole non-logical primitive of MK is the binary relation of _membership_, written $x \in Y$ and read “$x$ is a member of $Y$” or “$x$ belongs to $Y$”. Identity, written $x = Y$, is the equality of the underlying logic and is not a primitive of the theory; its connection with membership is stated by the [[wiki-nodes/set-theory/axiom-of-extensionality|axiom of extensionality]].

The words and formulas introduced below are abbreviations: each new formula is shorthand for a formula of the primitive language, and none of them adds a symbol to the language or an assertion to the theory. For classes $x$ and $Y$, we write $x \notin Y$ for $\lnot(x \in Y)$.

For every class $x$, we write $\IsElement(x)$ for
$$
\exists Y\,(x \in Y),
$$
and we say that $x$ is a _set_ if and only if $\IsElement(x)$, that is, if and only if $x$ is a member of some class. For every class $x$, we say that $x$ is a _proper class_ if and only if $\lnot \IsElement(x)$, that is,
$$
\lnot \exists Y\,(x \in Y).
$$
Every member of a class is a set:
$$
\forall x\,\forall Y\,\bigl(x \in Y \implies \IsElement(x)\bigr).
$$
Indeed, if $x \in Y$, then $Y$ itself witnesses the existential formula that $\IsElement(x)$ abbreviates.

For classes $X$ and $Y$, we write $X \subseteq Y$ for
$$
\forall z\,(z \in X \implies z \in Y),
$$
and we say that $X$ is a _subclass_ of $Y$, or that $Y$ is a _superclass_ of $X$. For classes $X$ and $Y$, we write $X \subsetneq Y$ for
$$
\bigl(\forall z\,(z \in X \implies z \in Y)\bigr) \land X \ne Y,
$$
that is, for $X \subseteq Y \land X \ne Y$, and we say that $X$ is a _proper subclass_ of $Y$, or that $Y$ is a _proper superclass_ of $X$. When $X$ and $Y$ are sets and $X \subseteq Y$, we say that $X$ is a _subset_ of $Y$, or that $Y$ is a _superset_ of $X$. When $X$ and $Y$ are sets and $X \subsetneq Y$, we say that $X$ is a _proper subset_ of $Y$, or that $Y$ is a _proper superset_ of $X$. Subset and superset, together with proper subset and proper superset, name those two abbreviations in the case where both classes are sets.

The Lean modules of this note postulate the domain of classes as a type and membership as a relation on it; identity is the equality of Lean, and the abbreviations of this note are definitions that Lean unfolds, so they add nothing to what is assumed. The logic of Lean is classical, by its axiom of choice. A formula of MK whose free variables are among $v_0, \ldots, v_n$ is rendered in Lean as a property of $n + 1$ classes. Such a property need not be expressible by a formula of the language, and an axiom schema of MK therefore becomes, in Lean, a single axiom about all properties. That axiom asserts more than the schema, and every instance of the schema follows from it.

Lean also records the claim that every member of a class is a set as a postulate, although the claim follows from the abbreviation of a set. The postulate is therefore redundant: it adds nothing to what the remaining assumptions prove.
