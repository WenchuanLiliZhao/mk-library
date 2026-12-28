---
aliases:
  - Opening
  - opening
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
  - class-valued expression
  - class-valued expressions
  - Class-Valued Expression
  - Class-Valued Expressions
  - parameter
  - parameters
  - Parameter
  - Parameters
type: opening
lean:
  - lean/MkLib/Primitives.lean
  - lean/MkLib/IsElement.lean
  - lean/MkLib/MemImpliesIsElement.lean
status: reviewed
category: Opening
sub-category: Opening
update: 2026-12-22
---

## _Statement_

Morse–Kelley set theory (MK) is a theory in classical first-order logic with equality, and it is single-sorted: every variable ranges over one and the same domain. The formulas of its language are built from the atomic formulas $x \in Y$ and $x = Y$, where $x$ and $Y$ are variables, by the connectives $\lnot$, $\land$, $\lor$, $\implies$, and $\iff$ and by the quantifiers $\forall$ and $\exists$. A formula is a finite string of symbols. The logical axioms and rules are those of classical first-order logic with equality. In particular, every formula of the form $\phi \lor \lnot \phi$ is provable, and equal classes satisfy the same formulas: for every formula $\phi$ and all variables $x$ and $Y$,
$$
x = Y \implies \bigl(\phi(x) \iff \phi(Y)\bigr),
$$
where $\phi(x)$ and $\phi(Y)$ are obtained from $\phi$ by putting $x$ and $Y$, respectively, for the free occurrences of one and the same variable, with bound variables renamed so that neither is captured.

The axioms of MK are formulas of this language, and an axiom schema stands for the infinitely many axioms obtained from it by putting a formula of the language in place of its schematic letter.

The objects of the domain are called _classes_. Every object of which MK speaks is a class, and there are no objects of another kind, such as individuals or urelements.

The sole non-logical primitive of MK is the binary relation of _membership_, written $x \in Y$. Identity, written $x = Y$, is the equality of the underlying logic and is not a primitive of the theory; its connection with membership is stated by the [[set-theory/axiom-of-extensionality|axiom of extensionality]].

## _Convention_

#### The letters of variables

The use of uppercase letters for classes in general and of lowercase letters for their members is a convention of reading; it marks no second sort, and every variable ranges over all classes.

#### The reading of membership

The formula $x \in Y$ is read “$x$ is a member of $Y$” or “$x$ belongs to $Y$”.

#### Abbreviations

The words and formulas introduced below are abbreviations: each new formula is shorthand for a formula of the primitive language, and none of them adds a symbol to the language or an assertion to the theory. For any classes $x$ and $Y$, we write $x \notin Y$ for $\lnot(x \in Y)$.

#### Sets and proper classes

For any class $x$, we write $\IsElement(x)$ for
$$
\exists Y\,(x \in Y),
$$
and we say that $x$ is a _set_ if and only if $\IsElement(x)$, that is, if and only if $x$ is a member of some class. For any class $x$, we say that $x$ is a _proper class_ if and only if $\lnot \IsElement(x)$, that is,
$$
\lnot \exists Y\,(x \in Y).
$$

#### Subclasses and subsets

For any classes $X$ and $Y$, we write $X \subseteq Y$ for
$$
\forall z\,(z \in X \implies z \in Y),
$$
and we say that $X$ is a _subclass_ of $Y$, or that $Y$ is a _superclass_ of $X$. For any classes $X$ and $Y$, we write $X \subsetneq Y$ for
$$
\bigl(\forall z\,(z \in X \implies z \in Y)\bigr) \land X \ne Y,
$$
that is, for $X \subseteq Y \land X \ne Y$, and we say that $X$ is a _proper subclass_ of $Y$, or that $Y$ is a _proper superclass_ of $X$. When $X$ and $Y$ are sets and $X \subseteq Y$, we say that $X$ is a _subset_ of $Y$, or that $Y$ is a _superset_ of $X$. When $X$ and $Y$ are sets and $X \subsetneq Y$, we say that $X$ is a _proper subset_ of $Y$, or that $Y$ is a _proper superset_ of $X$. Subset and superset, together with proper subset and proper superset, name those two abbreviations in the case where both classes are sets.

#### Class-valued expressions

Let $\psi(x, X)$ be a formula in which the variables $x$ and $X$ may occur free, and let $E(X)$ denote a class for any class $X$. We say that $E(X)$ is a _class-valued expression_ for $\psi(x, X)$ when, for any classes $X$ and $u$,
$$
u \in E(X) \iff \bigl(\psi(u, X) \land \IsElement(u)\bigr).
$$
If $E(X)$ is a class-valued expression for some formula, we also say that $E(X)$ is a class-valued expression.

#### The parameters of a definition

The _parameters_ of a definition that names a class are the variables that occur free in its defining clause. For any choice of the parameters that meets the conditions of the definition, the definition names a class. A formula or a class-valued expression on which a definition depends is not a parameter, since it is not a variable of the language.

## _Declaration_

### A class that need not be a set

- Form: “For any class $X$”.
- Form: “For any classes $X$ and $Y$”.
- Form: “For any classes $X$, $Y$, and $Z$”.
- Form: “For every class $X$”.
- Form: “For some class $X$”.
- Form: “There is a class $X$”.
- Form: “There are classes $X$ and $Y$”.
- Form: “There is at most one class $X$”.
- Expansion: For any classes $X$, $Y$, and $Z$, each form puts no condition on the variables that it names, so that each of them ranges over all classes. The same holds when a lowercase letter is written, as the convention “The letters of variables” states.
- Applies when: The variables need not be sets.
- Does not include: No form of this entry puts in force that a variable is a set. A passage that requires a set writes a form of the entry “A set” or of the entry “Elements of a class”, or writes the condition in words.
- Not used: “For any $X$”; a form of this entry is written instead, or a form of the entry “A set” when $X$ must be a set.
- Not used: “For any $X$ and $Y$”; a form of this entry is written instead, or a form of the entry “A set” when $X$ and $Y$ must be sets.
- Not used: “There is an $X$”; a form of this entry is written instead, or a form of the entry “A set” when $X$ must be a set.
- Not used: “For any class $X$ and any class $Y$”; a form of this entry is written instead.

### Elements of a class

- Form: “For each $x \in X$”.
- Form: “For any $x \in X$”.
- Form: “For each $x, y \in X$”.
- Form: “For any $x, y \in X$”.
- Form: “For each $x, y, z \in X$”.
- Form: “For any $x, y, z \in X$”.
- Form: “For each $x \in X$ and each $y \in Y$”.
- Expansion: For any classes $X$ and $x$, each form that places $x$ in $X$ puts in force that $x \in X$, and hence that $x$ is a set. For any class $y$, each form that places $y$ in $X$, or in $Y$, puts in force that membership, and hence that $y$ is a set. For any class $z$, the forms that name $z$ put in force that $z \in X$, and hence that $z$ is a set. For any class $Y$, the form “For each $x \in X$ and each $y \in Y$” puts in force that $y \in Y$.
- Applies when: A class is already in force, and the variables range over the elements of that class.
- Not used: “for each element $x$ of $X$”; a form of this entry is written instead.
- Not used: “for each element $x$ of $X$ and each element $y$ of $X$”; a form of this entry is written instead.
- Not used: “for all elements $x$ and $y$ of $X$”; a form of this entry is written instead.
- Not used: “for every element $x$ of $X$ and every element $y$ of $Y$”; a form of this entry is written instead.

### A set

- Form: “For each set $x$”.
- Form: “For any set $x$”.
- Form: “For any sets $x$ and $y$”.
- Form: “For all sets $x$ and $y$”.
- Form: “For any sets $x$, $y$, and $z$”.
- Form: “For all sets $x$, $y$, and $z$”.
- Form: “There is a set $x$”.
- Form: “There are sets $x$ and $y$”.
- Form: “There is at most one set $x$”.
- Form: “For some set $x$”.
- Expansion: For any class $x$, each form that names $x$ puts in force that $x$ is a set, that is, $\IsElement(x)$. For any class $y$, each form that names $y$ puts in force that $y$ is a set, that is, $\IsElement(y)$. For any class $z$, each form that names $z$ puts in force that $z$ is a set, that is, $\IsElement(z)$.
- Applies when: The variables must be sets, and no class already in force is the class of which they are elements.
- Not used: “For each set $x$ and each set $y$”; a form of this entry is written instead.
- Not used: “For each set $x$, each set $y$, and each set $z$”; a form of this entry is written instead.
- Not used: “Let $x$ and $y$ be sets”; a form of this entry is written instead.
- Not used: “Let $x$, $y$, and $z$ be sets”; a form of this entry is written instead.
- Not used: “for every set $x$ and every set $y$”; a form of this entry is written instead.
- Not used: “For a set $x$”; a form of this entry is written instead.
- Not used: “for every set $x$”; a form of this entry is written instead.

### A variable bound by a binary formula

- Form: “Let $x * X$ be something”.
- Expansion: For any classes $x$ and $X$, where $x * X$ stands for a binary formula $\phi(x, X)$, the form puts in force $\phi(x, X)$ together with what “something” names. For example, for any classes $f$, $X$, and $Y$, the form “Let $f \subseteq X \times Y$ be a function” puts in force that $f \subseteq X \times Y$ and that $f$ is a [[set-theory/function|function]], where $X \times Y$ is the [[set-theory/cartesian-product|Cartesian product]] of $X$ and $Y$.
- Applies when: The classes $X$ and $Y$ need not be sets.

### A fragment of a binary abbreviation

- Form: “a noun $* Y$”.
- Form: “$X * Y$”.
- Expansion: For any classes $X$ and $Y$, where the abbreviation $X * Y$ stands for a binary formula $\phi(X, Y)$ and $Z$ is the class that the noun names, the form “a noun $* Y$” puts in force $\phi(Z, Y)$ and the form “$X * Y$” puts in force $\phi(X, Y)$. For example, for any class $Y$, “a class $\subseteq Y$” puts in force that the class is a subclass of $Y$, and for any classes $X$ and $Y$, “$X \subseteq Y$” puts in force that $X$ is a subclass of $Y$.
- Applies when: The classes $X$ and $Y$ need not be sets.
- Does not include: Neither form, by itself, puts in force that the class it constrains is a set. A passage that requires a set writes a form of the entry “A set”, or writes the condition in words.

## _Remark_

### On declarations

Every object of the theory is a class, so the word “class” in a declaration adds no condition, and “for any class $X$” says only that $X$ is arbitrary. The word is written all the same. A variable introduced by its letter alone would leave the reader to guess whether it must be a set, and a word “set” that had been left out by mistake could not be told from one that was not needed. Every declaration therefore says what it declares. When the variables are elements of a class already in force, the declaration places them in that class, as in “for each $x, y \in X$”. When they must be sets and no such class is in force, the declaration writes the word “set”, as in “for each set $x$” or “for any sets $x$ and $y$”. In every other case it writes the word “class”. Several variables of one kind are declared together after one plural noun, as in “for any classes $X$ and $Y$”.

### On the word class

Intuitively, a class is a collection of objects. The theory, however, does not define the word; it speaks of classes and of nothing else.

### On the members of a class

Every member of a class is a set:
$$
\forall x\,\forall Y\,\bigl(x \in Y \implies \IsElement(x)\bigr).
$$
Indeed, if $x \in Y$, then $Y$ itself witnesses the existential formula that $\IsElement(x)$ abbreviates.

### On the Lean modules

The Lean modules of this note postulate the domain of classes as a type and membership as a relation on it; identity is the equality of Lean, and the abbreviations of this note are definitions that Lean unfolds, so they add nothing to what is assumed. The logic of Lean is classical, by its axiom of choice. A formula of MK whose free variables are among $v_0, \ldots, v_n$ is rendered in Lean as a property of $n + 1$ classes. Such a property need not be expressible by a formula of the language, and an axiom schema of MK therefore becomes, in Lean, a single axiom about all properties. That axiom asserts more than the schema, and every instance of the schema follows from it. A class-valued expression is rendered in Lean as a parameter that assigns a class to each class. Such a parameter need not arise from a formula of the language, so a definition that takes one asserts more than the class-valued expressions of the language, and every such expression is an instance of it.

Lean also records the claim that every member of a class is a set as a postulate, although the claim follows from the abbreviation of a set. The postulate is therefore redundant: it adds nothing to what the remaining assumptions prove.
