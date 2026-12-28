---
aliases:
  - Function
  - function
  - Functions
  - functions
  - Mapping
  - mapping
  - Mappings
  - mappings
  - Operation
  - operation
  - Operations
  - operations
  - Transformation
  - transformation
  - Transformations
  - transformations
  - Value
  - value
  - Values
  - values
type: definition
lean:
  - lean/MkLib/SetTheory/Definitions/Functions/Function.lean
  - lean/MkLib/SetTheory/Definitions/Functions/FunctionFrom.lean
  - lean/MkLib/SetTheory/Definitions/Functions/FunctionValue.lean
status: reviewed
category: Set Theory
sub-category: Functions
update: 2026-12-22
---

## _Statement_

A class $f$ is a _function_ if and only if $f$ is a [[relation|relation]] and, for each set $x$, there is at most one set $y$ such that $xfy$.

If $f$ is a function and $x \in \Dom(f)$, the _value_ of $f$ at $x$, denoted by $f(x)$, is the unique set $y$ such that $xfy$.

## _Convention_

#### The value notation

If $x$, $y$, $x_0$, $\ldots$, $x_n$ are sets:

- We write $y = f(x)$ for the value of $f$ at $x$, rather than $\Tuple{x, y} \in f$, unless the latter notation brings out some particular contrast or comparison.
- We write $y = f(x_1, \ldots, x_n)$ for the value of $f$ at $x_1, \ldots, x_n$, rather than $y = f(\Tuple{x_1, \ldots, x_n})$ or $\Tuple{x_1, \ldots, x_n, y} \in f$, unless the latter notations bring out some particular contrast or comparison.

In this library, we call $f(x)$ the _value of $f$ at $x$_, rather than the image of $x$ under $f$. The word “image” is left for the [[relation|image]] of a class under a relation: for a relation $R$ and any class $A$, that image is the class $R[A]$.

#### Other names

A function is also called a _mapping_, as is customary in topology.

For any classes $X$ and $Y$, a function whose domain is the [[cartesian-product|Cartesian product]] $X \times Y$ is called an _operation_. In general, we denote an operation by a sign such as $*$, $+$, or $\cdot$. If $f$ is an operation and $*$ denotes it, then for each $x \in X$ and each $y \in Y$, the value of $f$ at $\Tuple{x, y}$ is written $x * y$; i.e.,
$$
x * y = f(x,y).
$$
The signs $+$ and $\cdot$ are read in the same way.

For any class $X$, a function $\subseteq X \times X$ whose domain is $X$ is called a _transformation_ of $X$.

## _Declaration_

### A function contained in a Cartesian product

- Form: “Let $f \subseteq X \times Y$ be a function”.
- Form: “$f$ is a function $\subseteq X \times Y$”.
- Form: “Let $f \subseteq X \times Y$ and $g \subseteq Y \times Z$ be functions”.
- Expansion: For any classes $f$, $X$, and $Y$, each form puts in force that $f$ is a function and $f \subseteq X \times Y$, where $X \times Y$ is the Cartesian product of $X$ and $Y$. For any classes $g$, $Y$, and $Z$, the form “Let $f \subseteq X \times Y$ and $g \subseteq Y \times Z$ be functions” puts in force that $g$ is a function and $g \subseteq Y \times Z$. Where a note links the definition of a function, a passage that uses one of these forms need not also read the product as the Cartesian product, and need not link that note.
- Does not include: For any classes $f$, $X$, and $Y$, these forms do not put in force that the domain of $f$ is $X$. A passage that requires it writes a form of the entry “A function contained in a Cartesian product whose domain is the first factor”.
- Not used: “$f$ is a function between $X$ and $Y$”; the form “$f$ is a function $\subseteq X \times Y$” is written instead.
- Not used: “$f$ is a relation from $X$ to $Y$”; a form of the entry “A relation contained in a Cartesian product” is written instead. The reason is given in the remark “On the arrow notation”.

### A function contained in a Cartesian product whose domain is the first factor

- Form: “Let $f \subseteq X \times Y$ be a function whose domain is $X$”.
- Form: “$f$ is a function $\subseteq X \times Y$ with $\Dom(f) = X$”.
- Form: “a function $\subseteq X \times Y$ whose domain is $X$”.
- Expansion: For any classes $f$, $X$, and $Y$, the forms “Let $f \subseteq X \times Y$ be a function whose domain is $X$” and “$f$ is a function $\subseteq X \times Y$ with $\Dom(f) = X$” put in force that $f$ is a function and $f \subseteq X \times Y$, where $X \times Y$ is the Cartesian product of $X$ and $Y$, and that the domain of $f$ is $X$. For any classes $X$ and $Y$, the form “a function $\subseteq X \times Y$ whose domain is $X$” puts in force that the class is a function and a subclass of the Cartesian product $X \times Y$, and that the domain of the class is $X$. Where a note links the definition of a function, a passage that uses one of these forms need not also read the product as the Cartesian product, and need not link that note.
- Not used: “$f : X \to Y$”; a form of this entry is written instead. The reason is given in the remark “On the arrow notation”.
- Not used: “$f$ is a function from $X$ to $Y$”; a form of this entry is written instead.
- Not used: “a function between $X$ and $Y$ whose domain is $X$”; a form of this entry is written instead.
- Not used: “from … to”; a form of this entry is written instead.

## _Verification_

The definition of the value has the parameters $f$ and $x$. We verify that, if $f$ is a function and $x \in \Dom(f)$, the class it names exists, and we then show that it is the only such class.

If $f$ is a function and $x \in \Dom(f)$, then by the membership law of the [[relation|domain]], $x \in \Dom(f)$ if and only if $x$ is a set and there is a set $y$ such that $\Tuple{x, y} \in f$. Hence there is a set $y$ such that $\Tuple{x, y} \in f$. The value of $f$ at $x$, denoted by $f(x)$, is such a $y$; i.e., $f(x)$ is a set and $\Tuple{x, f(x)} \in f$. There is at most one such $y$. If $y$ is a set and $\Tuple{x, y} \in f$, then both $\Tuple{x, y}$ and $\Tuple{x, f(x)}$ belong to $f$. By the defining property of a function, for each set $x$ there is at most one set $y$ such that $\Tuple{x, y} \in f$, and therefore $f(x) = y$.

## _Remark_

### On the arrow notation

For any classes $f$, $X$, and $Y$, many books write $f : X \to Y$, read “$f$ is a function from $X$ to $Y$”, and mean that $f$ is a subclass of the Cartesian product $X \times Y$ and that the domain of $f$ is $X$. This library does not use that notation, and it does not write “$f$ is a function between $X$ and $Y$” or “$f$ is a relation from $X$ to $Y$”. Where the prose leans on natural language, it writes “$f$ is a function $\subseteq X \times Y$”. For any classes $f$, $X$, and $Y$, the condition that $f$ is a subclass of the Cartesian product $X \times Y$ does not put in force that the domain of $f$ is $X$. A passage that has shown only that condition, and that then calls $f$ a function from $X$ to $Y$, or a relation from $X$ to $Y$, treats the domain of $f$ as equal to $X$ when that equality has not been put in force. This library therefore writes neither the arrow notation nor “from … to”. It has no shorter name for that conjunction, and it states the domain only by a form that says so.

