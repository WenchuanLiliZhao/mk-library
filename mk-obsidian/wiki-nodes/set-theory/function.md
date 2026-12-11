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
drafted: true
ready: true
reviewed: false
published: false
update: 2026-12-11
---

## _Statement_

Let $X$ and $Y$ be classes, and let $f \subseteq X \times Y$ be a [[relation|relation]], where $X \times Y$ is the [[cartesian-product|Cartesian product]] of $X$ and $Y$. Then $f$ is a _function between_ $X$ _and_ $Y$ if and only if, for each set $x$, there is at most one set $y$ such that $xfy$. A relation is a _function_ if and only if there are classes $X$ and $Y$ such that it is a function between $X$ and $Y$.

If $f$ is a function and $x \in \Dom(f)$, the _value_ of $f$ at $x$ is the unique set $y$ such that $xfy$, and one writes $y = f(x)$.

## _Convention_

In general, we denote a function by a letter such as $f$, $g$, $h$, $\varphi$, or $\gamma$.

For classes $X$ and $Y$, a function between $X$ and $Y$ need not have domain $X$. When a claim requires that it does, the claim is written with the clause “whose domain is $X$”, as in a function between $X$ and $Y$ whose domain is $X$; the vault has no shorter name for this conjunction.

Let $f$ be a function, and let $x$ be an element of the domain of $f$. The value of $f$ at $x$ is written $f(x)$. In many cases we write $f(x)$ for that value, rather than $\Tuple{x, y} \in f$.

For a function $f$ and sets $x_1, \ldots, x_n$, if $\Tuple{x_1, \ldots, x_n}$ is an element of the domain of $f$, we often write $f(x_1, \ldots, x_n)$ for the value $f(\Tuple{x_1, \ldots, x_n})$.

This vault calls $f(x)$ the *value of $f$ at $x$*, rather than the image of $x$ under $f$. The word “image” is left for the [[relation|image]] of a class under a relation: for a relation $R$ and a class $A$, that image is the class $R[A]$.

The assignment of $x$ to the value $f(x)$ is often written $x \mapsto f(x)$. 

A function is also called a _mapping_, as is customary in topology.

For classes $X$ and $Y$, a function whose domain is the [[cartesian-product|Cartesian product]] $X \times Y$ is called an _operation_. In general, we denote an operation by a sign such as $*$, $+$, or $\cdot$. If $f$ is an operation and $*$ denotes it, then for every element $x$ of $X$ and every element $y$ of $Y$, the value of $f$ at $\Tuple{x, y}$ is written $x * y$; i.e.,
$$
x * y = f(x,y).
$$
The signs $+$ and $\cdot$ are read in the same way.

A function between a class $X$ and $X$ whose domain is $X$ is called a _transformation_ of $X$.

## _Remark_

### On the notation $f : X \to Y$

Many books write $f : X \to Y$, read “$f$ is a function from $X$ to $Y$”, and mean that $f$ is a function, that $f \subseteq X \times Y$, and that $\Dom(f) = X$. The same books call $R$ a relation from $X$ to $Y$ when only $R \subseteq X \times Y$ is meant. A proof that has shown a relation to be a function, and to be a relation from $X$ to $Y$, then passes in words to “a function from $X$ to $Y$” without having shown that its domain is $X$. This vault therefore writes neither the arrow nor “from … to”. A relation or a function stands between $X$ and $Y$, which asserts the inclusion alone, and the domain is stated in words wherever a claim requires it.
