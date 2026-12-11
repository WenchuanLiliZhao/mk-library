---
aliases:
  - Function
  - function
  - Functions
  - functions
  - Function from
  - function from
  - Functions from
  - functions from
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
  - Function Value
  - function value
  - Function Values
  - function values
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
reviewed: true
published: true
update: 2026-12-10
---

## _Statement_

Let $f$ be a [[relation|relation]] from a class $X$ to a class $Y$. Then $f$ is a _function_ if and only if, for each set $x$, there is at most one set $y$ such that $xfy$. The relation $f$ is a _function from_ $X$ _to_ $Y$, written $f : X \to Y$, if and only if $f$ is a function and the domain of $f$ is $X$. If $f$ is a function and $x$ is an element of the domain of $f$, the _value_ of $f$ at $x$ is the unique set $y$ such that $xfy$, and one writes $y = f(x)$.

## _Convention_

In general, we denote a function by a letter such as $f$, $g$, $h$, $\varphi$, or $\gamma$.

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

A function from a class $X$ to $X$ is called a _transformation_ of $X$.