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
update: 2026-12-08
---

## _Statement_

Let $f$ be a [[relation|relation]] from a class $X$ to a class $Y$. Then $f$ is a _function_ if and only if, for each set $x$, there is at most one set $y$ such that $xfy$. The relation $f$ is a _function from_ $X$ _to_ $Y$, written $f : X \to Y$, if and only if $f$ is a function and the domain of $f$ is $X$. If $f$ is a function and $x$ is an element of the domain of $f$, the _value_ of $f$ at $x$ is the unique set $y$ such that $xfy$, and one writes $y = f(x)$.

## _Convention_

For a function $f$ and an element $x$ of its domain, the assignment of $x$ to the value $f(x)$ is often written $x \mapsto f(x)$; the arrow reads that assignment and adds no assertion. Running text sometimes calls $f(x)$ the image of $x$ under $f$. This vault does not use that word for the value, because the image of a class $A$ under a relation $R$ is a class, written $R[A]$. A function is among the objects most often discussed in mathematics, and the names for it are too many to list. This vault keeps few of them, and it uses a name other than function only where that name makes a passage easier to read. A function is also called a _mapping_, as is customary in topology; the word reads the notion the statement has already laid down, and it adds no symbol and no assertion. For classes $X$ and $Y$, a function whose domain is the [[cartesian-product|Cartesian product]] $X \times Y$ is called an _operation_. For an operation $f$, every element $x$ of $X$, and every element $y$ of $Y$, the value of $f$ at $\Tuple{x, y}$ is written $x f y$, as in the writing $x + y$; i.e.,
$$
x f y = f(\Tuple{x, y}).
$$
A function from a class $X$ to $X$ is called a _transformation_ of $X$. Like mapping, the word reads the notion the statement has already laid down, and it adds no symbol and no assertion.
