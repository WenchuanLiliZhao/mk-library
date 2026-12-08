---
aliases:
  - Composition of Functions
  - composition of functions
  - Compositions of Functions
  - compositions of functions
  - Composition Is a Function
  - composition is a function
type: theorem
lean:
  - lean/MkLib/SetTheory/Theorems/RelationComposeIsFunction.lean
drafted: true
ready: true
reviewed: false
published: false
update: 2026-12-08
---

## _Statement_

If $f$ is a [[function|function from]] $X$ to $Y$ and $g$ is a function from $Y$ to $Z$, then the [[relation-composition|composition]] $g \circ f$ is a function from $X$ to $Z$.

## _Proof_

The composition $g \circ f$ is a [[relation|relation]] from $X$ to $Z$. If $\Tuple{x, z} \in g \circ f$, then, by the definition of [[relation-composition|composition]], $\Tuple{x, y} \in f$ and $\Tuple{y, z} \in g$ for some set $y$. Since $f$ is a [[relation|relation]] from $X$ to $Y$, $\Tuple{x, y} \in X \times Y$, so $x \in X$ by the definition of the [[cartesian-product|Cartesian product]]. Since $g$ is a [[relation|relation]] from $Y$ to $Z$, $\Tuple{y, z} \in Y \times Z$, so $z \in Z$ by the definition of the [[cartesian-product|Cartesian product]]. Hence $\Tuple{x, z} \in X \times Z$.

The composition $g \circ f$ is a function. Suppose $\Tuple{x, z} \in g \circ f$ and $\Tuple{x, z'} \in g \circ f$. By the definition of [[relation-composition|composition]], there are sets $y$ and $y'$ such that $\Tuple{x, y} \in f$, $\Tuple{y, z} \in g$, $\Tuple{x, y'} \in f$, and $\Tuple{y', z'} \in g$. Since $f$ is a [[function|function]], $y = y'$. Since $g$ is a [[function|function]], $z = z'$.

The [[relation|domain]] of $g \circ f$ is $X$. Suppose $x \in \Dom(g \circ f)$. Then $\Tuple{x, z} \in g \circ f$ for some $z$, so, by the definition of [[relation-composition|composition]], $\Tuple{x, y} \in f$ for some set $y$, and $x \in X$ because $f$ is a [[relation|relation]] from $X$ to $Y$. Suppose, conversely, that $x \in X$. Then $x$ is a set, and $x \in \Dom(f)$, because $f$ is a [[function|function from]] $X$ to $Y$. Since $f$ is a [[relation|relation]] from $X$ to $Y$, the [[function|value]] $f(x)$ lies in $Y$, and therefore $f(x) \in \Dom(g)$, because $g$ is a [[function|function from]] $Y$ to $Z$. By the definition of [[relation-composition|composition]] and of the value, the value of $g \circ f$ at $x$ is $g(f(x))$, so $x \in \Dom(g \circ f)$. The classes $\Dom(g \circ f)$ and $X$ have the same members, and by the [[axiom-of-extensionality|axiom of extensionality]] they are equal.

Thus $g \circ f$ is a [[function|function from]] $X$ to $Z$.
