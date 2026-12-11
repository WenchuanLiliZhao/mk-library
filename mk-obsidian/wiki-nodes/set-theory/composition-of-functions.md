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
update: 2026-12-11
---

## _Statement_

If $f$ is a [[function|function]] between $X$ and $Y$ whose domain is $X$ and $g$ is a function between $Y$ and $Z$ whose domain is $Y$, then the [[relation-composition|composition]] $g \circ f$ is a function between $X$ and $Z$ whose domain is $X$.

## _Proof_

That $g \circ f$ is a function between $X$ and $Z$ whose domain is $X$ has three parts. The part that uses the hypothesis that $f$ and $g$ are functions is that the [[relation-composition|composition]] $g \circ f$ is a [[function|function]]. The other two parts are that $g \circ f$ is a [[relation|relation]] between $X$ and $Z$, and that the domain of $g \circ f$ is $X$.

**Claim: The composition $g \circ f$ is a function.** Suppose $\Tuple{x, z} \in g \circ f$ and $\Tuple{x, z'} \in g \circ f$. By the definition of composition, there are sets $y$ and $y'$ such that $\Tuple{x, y} \in f$, $\Tuple{y, z} \in g$, $\Tuple{x, y'} \in f$, and $\Tuple{y', z'} \in g$. Since $f$ is a function, $y = y'$. Since $g$ is a function, $z = z'$. This step uses only that $f$ and $g$ are functions.

**Claim: The composition $g \circ f$ is a relation between $X$ and $Z$.** If $\Tuple{x, z} \in g \circ f$, then, by the definition of composition, $\Tuple{x, y} \in f$ and $\Tuple{y, z} \in g$ for some set $y$. Since $f$ is a relation between $X$ and $Y$, $\Tuple{x, y} \in X \times Y$, so $x \in X$ by the definition of the [[cartesian-product|Cartesian product]]. Since $g$ is a relation between $Y$ and $Z$, $\Tuple{y, z} \in Y \times Z$, so $z \in Z$ by the definition of the Cartesian product. Hence $\Tuple{x, z} \in X \times Z$.

**Claim: The domain of $g \circ f$ is $X$.** Suppose $x \in \Dom(g \circ f)$. Then $\Tuple{x, z} \in g \circ f$ for some $z$, so, by the definition of composition, $\Tuple{x, y} \in f$ for some set $y$, and $x \in X$ because $f$ is a relation between $X$ and $Y$. Suppose, conversely, that $x \in X$. Then $x$ is a set and $x \in \Dom(f)$, because $f$ is a function between $X$ and $Y$ whose domain is $X$. Since $f$ is a relation between $X$ and $Y$, $f(x) \in Y$, and therefore $f(x) \in \Dom(g)$, because $g$ is a function between $Y$ and $Z$ whose domain is $Y$. By the definition of composition, $(g \circ f)(x) = g(f(x))$, so $x \in \Dom(g \circ f)$. The classes $\Dom(g \circ f)$ and $X$ have the same members, and by the [[axiom-of-extensionality|axiom of extensionality]] they are equal.

Thus $g \circ f$ is a function between $X$ and $Z$ whose domain is $X$.
