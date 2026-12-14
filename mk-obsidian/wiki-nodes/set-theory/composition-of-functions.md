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
update: 2026-12-13
---

## _Statement_

Let $f \subseteq X \times Y$ be a [[function|function]] whose [[relation|domain]] is $X$, and let $g \subseteq Y \times Z$ be a function whose domain is $Y$, where $X \times Y$ is the [[cartesian-product|Cartesian product]] of $X$ and $Y$. Then the [[relation-composition|composition]] $f \circ g$ is a function $\subseteq X \times Z$ whose domain is $X$.

## _Proof_

**Claim: The composition $f \circ g$ is a relation $\subseteq X \times Z$.** Let $p$ be a member of $f \circ g$. By the definition of [[relation-composition|composition]], there are sets $x$, $y$, and $z$ such that $p$ is the [[ordered-pair|ordered pair]] $\Tuple{x, z}$, $xfy$, and $ygz$. By the notation $xRy$ of a [[relation|relation]], $\Tuple{x, y} \in f$ and $\Tuple{y, z} \in g$. Since $f \subseteq X \times Y$ and $\Tuple{x, y} \in f$, $\Tuple{x, y} \in X \times Y$. By the definition of the [[cartesian-product|Cartesian product]], $x \in X$. Since $g \subseteq Y \times Z$ and $\Tuple{y, z} \in g$, $\Tuple{y, z} \in Y \times Z$, and $z \in Z$ by the definition of the [[cartesian-product|Cartesian product]]. Thus $\Tuple{x, z} \in X \times Z$ by the definition of the [[cartesian-product|Cartesian product]]. Hence $f \circ g \subseteq X \times Z$, and by the definition of a [[relation|relation]] $\subseteq X \times Z$, $f \circ g$ is a relation $\subseteq X \times Z$.

**Claim: The composition $f \circ g$ is a function.** By the preceding claim, $f \circ g$ is a relation $\subseteq X \times Z$, so it is a relation by the definition of a [[relation|relation]]. Let $x$, $z$, and $z'$ be sets, and suppose $x(f \circ g)z$ and $x(f \circ g)z'$. By the definition of [[relation-composition|composition]], there are sets $y$ and $y'$ such that $xfy$, $ygz$, $xfy'$, and $y'gz'$. By the definition of a [[function|function]], $y = y'$, and since $g$ is a function, $z = z'$. Thus, for each set $x$, there is at most one set $z$ such that $x(f \circ g)z$.

**Claim: $\Dom(f \circ g) = X$.** For any $x$, suppose $x \in \Dom(f \circ g)$. Then $x$ is a set, since $x$ belongs to a class. By the definition of the [[relation|domain]], $\Tuple{x, z} \in f \circ g$ for some set $z$. By the definition of [[relation-composition|composition]], there is a set $y$ such that $xfy$ and $ygz$. By the notation $xRy$, $\Tuple{x, y} \in f$. Since $f \subseteq X \times Y$ and $\Tuple{x, y} \in f$, $\Tuple{x, y} \in X \times Y$, so $x \in X$ by the definition of the [[cartesian-product|Cartesian product]]. Conversely, for any $x$, suppose $x \in X$. Then $x$ is a set, since $x$ belongs to a class. Since the domain of $f$ is $X$, $x \in \Dom(f)$. Let $y = f(x)$. By the definition of the [[function|value]], $y$ is a set and $xfy$. By the notation $xRy$, $\Tuple{x, y} \in f$. Since $f \subseteq X \times Y$, $\Tuple{x, y} \in X \times Y$, so $y \in Y$ by the definition of the [[cartesian-product|Cartesian product]]. Since the domain of $g$ is $Y$, $y \in \Dom(g)$. Let $z = g(y)$. By the definition of the [[function|value]], $z$ is a set and $ygz$. By the definition of [[relation-composition|composition]], $\Tuple{x, z} \in f \circ g$. By the definition of the [[relation|domain]], $x \in \Dom(f \circ g)$. The classes $\Dom(f \circ g)$ and $X$ have the same members, and by the [[axiom-of-extensionality|axiom of extensionality]] they are equal.

Thus $f \circ g$ is a function $\subseteq X \times Z$ whose domain is $X$.
