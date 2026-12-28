---
aliases:
  - Composition Preserves Injectivity
  - composition preserves injectivity
  - Injective Composition
  - injective composition
type: theorem
lean:
  - lean/MkLib/SetTheory/Theorems/RelationComposeInjective.lean
status: reviewed
category: Set Theory
sub-category: Functions
update: 2026-12-27
---

## _Statement_

Let $f$ and $g$ be [[injective|injections]]. Then their [[composition|composition]] $f \circ g$ is injective.

## _Proof_

We first show that $f \circ g$ is a function. By the definition of [[injective|injective]], $f$ and $g$ are [[function|functions]], and hence they are [[relation|relations]]. There are therefore classes $X$ and $Y$ such that $f \subseteq X \times Y$, and classes $Y'$ and $Z$ such that $g \subseteq Y' \times Z$. Let $p \in f \circ g$. By the definition of [[composition|composition]], there are sets $x$, $y$, and $z$ such that $p$ is the [[ordered-pair|ordered pair]] $\Tuple{x, z}$, $xfy$, and $ygz$. Since $\Tuple{x, y} \in f$ and $f \subseteq X \times Y$, $\Tuple{x, y} \in X \times Y$, and since $\Tuple{y, z} \in g$ and $g \subseteq Y' \times Z$, $\Tuple{y, z} \in Y' \times Z$. By the definition of the [[cartesian-product|Cartesian product]], $x \in X$ and $z \in Z$, so $p \in X \times Z$. Thus $f \circ g \subseteq X \times Z$, and $f \circ g$ is a relation. For any sets $x$, $z$, and $z'$, suppose $x(f \circ g)z$ and $x(f \circ g)z'$. By the definition of [[composition|composition]], there are sets $y$ and $y'$ such that $xfy$, $ygz$, $xfy'$, and $y'gz'$. By the definition of a [[function|function]], $y = y'$, and since $g$ is a function, $z = z'$. Thus $f \circ g$ is a function.

We now show that $f \circ g$ is injective. Let $x, x' \in \Dom(f \circ g)$, where $\Dom(f \circ g)$ is the [[relation|domain]] of $f \circ g$, and suppose $(f \circ g)(x) = (f \circ g)(x')$. Let $z$ be this common [[function|value]]. By the definition of the [[function|value]], $x(f \circ g)z$ and $x'(f \circ g)z$. By the definition of [[composition|composition]], there are sets $y$ and $y'$ such that $xfy$, $ygz$, $x'fy'$, and $y'gz$. Hence $x, x' \in \Dom(f)$, with $f(x) = y$ and $f(x') = y'$, and $y, y' \in \Dom(g)$, with $g(y) = z = g(y')$. Since $g$ is injective, $y = y'$, that is, $f(x) = f(x')$. Since $f$ is injective, $x = x'$. Thus $f \circ g$ is injective.
