---
aliases:
  - Union of Injections Is Injective
  - union of injections is injective
type: theorem
lean:
  - lean/MkLib/SetTheory/Theorems/UnionOfInjectionsIsInjective.lean
status: reviewed
category: Set Theory
sub-category: Functions
update: 2026-12-22
---

## _Statement_

Let $f$ be an [[injective|injection]] between $X$ and $Y$ whose [[relation|domain]] is $X$, and let $g$ be an injection between $X'$ and $Y'$ whose domain is $X'$. If $X$ and $X'$ are [[intersection|disjoint]], and $Y$ and $Y'$ are disjoint, then the [[union|union]] $f \cup g$ is an injection between $X \cup X'$ and $Y \cup Y'$ whose domain is $X \cup X'$.

## _Proof_

**Claim: The union $f \cup g$ is a relation $\subseteq (X \cup X') \times (Y \cup Y')$.** By the definition of the [[union|union]], every element of $f \cup g$ lies in $f$ or in $g$. Since $f$ is an injection between $X$ and $Y$, $f$ is a relation $\subseteq X \times Y$, so an element of $f$ lies in $X \times Y$ by the definition of a [[relation|relation]] $\subseteq X \times Y$, and since $g$ is an injection between $X'$ and $Y'$, $g$ is a relation $\subseteq X' \times Y'$, so an element of $g$ lies in $X' \times Y'$ by the definition of a [[relation|relation]] $\subseteq X' \times Y'$. By the definition of the [[cartesian-product|Cartesian product]] and of the [[union|union]], an element of $X \times Y$ or of $X' \times Y'$ lies in $(X \cup X') \times (Y \cup Y')$.

**Claim: The union $f \cup g$ is a [[function|function]].** It is a relation $\subseteq (X \cup X') \times (Y \cup Y')$, so it is a relation by the definition of a [[relation|relation]]. For any sets $x$, $y$, and $y'$, suppose that $\Tuple{x, y}$ and $\Tuple{x, y'}$ lie in $f \cup g$. By the definition of the [[union|union]], each of these pairs lies in $f$ or in $g$. If one lies in $f$ and the other in $g$, then the pair in $f$ lies in $X \times Y$ by the definition of a [[relation|relation]] $\subseteq X \times Y$, and the pair in $g$ lies in $X' \times Y'$ by the definition of a [[relation|relation]] $\subseteq X' \times Y'$, so $x \in X$ and $x \in X'$ by the definition of the [[cartesian-product|Cartesian product]]. This contradicts the hypothesis that $X$ and $X'$ are disjoint. Thus both pairs lie in $f$, or both lie in $g$. In either case, $y = y'$ by the definition of a [[function|function]].

**Claim: The domain of $f \cup g$ is $X \cup X'$.** For any class $x$, $x$ lies in the domain of $f \cup g$ if and only if $x$ lies in the domain of $f$ or in the domain of $g$, by the definitions of the [[relation|domain]] and of the [[union|union]]. Since the domain of $f$ is $X$ and the domain of $g$ is $X'$, $x$ lies in the domain of $f \cup g$ if and only if $x \in X \cup X'$. By the [[axiom-of-extensionality|axiom of extensionality]], the domain of $f \cup g$ equals $X \cup X'$.

**Claim: The union $f \cup g$ is injective.** Let $x$ and $x'$ be elements of the domain of $f \cup g$, and suppose that $(f \cup g)(x) = (f \cup g)(x')$. Let $y = (f \cup g)(x)$. By the definition of the [[function|value]], $\Tuple{x, y}$ and $\Tuple{x', y}$ lie in $f \cup g$, and by the definition of the [[union|union]] each of them lies in $f$ or in $g$. If both lie in $f$, then $f(x) = f(x')$, so $x = x'$ by the definition of [[injective|injective]]. If both lie in $g$, then $g(x) = g(x')$, so $x = x'$ by the definition of [[injective|injective]]. Otherwise one pair lies in $f$ and the other in $g$. The pair in $f$ lies in $X \times Y$ by the definition of a [[relation|relation]] $\subseteq X \times Y$, and the pair in $g$ lies in $X' \times Y'$ by the definition of a [[relation|relation]] $\subseteq X' \times Y'$, so $y \in Y$ and $y \in Y'$ by the definition of the [[cartesian-product|Cartesian product]]. This contradicts the hypothesis that $Y$ and $Y'$ are disjoint. Thus $f \cup g$ is an injection between $X \cup X'$ and $Y \cup Y'$ whose domain is $X \cup X'$.
