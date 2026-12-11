---
aliases:
  - Union of Injections Is Injective
  - union of injections is injective
type: theorem
lean:
  - lean/MkLib/SetTheory/Theorems/UnionOfInjectionsIsInjective.lean
drafted: true
ready: true
reviewed: false
published: false
update: 2026-12-11
---

## _Statement_

Let $f$ be an [[injective|injection]] between a class $X$ and a class $Y$ whose domain is $X$, and let $g$ be an injection between a class $X'$ and a class $Y'$ whose domain is $X'$. If $X$ and $X'$ are [[intersection|disjoint]], and $Y$ and $Y'$ are disjoint, then the [[union|union]] $f \cup g$ is an injection between $X \cup X'$ and $Y \cup Y'$ whose domain is $X \cup X'$.

## _Proof_

Since $f$ is an injection between $X$ and $Y$ whose domain is $X$ and $g$ is an injection between $X'$ and $Y'$ whose domain is $X'$, $f$ is a function between $X$ and $Y$ whose domain is $X$ and $g$ is a function between $X'$ and $Y'$ whose domain is $X'$. The union $f \cup g$ is a [[relation|relation]] between $X \cup X'$ and $Y \cup Y'$. By the definition of the [[union|union]], every element of $f \cup g$ lies in $f$ or in $g$. Let $x$ and $y$ be sets such that $\Tuple{x, y}$ is an element of $f$. By the definition of a [[function|function]] between $X$ and $Y$ whose domain is $X$, $\Tuple{x, y}$ lies in the [[cartesian-product|Cartesian product]] $X \times Y$. By the definition of the [[cartesian-product|Cartesian product]], $x \in X$ and $y \in Y$, and by the definition of the [[union|union]], $x \in X \cup X'$ and $y \in Y \cup Y'$. By the definition of the [[cartesian-product|Cartesian product]], $\Tuple{x, y}$ lies in $(X \cup X') \times (Y \cup Y')$. The same steps, by the definition of a [[function|function]] between $X'$ and $Y'$ whose domain is $X'$, of the [[cartesian-product|Cartesian product]], and of the [[union|union]], place an element of $g$ in $(X \cup X') \times (Y \cup Y')$. Every element of $f \cup g$ therefore lies in $(X \cup X') \times (Y \cup Y')$.

-- begin 修改建议 --

> Since $f$ is an injection mapping from $X$ to $Y$ and $g$ is an injection mapping from $X'$ to $Y'$, $f$ is a function from $X$ to $Y$ and $g$ is a function from $X'$ to $Y'$. 

这个部分过于显而易见，其实是不必说的。如果 Lean 当中有相关代码，可以在 Lean 的注释中说明笔记在此不对应的原因就够了，不必在笔记中展现出来。况且，我怀疑，Lean 当中，这只是一种 import 行为。

> The union $f \cup g$ is a [[relation|relation]] from $X \cup X'$ to $Y \cup Y'$. By the definition of the [[union|union]], every element of $f \cup g$ lies in $f$ or in $g$.

这个地方说得很啰嗦。首先，一开始就说明了 $f \cup g$ 是一个 union，因此，此处 union 的定义已经关联上了。因此，这句话完全可以简化成：The [[union|union]] $f \cup g$ is a [[relation|relation]] from $X \cup X'$ to $Y \cup Y'$, and each element of $f \cup g$ lies in $f$ or in $g$.

此外，后面，类似的叙述，例如“By the definition of a [[function|function from]] $X$ to $Y$,”都有类似的冗余。类似的表述都可以不要。

最后，我对第一段的总结是这样：如果我们的结论只是为了证明 every element of $f \cup g$ therefore lies in $(X \cup X') \times (Y \cup Y')$，大部分过程都不用写。要知道，现实中给人读的证明从来不这么写。

-- end 修改建议 --

The union $f \cup g$ is a function. Let $x$, $y$, and $y'$ be sets, and suppose that $\Tuple{x, y}$ and $\Tuple{x, y'}$ lie in $f \cup g$. By the definition of the [[union|union]], each of these pairs lies in $f$ or in $g$. If one lies in $f$ and the other in $g$, then $x \in X$ by the definition of a [[function|function]] between $X$ and $Y$ whose domain is $X$ and of the [[cartesian-product|Cartesian product]], and $x \in X'$ by the definition of a [[function|function]] between $X'$ and $Y'$ whose domain is $X'$ and of the [[cartesian-product|Cartesian product]]. This contradicts the hypothesis that $X$ and $X'$ are disjoint. Thus both pairs lie in $f$, or both lie in $g$. In either case, $y = y'$ by the definition of a [[function|function]].

The domain of $f \cup g$ is $X \cup X'$. For every class $x$, $x$ lies in the domain of $f \cup g$ if and only if $x$ lies in the domain of $f$ or in the domain of $g$, by the definitions of the [[relation|domain]] and of the [[union|union]]. By the definition of a [[function|function]] between $X$ and $Y$ whose domain is $X$, the domain of $f$ is $X$. By the definition of a [[function|function]] between $X'$ and $Y'$ whose domain is $X'$, the domain of $g$ is $X'$. Hence, for every class $x$, $x$ lies in the domain of $f \cup g$ if and only if $x \in X$ or $x \in X'$. By the definition of the [[union|union]], this holds if and only if $x \in X \cup X'$. The domain of $f \cup g$ and the class $X \cup X'$ have the same elements, and by the [[axiom-of-extensionality|axiom of extensionality]] they are equal.

The union $f \cup g$ is injective. Let $x$ and $x'$ be elements of the domain of $f \cup g$, and suppose that $(f \cup g)(x) = (f \cup g)(x')$. Let $y = (f \cup g)(x)$. By the definition of the [[function|value]], $\Tuple{x, y}$ and $\Tuple{x', y}$ lie in $f \cup g$, and by the definition of the [[union|union]] each of them lies in $f$ or in $g$. If both lie in $f$, then $f(x) = f(x')$ by the definition of the [[function|value]], so $x = x'$ by the definition of [[injective|injective]]. If both lie in $g$, then $g(x) = g(x')$ by the definition of the [[function|value]], so $x = x'$ by the definition of [[injective|injective]]. Otherwise one pair lies in $f$ and the other in $g$. Then $y \in Y$ by the definition of a [[function|function]] between $X$ and $Y$ whose domain is $X$ and of the [[cartesian-product|Cartesian product]], and $y \in Y'$ by the definition of a [[function|function]] between $X'$ and $Y'$ whose domain is $X'$ and of the [[cartesian-product|Cartesian product]]. This contradicts the hypothesis that $Y$ and $Y'$ are disjoint. Thus $f \cup g$ is an injection between $X \cup X'$ and $Y \cup Y'$ whose domain is $X \cup X'$.
