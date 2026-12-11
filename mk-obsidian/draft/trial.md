若 $f$ 是一个 injection，$f^{-1}$ 亦然。当理解 injection 的基本性质之后




Let $E$ be a class valued expression, and let $D$ be a class. By the informal induction, we define:

1. $C_0 = D$;
2. $C_{n + 1} = E(C_n)$  for each natural number $n$.

Then a sequence of classes is defined
$$
D, E(D), E(E(D)), E(E(E(D))), \ldots
$$

We define
$$
A:= \bigcup_{i = 0}^\infty C_0
$$

By the following method, we can define $A$ without using informal induction. For any $X$, we define the monadic formula $\phi(X)$ as $D \subseteq X$ and $E(X) \subseteq X$. We define
$$
A' := \bigcap_{\phi(X)} X.
$$
Then, $A = A'$, for ...

值得注意的是，$\mathbb N$, as a class, 的构造可以被看作上述方法的一种特例。For any $x$, we define
$$
E(x) := \Successor[x] \cup x,
$$
where $\Successor(x) := x \cup \Class{x}$. For any $X$, we define the monadic formula $\phi(X)$ as $\emptyset \subseteq X$ and $E(X) \subseteq X$. Then,
$$
\mathbb N := \bigcap_{\phi(X)} X.
$$




通过类似的方法，我们可以从任何一个集合 $e$ 开始构造 $\mathbb N$ as a class:

1. $\Name{0} = e$;
2. $\Name{n + 1} = \Successor[\Name{n}] \cup \Name{n}$ for each natural number $n$.

Then, we obtain the name of all natural numbers:
$$
\Name{0}, \; \Name{1}, \; \Name{2}, \; \Name{3}, \; \ldots
$$
Then, the class of all natural numbers is defined as
$$
\mathbb N := \bigcup_{i = 0}^\infty \Name{i}.
$$

For any $X$, we define the monadic formula $\phi(X)$ as $e \subseteq X$ and $E(X) \subseteq X$. We define
$$
\mathbb N' := \bigcap_{\phi(X)} X.
$$
Similarly, $\mathbb N = \mathbb N'$.

It seems that the axiom of infinity is proven even if


