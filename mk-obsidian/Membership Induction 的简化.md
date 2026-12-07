我发现 [[wiki-nodes/set-theory/membership-induction|Membership Induction]] 其实不必叙述得这么抽象。首先，它的 statement 部分完全可以叙述成这样：

Let $X$ be a class satisfying
$$
\forall z \big( (\IsElement(z) \land z \subseteq X) \implies z \in X \big).
$$
Then, $X = \Universe$.

其证明如下：

---

Let $C$ be the [[wiki-nodes/set-theory/complement|complement]] of $X$; i.e., $C = X^\complement$. We claim $C = \emptyset$.

Suppose, for a contradiction, that $C \ne \emptyset$. Then, we can choose a $z \in C$. By the [[wiki-nodes/set-theory/axiom-of-foundation|axiom of foundation]], $y \cap C = \emptyset$ for some $y \in C$. Let $w \in y$. (If $y = \emptyset$, then the following proof is vacuously true.) $w$ is a set, since it is a member of a class. Also, $w \notin C$. Thus, $w \in X$. Since $w$ is arbitrary, we have $y \subseteq X$, which implies $y \in X$. Now, $C \cap X \ne \emptyset$. Contradicts the assumption $C = X^\complement$. Therefore, $C = \emptyset$. 

...

---

后面无非是一段关于 $\emptyset$ 的 complement 是 $\Universe$ 的简短叙述。

这个证明的关键在于，它虽然可能拉长 lean 的形式化过程，但是对人类而言更加直观。因此，这是值得的。