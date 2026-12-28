---
aliases:
  - Power Class Equals the Universe
  - power class equals the universe
  - power is identical iff universe
type: theorem
lean:
  - lean/MkLib/SetTheory/Theorems/PowerIsIdenticalIffUniverse.lean
status: reviewed
category: Set Theory
sub-category: Classes and Membership
update: 2026-12-22
---

## _Statement_

For any class $X$, the [[power-class|power class]] $\Power{X} = X$ if and only if $X$ is the [[universal-class|universal class]]; i.e.,
$$
\Power{X} = X \iff X = \Universe.
$$

## _Proof_

By the definition of the [[power-class|power class]], for any classes $X$ and $S$,
$$
S \in \Power{X} \iff (S \subseteq X \land \IsElement(S)).
$$
This is the membership law of the power class.

By the definition of the [[universal-class|universal class]], a class belongs to $\Universe$ if and only if it is a set. This is the membership law of the universal class.

($\Rightarrow$) Assume $\Power{X} = X$. Let $C = X^{\complement}$, namely, the [[complement|complement]] of $X$.

%%
This comment belongs to the nearest paragraph above, and what follows states that paragraph in full.

($\Rightarrow$) Assume $\Power{X} = X$. Let $C$ be the [[complement|complement]] of $X$ in the universal class, that is, $C = X^{\complement}$. By the definition of the [[complement|complement]], for any class $x$, $x \in C$ if and only if $x \in \Universe$, $x \notin X$, and $\IsElement(x)$. By the membership law of the universal class, for any class $x$, $x \in \Universe$ if and only if $x$ is a set, that is, if and only if $\IsElement(x)$. Therefore, for any class $x$, $x \in C$ if and only if $x \in \Universe$ and $x \notin X$. This is the membership law of $C$.
%%

We claim that $C = \emptyset$, the [[empty-class|empty class]]. Suppose, for a contradiction, that $C \ne \emptyset$. By the [[axiom-of-foundation|axiom of foundation]], some $y \in C$ is such that $y$ and $C$ are [[intersection|disjoint]], i.e., $y \cap C = \emptyset$.

$y \notin X$ since $y \in C$. For each $w \in y$, we have $w \in \Universe$ by the definition of the [[universal-class|universal class]]. $w \in X$, for if $w \notin X$, then $w \in C$ by the membership law of $C$, so $w \in y \cap C$, which contradicts $y \cap C = \emptyset$. Since $w$ is arbitrary, $y \subseteq X$. Since $y$ is a set and $y \subseteq X$, the definition of the [[power-class|power class]] gives $y \in \Power{X}$, and the hypothesis gives $y \in X$, which contradicts $y \notin X$. Therefore $C = \emptyset$.

%%
This comment belongs to the nearest paragraph above, and what follows states that paragraph in full.

The paragraph that begins “We claim that $C = \emptyset$”, together with the paragraph above this comment, states the following. We claim that $C = \emptyset$, the [[empty-class|empty class]]. Suppose, for a contradiction, that $C \ne \emptyset$. By the [[axiom-of-foundation|axiom of foundation]], some $y \in C$ is such that $y$ and $C$ are [[intersection|disjoint]], that is, $y \cap C = \emptyset$. By the membership law of $C$, $y \in \Universe$ and $y \notin X$. By the membership law of the universal class, $y$ is a set. Let $w \in y$. Then $w$ is a set, since it is a member of a class, and the membership law of the universal class gives $w \in \Universe$. Then $w \in X$, for if $w \notin X$, the membership law of $C$ gives $w \in C$, so $w \in y \cap C$ by the definition of [[intersection|intersection]]. Since $y \cap C = \emptyset$, it follows that $w \in \emptyset$. No class belongs to the [[empty-class|empty class]], and this is impossible. Since $w$ is arbitrary, $y \subseteq X$. Since $y$ is a set and $y \subseteq X$, the membership law of the power class gives $y \in \Power{X}$. The hypothesis $\Power{X} = X$ gives $y \in X$, which contradicts $y \notin X$. Therefore $C = \emptyset$.
%%

For any class $z$, if $z \in X$, then $z \in \Universe$ by the [[universal-class-superclass|universal class superclass]]. If $z \in \Universe$ and $z \notin X$, then $z$ is a set by the definition of the [[universal-class|universal class]], so $z \in C$ by the membership law of $C$. Since $C = \emptyset$ and no class belongs to $\emptyset$, this is impossible. Therefore $z \in \Universe$ implies $z \in X$. Thus $X$ and $\Universe$ have the same members. By the [[axiom-of-extensionality|axiom of extensionality]], $X = \Universe$.

%%
This comment belongs to the nearest paragraph above, and what follows states that paragraph in full.

For any class $z$, if $z \in X$, then $z \in \Universe$ by the [[universal-class-superclass|universal class superclass]]. If $z \in \Universe$ and $z \notin X$, then $z$ is a set by the membership law of the universal class, and the membership law of $C$ gives $z \in C$. Since $C = \emptyset$, $z \in \emptyset$. No class belongs to the [[empty-class|empty class]], so this is impossible. Therefore $z \in \Universe$ implies $z \in X$. Thus $X$ and $\Universe$ have the same members. By the [[axiom-of-extensionality|axiom of extensionality]], $X = \Universe$.
%%

($\Leftarrow$) Assume $X = \Universe$. For any class $z$, if $z \in \Power{\Universe}$, then the membership law of the power class gives that $z$ is a set, and the membership law of the universal class gives $z \in \Universe$. If $z \in \Universe$, then the membership law of the universal class gives that $z$ is a set. Let $w \in z$. Then $w$ is a set, since it is a member of a class, and the membership law of the universal class gives $w \in \Universe$. Hence $z \subseteq \Universe$. Since $z$ is a set, the membership law of the power class gives $z \in \Power{\Universe}$.

Thus $\Power{\Universe}$ and $\Universe$ have the same members. By the [[axiom-of-extensionality|axiom of extensionality]], $\Power{\Universe} = \Universe$, and so $\Power{X} = X$.
