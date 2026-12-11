---
aliases:
  - Membership Induction
  - membership induction
type: theorem
lean:
  - lean/MkLib/SetTheory/Theorems/MembershipInduction.lean
drafted: true
ready: true
reviewed: false
published: false
update: 2026-12-07
---

## _Statement_

If every set that is a subclass of a class $X$ belongs to $X$, then $X$ is the [[universal-class|universal class]]; i.e.,
$$
\forall X\,\bigl(\bigl(\forall z\,\bigl((\IsElement(z) \land z \subseteq X) \implies z \in X\bigr)\bigr) \implies X = \Universe\bigr).
$$

## _Proof_

Let $X$ be a class such that every set that is a subclass of $X$ belongs to $X$. Let $C$ be the [[complement|complement]] of $X$ in the universal class, so that, for every class $x$,
$$
x \in C \iff (x \in \Universe \land x \notin X).
$$

We claim that $C$ is the [[empty-class|empty class]]. Suppose, for a contradiction, that $C \ne \emptyset$. By the [[axiom-of-foundation|axiom of foundation]], some $y \in C$ has $y \cap C = \emptyset$. By the membership law of [[intersection|intersection]] and the definition of the [[empty-class|empty class]], no member of $y$ belongs to $C$. By the membership law of $C$, $y \in \Universe$ and $y \notin X$. By the definition of the [[universal-class|universal class]], $y$ is a set. Let $w \in y$. Then $w$ is a set, since it is a member of a class, and $w \notin C$. By the definition of the [[universal-class|universal class]], $w \in \Universe$. If $w \notin X$, then $w \in C$ by the membership law of $C$, which contradicts $w \notin C$. Hence $w \in X$. Since $w$ is arbitrary, $y \subseteq X$, and the hypothesis gives $y \in X$, which contradicts $y \notin X$. Therefore $C = \emptyset$.

Let $z$ be a class. If $z \in X$, then $z \in \Universe$ by the [[universal-class-superclass|universal class superclass]]. Suppose, for a contradiction, that $z \in \Universe$ and $z \notin X$. By the membership law of $C$, $z \in C$. By the definition of the [[empty-class|empty class]], no class belongs to $\emptyset$, so this is impossible. Hence $z \in X$. Thus $X$ and $\Universe$ have the same members. By the [[axiom-of-extensionality|axiom of extensionality]], $X = \Universe$.
