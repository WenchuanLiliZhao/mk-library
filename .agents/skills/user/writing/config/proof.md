# Proof

This file is the proof scene. A written proof may use an intuition that the language of the development does not underwrite. The proof keeps that intuition. A remark after the proof is written only when the preceding text has not already used a similar intuitive method; it then names each such step and derives the same conclusion from the resources actually in force. When a similar method is already above, the proof stands alone and nothing is added after it. A formalized proof is the later check. This scene writes the page, and it does not enroll Lean.

The specimen is the ordered-pair characterization on the Cartesian product page (`OOmU2-javcTjXeumC1sWZ/F1IZECBGp6BE1px5a-2jV`, statement `gHorWmKjASAXHQqQtCnIR`) and the remark that follows it (`k7QmN3pLwR8sYt2Vx4BaC`). The proof is divided into the two directions of the biconditional. In the forward direction an alternative is set aside because one class contains two distinct elements and the other contains only one. The remark says that this comparison is an intuitive step, that nothing yet says of a class that it has two elements or one, and that the resources in force are membership and identity; it then derives the exclusion from those resources. Open the specimen before writing a new proof of this kind.

Read `.agents/rules/user/prose.md` before writing. The proof, and the remark when one is written, stay in the registers that rule states.

## When

Use this division when a step is read off a definition or a shape, and no statement yet in force says what that reading says. Counting the members of a class, while the resources in force are membership and identity, is the specimen.

Write the step inside the proof, as an ordinary inference with a citation, when an earlier statement already licenses it.

When the resources in force cannot yield the step, leave the gap visible and ask the human. A remark that only restates the intuition does not close it.

## The proof

The proof is an environment of kind `proof` and stands directly after the statement it proves.

Divide it into its substantial parts, such as the two directions of a biconditional or the cases of an argument. The specimen marks the directions \(\Leftarrow\) and \(\Rightarrow\).

In the part that depends on the intuition, say the reading in ordinary words. In the specimen those words are that one class contains two distinct elements, that another contains only one, and that the alternative is impossible. Introduce no predicate, macro, or definition to house that reading, and cite no statement for a comparison that no statement has made. The demand in `prose.md` that a substantial step cite an earlier statement is postponed for that sentence. It is met in a remark only when the following section says to write one.

The remaining steps cite the statements they rest on. They are written as a traditional argument, as `.agents/rules/user/prose.md` § Statements, proofs, and formulas states: the proof is organized by its claims, and it follows the argument of its Lean proof without narrating the tactics. Say which direction of a biconditional is applied only when the reader could not see it at once.

A definition may be divided into numbered clauses. Do not cite one of them by its mark, as in “clause (i)” or “clause (ii)”. Write the property that clause states, for instance that \(f : X \to Y\) gives that \(f\) is a function, that \(\Dom(f) = X\), and that \(f \subseteq X \times Y\). The statement is still cited by a `statementRef` when the sentence uses it as the ground of a step. A clause number remains only when the property has no short statement of its own and writing it out would repeat a display already on the page; even then the property is preferred.

## Following the Lean proof

A common shape is a Lean proof that builds an auxiliary class by comprehension and proves helper lemmas about it, for instance that it is a function, what its domain is, and what its range is, before the main theorem applies an earlier result to it. The proof on the page then opens with the idea, defines the class, states its membership law once, gives one short paragraph to each helper lemma, and closes with the earlier result.

1. Each helper lemma that carries an idea of the argument is one claim of the proof, with its reason. A helper lemma that only unfolds a definition, such as a membership law, is stated once where it is first needed.
2. The proof keeps the constructions and the intermediate claims of the Lean proof. It may compress them, or say them intuitively, but it does not reach the conclusion by another route.
3. Nothing is narrated at the level of a tactic: no sentence names the direction of an unfolding, and no sentence lists the terms of a routine instantiation.

## The remark

A remark is not required whenever a proof uses the intuition. Look through the preceding text of the notebook, this page included. If a similar intuitive method of argument is already there, write no remark and no further sentence about the method. The proof keeps its intuitive step, and the page continues.

Write the remark when that method has not yet appeared. It is a statement of kind `remark`, it stands immediately after the proof, and it is exposition. It stays outside the theory-node: add no `mklib:` comment and no Lean link.

1. Name the steps that use the intuition, under the assumptions in force at that point. Say that the comparisons are intuitive steps, that the language of the development gives them no formal support, and name the resources in force.
2. Derive the same conclusion from those resources. Quantifiers, instantiations, and citations are explicit, in the register `prose.md` requires of a mathematical claim inside exposition. Refer to earlier statements by `statementRef`. The specimen assumes \(x = x'\) and \(y \neq x'\), takes \(y \in \Class{x,y}\) from the definition of the unordered pair, passes to \(y \in \Class{x'}\) because identical classes have the same members, and reads the definition of \(\Class{x'}\) to obtain \(y = x'\), against \(y \neq x'\).
3. One remark covers every such step of that proof. A later step of the same proof that reduces to an earlier one says so, inside the proof. In the specimen, \(\Class{x} = \Class{x',y'}\) is returned to the preceding case after the same counting has given \(x' = y'\).

The observation that this reliance is ordinary, and that a formalized proof is the later check, belongs to that first remark. It is not repeated. A later proof that uses a similar method receives nothing after it.

## What stays put

The intuitive wording remains in the proof. When a remark is written, the derivation from the resources in force remains there. When the method is already above, nothing is added, and a later edit does not supply the missing remark.

After the page changes, ask the human to close the notebook in the editor before writing, and to reopen it afterwards. Run the library check and fix what the change introduced.
