# Proof

This file is the proof scene. A written proof may use an intuition that the language of the development does not underwrite. The proof keeps that intuition. A remark after the proof is written only when the preceding text has not already used a similar intuitive method; it then names each such step and derives the same conclusion from the resources actually in force. When a similar method is already above, the proof stands alone and nothing is added after it. This scene writes the note, and it does not enroll Lean.

The specimen is `wiki-nodes/set-theory/ordered-pair-characterization.md`, and the remark attached to it. Open that note before writing a new proof of this kind.

Before writing, follow `.agents/rules/prose.md` § Before writing. The proof, and the remark when one is written, stay in the register that `.agents/rules/prose.md` § Register states.

## When

Use this division when a step is read off a definition or a shape, and no statement yet in force says what that reading says. The specimen is the note named above.

Write the step inside the proof, as an ordinary inference with a citation, when an earlier statement already licenses it.

When the resources in force cannot yield the step, leave the gap visible and ask the human. A remark that only restates the intuition does not close it.

## The proof

The proof of a theorem is the `## _Proof_` section of the wiki-node whose statement it proves, and the verification of a definition is its `## _Verification_` section. Divide either as `.agents/rules/prose.md` § Proofs states.

In the part that depends on the intuition, say the reading in ordinary words, as the specimen note does. Introduce no predicate, macro, or definition to house that reading, and cite no statement for a comparison that no statement has made. The demand in `prose.md` that a substantial step cite an earlier statement is postponed for that sentence. It is met in a remark only when the following section says to write one.

The remaining steps cite the statements they rest on, as `.agents/rules/prose.md` § Register states for a proof.

A definition may be divided into numbered clauses. Do not cite one of them by its mark, as in “clause (i)” or “clause (ii)”. Write the property that clause states. The definition is still linked when the sentence uses it as the ground of a step. A clause number remains only when the property has no short statement of its own and writing it out would repeat a display already in the note; even then the property is preferred.

## Following the Lean proof

A common shape is a Lean proof that builds an auxiliary class by comprehension and proves helper lemmas about it, for instance the properties those lemmas state, before the main theorem applies an earlier result to it. Write the note’s proof of that shape as `.agents/rules/prose.md` § Agreement with Lean and § Proofs state.

## The remark

A remark is not required whenever a proof uses the intuition. Look through the nodes that precede this one in the reading order of the review base, and this node itself. If a similar intuitive method of argument is already there, write no remark and no further sentence about the method. The proof keeps its intuitive step, and nothing is added.

Write the remark when that method has not yet appeared. It is an h3 subsection of the node’s `## _Remark_` section, and it is exposition: it adds nothing to the `lean` field, and no Lean is written for it.

1. Name the steps that use the intuition, under the assumptions in force at that point, and name the resources in force, as the specimen’s remark does.
2. Derive the same conclusion from those resources. Write that derivation, which is exposition, as `.agents/rules/prose.md` § Register states. Link to earlier wiki-nodes as `.agents/rules/prose.md` § Links states. The derivation is the one in the specimen note.
3. One remark covers every such step of that proof. A later step of the same proof that reduces to an earlier one says so, inside the proof, as the specimen note does.

The first such remark records why this reliance is ordinary, as the specimen does. It is not repeated. A later proof that uses a similar method receives nothing after it.

A correspondence comment, which `.agents/rules/prose.md` § Correspondence comments states, is not a remark. It neither takes the place of a remark nor calls for one.

## What stays put

The intuitive wording remains in the proof. When a remark is written, the derivation from the resources in force remains there. When the method is already above, nothing is added, and a later edit does not supply the missing remark.

After the note changes, run the library check and fix what the change introduced.
