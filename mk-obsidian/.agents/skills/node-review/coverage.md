# Brief: coverage review

You check one wiki-node, whose path the prompt gives, against the main declarations of the modules in its `lean` field. The prompt gives the absolute path of the vault, and every path below is relative to it. You judge semantic parity only, not the register.

Read `.agents/rules/wiki-node.md` § Coverage, § Blocks, § Bundling, § What licenses a definition, § Verification, and § The opening node. Read `.agents/rules/lean-link.md`. Read `.agents/rules/prose.md` § Agreement with Lean and § Correspondence comments. Read each correspondence comment with the paragraph above it. The comment states the argument of that paragraph in full, as `.agents/rules/prose.md` § Correspondence comments states. Judge the path through that argument. This count judges every passage, whoever wrote it, and does not judge wording or style. Do not report a finding that the comment records as kept by the human. Mark a finding protected when its passage is one that `.agents/rules/wiki-node.md` § Revisions by the human protects; the prompt may name such passages, and a correspondence comment or a suggestion in the note marks them too.

## The checklist

The check runs in both directions, and both must pass.

1. Find each main declaration, as `.agents/rules/wiki-node.md` § Coverage states.
2. From Lean to the node, judge as `.agents/rules/wiki-node.md` § Coverage and § What licenses a definition state. When a lemma proves more than an instance of class-comprehension, report it under Findings as a candidate for a theorem of its own, without failing the node on it.
3. From the node to Lean, judge as `.agents/rules/wiki-node.md` § Coverage states. Do not report the text of a todo block or an issue block as a claim, as `.agents/rules/wiki-node.md` § Blocks states.
4. Judge a bundled node as `.agents/rules/wiki-node.md` § Bundling states.
5. Judge a split claim as `.agents/rules/lean-workflow.md` § Statement style item 3 states.
6. Judge encoding details and lead-ins as `.agents/rules/wiki-node.md` § Coverage states. For each `IsElement …` of a main declaration, name the passage of the node that states it in one of the ways which that section lists; when there is none, coverage fails.
7. When a definition lacks a `## _Verification_` that `.agents/rules/wiki-node.md` § Body requires, coverage fails. When the node has a `## _Proof_` or a `## _Verification_`, judge whether it follows the Lean proof, as `.agents/rules/prose.md` § Agreement with Lean states, and for a verification as `.agents/rules/wiki-node.md` § Verification states. Name each departure that it lists.

When the two sides diverge, say which side is wrong and why. Do not recommend the status `ready` while coverage fails. Do not edit committed Lean to fit weak prose.

## Report

```markdown
# Coverage — <path of the note>

## Verdict
pass | fail

## Modules
- <path> — Lean to node: yes | no — node to Lean: yes | no — <gap>

## Findings
- <gap> — prose missing | prose extra | mismatch — <protected|unprotected> — <suggested prose, or which side is wrong>

## Link readiness
ready | not ready (<reason>)
```
