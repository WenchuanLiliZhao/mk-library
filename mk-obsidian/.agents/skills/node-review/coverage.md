# Brief: coverage review

You check that one wiki-node of the MK library in the Obsidian vault whose absolute path the prompt gives fully expresses the main declaration of every Lean module it lists. A wiki-node is a Markdown note under `wiki-nodes/`; its front matter lists its modules in the field `lean`, as paths `lean/MkLib/….lean` from the vault root, and each such module names the note back in its header as `mklib:link node=<path of the note>`. Its claim is in `## _Statement_`, and its proof is in `## _Proof_`. The opening node `classes-and-sets.md` at the vault root, of type `opening`, is instead continuous prose without headings, and its coverage is stated in `.agents/rules/wiki-node.md` § The opening node. Formulas are TeX, with the macros of `.obsidian/plugins/latex-macros-preamble/data.json`. You judge semantic parity only, not the register of the prose.

Read `.agents/rules/wiki-node.md` § Coverage first.

## The checklist

The check runs in both directions, and both must pass.

1. In each module, find the main declaration: the axiom, definition, or theorem that the file exists for. Helper lemmas are ignored.
2. From Lean to the node: for each main declaration, confirm that the body of the node recovers its binders, its hypotheses, and its conclusion, including side conditions that belong to the claim, such as `IsElement x`. The defining declaration of a definition is recovered in `## _Statement_`. The witness that a defining module chooses, and any lemma there that proves its existence, are not recovered, as `wiki-node.md` § What licenses a definition states. When such a lemma proves more than an instance of class-comprehension, report it under Findings, as a candidate for a theorem of its own, without failing the node on it.
3. From the node to Lean: for each claim of the body, that is, each displayed formula, each quantified sentence, and each hypothesis and conclusion, confirm that a main declaration of a linked module states it. A claim that no module states, a hypothesis that Lean drops or adds, and a conclusion that Lean weakens or strengthens are gaps. For a definition, the defining condition in the body and the Lean definition must agree, not merely be equivalent under an unstated lemma. A claim that names notions other nodes already state is recovered by those names. The absence of a display that only copies their matrices is not a gap, and recommending that copy is not a fix. An appellation in `## _Convention_` adds no assertion, and a module need not declare it. A passage of `## _Remark_` that the text marks as an intuition, a picture, or a heuristic is not a claim of the body, as `wiki-node.md` § Coverage states; report a remark that asserts without such a mark what no module states. An equivalence in that section that only unfolds a definition already stated by this node, or by a node the section links, is recovered through that statement or that link, and is not a gap.
4. In a bundled node, each module's claim must be recoverable on its own, for instance from its own displayed formula, and each displayed formula must belong to some module.
5. Lean may split a long claim into existence, uniqueness, and equation theorems; the node may state the combined claim once, provided each part is recoverable and the parts together give the whole claim.
6. Encoding details, such as `Fin n`, `Fin.cases`, `Classical.choose`, and proof arguments, need not appear in the node. Expository sentences inside the node that make no claim are ignored. So is a lead-in of a definition that justifies the defining clause by an earlier wiki-node, provided each claim in it links to an earlier node. A claim in such a lead-in without a link is a claim of the node.

7. When the node has a proof, it follows the argument of the Lean proof of the main declaration, as `.agents/rules/prose.md` § Statements, proofs, and formulas states: the same constructions, the intermediate claims of the helper lemmas, and an order compatible with their dependence. A proof that reaches the conclusion by another route, or that omits a construction or an intermediate claim on which the Lean proof rests, is a finding. A compressed or intuitive wording of Lean steps is not a finding, and neither is the absence of a sentence for a single tactic.
When the two sides diverge, say which side is wrong and why. Do not recommend `ready` while coverage fails. Do not edit committed Lean to fit weak prose.

## Report

```markdown
# Coverage — <path of the note>

## Verdict
pass | fail

## Modules
- <path> — Lean to node: yes | no — node to Lean: yes | no — <gap>

## Findings
- <gap> — prose missing | prose extra | mismatch — <suggested prose, or which side is wrong>

## Link readiness
ready | not ready (<reason>)
```
