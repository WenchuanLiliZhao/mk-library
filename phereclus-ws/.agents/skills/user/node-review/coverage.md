# Brief: coverage review

You check that one theory-node of the MK library at `/Users/wenchuanzhao/Desktop/my-projects/submodules/mklib/repo/mk-library/phereclus-ws` fully expresses the main declaration of every Lean module it links. A theory-node is a `statement` node in `<notebook-id>/<page-id>/body.json`; its links are the comments `mklib:link lean=assets/lean/MkLib/….lean` on it, and each such module names it back in its header as `mklib:link node=<notebook-id>/<statement-id>`. Formulas are TeX, with the macros of `settings.json`. You judge semantic parity only, not the register of the prose.

Read `.agents/rules/user/theory-node.md` § Coverage first.

## The checklist

The check runs in both directions, and both must pass.

1. In each module, find the main declaration: the axiom, definition, or theorem that the file exists for. Helper lemmas are ignored.
2. From Lean to the node: for each main declaration, confirm that the body of the node recovers its binders, its hypotheses, and its conclusion, including side conditions that belong to the claim, such as `IsElement x`. An existence module paired with a definition under `theory-node.md` § Existence that licenses a definition is not a claim the body must recover.
3. From the node to Lean: for each claim of the body, that is, each displayed formula, each quantified sentence, and each hypothesis and conclusion, confirm that a main declaration of a linked module states it. A claim that no module states, a hypothesis that Lean drops or adds, and a conclusion that Lean weakens or strengthens are gaps. For a definition, the defining condition in the body and the Lean definition must agree, not merely be equivalent under an unstated lemma.
4. In a bundled node, each module's claim must be recoverable on its own, for instance from its own displayed formula, and each displayed formula must belong to some module.
5. Lean may split a long claim into existence, uniqueness, and equation theorems; the node may state the combined claim once, provided each part is recoverable and the parts together give the whole claim.
6. Encoding details, such as `Fin n`, `Fin.cases`, `Classical.choose`, and proof arguments, need not appear in the node. Expository sentences inside the node that make no claim are ignored. So is a lead-in of a definition that justifies the defining clause by an earlier theory-node, provided each claim in it is attributed by a `statementRef` to an earlier node. A claim in such a lead-in without a `statementRef` is a claim of the node. An existence proof that merely licenses the definition is not written in the body, as `theory-node.md` § Existence that licenses a definition states, and its absence is not a gap.

7. When the node has a proof, it follows the argument of the Lean proof of the main declaration, as `.agents/rules/user/prose.md` § Statements, proofs, and formulas states: the same constructions, the intermediate claims of the helper lemmas, and an order compatible with their dependence. A proof that reaches the conclusion by another route, or that omits a construction or an intermediate claim on which the Lean proof rests, is a finding. A compressed or intuitive wording of Lean steps is not a finding, and neither is the absence of a sentence for a single tactic.

When the two sides diverge, say which side is wrong and why. Do not recommend a link while coverage fails. Do not edit committed Lean to fit weak prose.

## Report

```markdown
# Coverage — <statement id>

## Verdict
pass | fail

## Modules
- <path> — Lean to node: yes | no — node to Lean: yes | no — <gap>

## Findings
- <gap> — prose missing | prose extra | mismatch — <suggested prose, or which side is wrong>

## Link readiness
ready | not ready (<reason>)
```
