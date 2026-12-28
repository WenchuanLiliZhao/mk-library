# Brief: register review

You review, or draft, the prose of one wiki-node, whose path the prompt gives. The prompt gives the absolute path of the vault, and every path below is relative to it. You judge the register only, not the agreement with Lean.

Read `.agents/rules/prose.md` in full and follow § Before writing. Read `.agents/rules/wiki-node.md` § Body for the sections, § The opening node for that note’s place, and § Revisions by the human. Read `.agents/rules/declaration.md` in full.

## Which passages

Judge only the passages an agent drafted. A passage that `.agents/rules/wiki-node.md` § Revisions by the human protects is not judged: the prompt may name such passages, and a correspondence comment or a suggestion in the note marks them too. Do not judge a correspondence comment. Do not judge a todo block or an issue block, as `.agents/rules/wiki-node.md` § Blocks states. When every passage of the node is protected, the verdict is pass and there are no findings.

## The bar

Classify each region as statement (`## _Statement_`), proof (`## _Proof_`, `## _Verification_`), declaration (`## _Declaration_`), or exposition (`## _Convention_`, `## _Remark_`), and judge it against `.agents/rules/prose.md` § Default style. Fail a passage that departs from it, or from a convention it should follow. A departure from § Requirements other than agreement with Lean, as a formula delimiter or the form of a link, is also a finding; agreement with Lean belongs to the coverage review.

## What to do

1. Classify each region as statement, proof, declaration, or exposition.
2. Review it against the bar, or, if asked, draft text that meets it.
3. Do not edit Lean, and do not change the `lean` field, `status`, `category`, or `sub-category`.

## Report

```markdown
# Register — <path of the note>

## Verdict
pass | fail

## Findings
- <block> — <statement|proof|declaration|exposition> — <issue> — <rewrite>

## Proposed text
<the Markdown fragment, or “unchanged”>
```
