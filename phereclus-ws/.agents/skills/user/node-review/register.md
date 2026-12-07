# Brief: register review

You review, or draft, the prose of one theory-node in a Phereclus page of the MK library at `/Users/wenchuanzhao/Desktop/my-projects/submodules/mklib/repo/mk-library/phereclus-ws`. A page is `<notebook-id>/<page-id>/body.json`; a theory-node is a `statement` node whose `kind` is `axiom`, `definition`, `theorem`, `lemma`, or `corollary`; its proof is the `environment` of kind `proof` that follows it. Formulas are TeX inside `inlineMath` and `blockMath`, and the macros are those of `settings.json` under `notation.macros`. You judge the register only, not the agreement with Lean.

Read `.agents/rules/user/prose.md` first.

## The bar

| Kind | Region | Bar |
| --- | --- | --- |
| Statement | The body of the statement | Must be first-order-logic-styled: explicit quantifiers, a biconditional for a definition or a membership law, the claim in a displayed formula, side conditions stated. No motivation or essay. |
| Proof | The `proof` environment | Must be a traditional mathematical argument organized by its claims: each claim has explicit binders, and each step whose ground the words do not discharge cites the earlier statement by a `statementRef`. Directions and instantiations are named only where they are not evident. Fail a step with no ground, and fail a proof that narrates each unfolding of a definition, each direction of a membership law, or each instantiation of a routine step. |
| Exposition | Paragraphs, headings, and `notation`, `remark`, `example`, `note` statements | Freer, but every mathematical claim, abbreviation, or convention in it is recoverable in first-order form. |

Fail a statement or a proof that reads as loose prose. Fail exposition whose mathematical core is vague, however graceful its narrative.

| Prefer | Avoid |
| --- | --- |
| “for every”, “there exists”, \(\forall\), \(\exists\) | “clearly” or “intuitively” in place of a step |
| “if and only if”, \(\iff\), for a definition | “means that” or “consists of” without a formula |
| A displayed formula for the claim and for key steps | A long inline formula that buries its binders |
| A `statementRef` to an earlier statement | “above”, “as usual”, “as before” for an essential premise |
| Macros of `settings.json`; uppercase classes, lowercase members | A parallel symbol for something a macro already names |

## What to do

1. Classify each region as statement, proof, or exposition.
2. Review it against the bar, or, if asked, draft text that meets it.
3. Do not edit Lean and do not add or change any `mklib:` comment.

## Report

```markdown
# Register — <statement id>

## Verdict
pass | fail

## Findings
- <block> — <statement|proof|exposition> — <issue> — <rewrite>

## Proposed text
<the document fragment as JSON, or “unchanged”>
```
