# Brief: register review

You review, or draft, the prose of one wiki-node of the MK library in the Obsidian vault `/Users/wenchuanzhao/Desktop/my-projects/submodules/mklib/repo/mk-library/mk-obsidian`. A wiki-node is a Markdown note under `wiki-nodes/` whose `type` is `axiom`, `definition`, or `theorem`; its claim is the section `## _Statement_`, its existence proof the section `## _Existence_`, its proof the section `## _Proof_`, and its exposition the sections `## _Notation_` and `## _Remark_`. The opening node `classes-and-sets.md` at the vault root, of type `opening`, is continuous prose without headings: its paragraphs on the primitives and the abbreviations are held to the bar of a statement, except that the intuition of a class as a collection may stand when it is marked as an intuition, and its paragraphs on the background logic and on Lean to the bar of exposition; read `.agents/rules/wiki-node.md` § The opening node. Fail any heading in it. Formulas are TeX inside `$…$`, and a display has `$$` on its own line, the TeX, and `$$` on its own line. Fail `\(...\)`, `\[...\]`, and a `$$` that shares its line with the formula. Fail a blank line between a display and the sentence that continues into it or out of it. The macros are those of `.obsidian/plugins/latex-macros-preamble/data.json`. You judge the register only, not the agreement with Lean.

Read `.agents/rules/prose.md` first.

## The bar

| Kind | Region | Bar |
| --- | --- | --- |
| Statement | `## _Statement_` | Must be first-order-logic-styled: a short sentence that names, in words, each notion another node introduces and that the claim concerns, then the same claim in a displayed formula, with explicit quantifiers, a biconditional for a definition or a membership law, and side conditions stated. The sentence is where that notion is linked. No motivation or essay. A defining equation does not repeat the existence claim. |
| Existence | `## _Existence_` | Held to the bar of a proof. It narrates the argument of the existence module and does not state the existence as a claim of its own. Fail a sentence such as “There is a class with no members” placed before the argument. Fail a definition that lists an existence module and has no such section, and fail a section that repeats the defining equation or narrates tactics. |
| Proof | `## _Proof_` | Must be a traditional mathematical argument organized by its claims: each claim has explicit binders, and each step whose ground the words do not discharge names that ground in words and links to the earlier wiki-node, as “by the definition of the empty class”. The link is kept even when the statement has already linked the same node. Directions and instantiations are named only where they are not evident. Fail a step with no ground, fail a ground that appears only as a symbol inside a formula, and fail a proof that narrates each unfolding of a definition, each direction of a membership law, or each instantiation of a routine step. |
| Exposition | `## _Notation_` and `## _Remark_` | Freer, but every mathematical claim, abbreviation, or convention in it is recoverable in first-order form. |

Links have the form of `.agents/rules/prose.md` § Links: a relative path whose display text equals an alias of the part of speech and the case the sentence uses, with any article outside the link, and the first occurrence of a name that another node introduces is linked. A verb alias, and a later phrase that invokes the node as the ground of a step, are linked where they invoke it, except the words of the opening node, which are never linked. Fail a statement whose claim is only a formula, so that a notion another node introduces has no place to be linked. Fail a statement or a proof that reads as loose prose, and fail a sentence that says more than the display. Fail a link that is followed by a restatement of the instance the linked node and the surrounding formula already show. Fail exposition whose mathematical core is vague, however graceful its narrative.

| Prefer | Avoid |
| --- | --- |
| “for every”, “there exists”, $\forall$, $\exists$ | “clearly” or “intuitively” in place of a step |
| “if and only if”, $\iff$, for a definition | “means that” or “consists of” without a formula |
| A short sentence that names the notion, then the same claim displayed | A statement that is only a formula, so a definition has no place to be linked |
| A displayed formula for the claim and for key steps | A long inline formula that buries its binders |
| A link to an earlier wiki-node | “above”, “as usual”, “as before” for an essential premise |
| The macros of the vault; uppercase classes, lowercase members | A parallel symbol for something a macro already names |
| “element” when an object belongs to a class or lies in one; “set” for $\IsElement(x)$ | “set” as the name of what belongs to a named class |

## What to do

1. Classify each region as statement, proof, or exposition.
2. Review it against the bar, or, if asked, draft text that meets it.
3. Do not edit Lean, and do not change the `lean` field or `drafted`, `ready`, `reviewed`, or `published`.

## Report

```markdown
# Register — <path of the note>

## Verdict
pass | fail

## Findings
- <block> — <statement|proof|exposition> — <issue> — <rewrite>

## Proposed text
<the Markdown fragment, or “unchanged”>
```
