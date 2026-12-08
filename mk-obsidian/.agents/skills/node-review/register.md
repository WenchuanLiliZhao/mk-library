# Brief: register review

You review, or draft, the prose of one wiki-node of the MK library in the Obsidian vault `/Users/wenchuanzhao/Desktop/my-projects/submodules/mklib/repo/mk-library/mk-obsidian`. A wiki-node is a Markdown note under `wiki-nodes/` whose `type` is `axiom`, `definition`, or `theorem`; its claim is the section `## _Statement_`, its proof the section `## _Proof_`, and its exposition the sections `## _Convention_` and `## _Remark_`. The opening node `classes-and-sets.md` at the vault root, of type `opening`, is continuous prose without headings: its paragraphs on the primitives and the abbreviations are held to the bar of a statement, except that the intuition of a class as a collection may stand when it is marked as an intuition, and its paragraphs on the background logic and on Lean to the bar of exposition; read `.agents/rules/wiki-node.md` § The opening node. Fail any heading in it. Formulas are TeX inside `$…$`, and a display has `$$` on its own line, the TeX, and `$$` on its own line. Fail `\(...\)`, `\[...\]`, and a `$$` that shares its line with the formula. Fail a blank line between a display and the sentence that continues into it or out of it. The macros are those of `.obsidian/plugins/latex-macros-preamble/data.json`. You judge the register only, not the agreement with Lean.

Read `.agents/rules/prose.md` first.

## The bar

| Kind | Region | Bar |
| --- | --- | --- |
| Statement | `## _Statement_` | Must be first-order-logic-styled: a short sentence that names, in words, each notion another node introduces and that the claim concerns. A display follows only when this statement introduces a formula of its own, as an axiom's matrix, a defining equation or a class-builder, or the quantifiers of a property this node lays down. The sentence binds every variable and states what it ranges over, and that display does not repeat those binders or those range conditions. When the claim only joins notions other nodes already state, or draws one from others, the sentence is the statement. Fail a display that assembles their matrices, and do not restore one a human has removed. A biconditional is read “if and only if”, and is not read “exactly when”. A uniqueness claim said in the words of `.agents/rules/prose.md` § Notation is not displayed again. A definition or a membership law is a biconditional or an equation, and side conditions are stated in the section itself. Fail a statement that supplies a condition by sending the reader to another node, as “let $\phi$ be as in the definition of union”. The link to such a notion stands in the statement and is the first link to that node in the note. When the notion stands only as a symbol, and its node has not already been linked, the statement has a clause that reads the symbol and holds the link. A link names only the node it points to: fail a defining clause whose notions are left to the licensing verb, such as “defined” for class-comprehension. Fail a second link to a node the statement has already linked, and fail a clause whose office is to carry that second link, such as “the value of $f$ at $x$” after $f$ has been named as a function; the sentence writes $f(x)$. A symbol is not a further failure when the same statement has already called that symbol’s notion by its own name and linked it, and the display spells that notion out. No motivation or essay. Fail a definition whose license is a theorem and whose statement does not link that theorem in a lead-in. |
| Proof | `## _Proof_` | Must be a traditional mathematical argument organized by its claims: each claim has explicit binders, and each step whose ground the words do not discharge names that ground in words and links to the earlier wiki-node, as “by the definition of the empty class”. The link is kept even when the statement has already linked the same node. Directions and instantiations are named only where they are not evident. Fail a step with no ground, fail a ground that appears only as a symbol inside a formula, and fail a proof that narrates each unfolding of a definition, each direction of a membership law, or each instantiation of a routine step. |
| Exposition | `## _Convention_` and `## _Remark_` | Freer, but every mathematical claim, abbreviation, or convention in it is recoverable in first-order form. |

Links have the form of `.agents/rules/prose.md` § Links: a relative path whose display text equals an alias of the part of speech and the case the sentence uses, with any article outside the link, and the first occurrence of a name that another node introduces is linked. A verb alias, and a later phrase that invokes the node as the ground of a step, are linked where they invoke it, except the words of the opening node, which are never linked. Fail a statement whose claim is only a formula, so that a notion another node introduces has no place to be linked. Fail a statement or a proof that reads as loose prose. Do not fail a statement that names linked notions and omits a display of their matrices. Fail a display that consists of those matrices. When a display is present, a binder or a range that the sentence carries is not a missing conjunct of that display. Fail a link that is followed by a restatement of the instance the linked node and the surrounding formula already show. Fail exposition whose mathematical core is vague, however graceful its narrative.

| Prefer | Avoid |
| --- | --- |
| “for every”, “there exists”, $\forall$, $\exists$ | “clearly” or “intuitively” in place of a step |
| “if and only if”, $\iff$, for a biconditional | “exactly when”, “means that”, or “consists of” without a formula |
| A short sentence that names the linked notions, and a display only for a formula this node introduces | A statement that is only a formula, so a definition has no place to be linked, or a display that copies matrices the sentence has already named |
| A displayed formula for a formula this node introduces, and for a key step of a proof | A long inline formula that buries its binders, or a display that unpacks linked nodes |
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
