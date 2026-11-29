# Prose

This rule states how the pages of this workspace are written: the register of each kind of block, the notation, the structure of proofs and formulas, cross-references, and typography. The page skill of Phereclus states which nodes a document may hold. Pages are written in English.

## Register

| Kind of block | Where | Bar |
| --- | --- | --- |
| Statement | The body of a theory-node | Written in first-order-logic-styled natural language. Quantifiers are explicit, a definition is a biconditional or an equation with `:=`, and the claim stands in a displayed formula where precision matters. Motivation, history, and examples stay outside. |
| Proof | A `proof` environment | Also first-order-logic-styled. Each substantial step says what is instantiated, which direction of a biconditional is used, and which earlier statement is cited. |
| Exposition | Paragraphs and headings between statements, and the statements `notation`, `remark`, `example`, and `note` | Freer: history, motivation, and reading guidance are allowed. Any mathematical claim, abbreviation, or standing convention in it is still stated with explicit binders, biconditionals, or displayed formulas. |

A short lead-in sentence in a statement is allowed; it does not replace the quantified claim. The form “sentence, then a display” is preferred, for instance “In symbols,” followed by a block formula. An expository block is not a substitute for a theory-node.

## Notation

1. A symbol that `settings.json` defines under `notation.macros` is written with that macro, in inline and in block formulas alike. Do not introduce a parallel command or ad hoc formatting.
2. New notation is added to `notation.macros` in `settings.json` first, with a description that states its intent, and is then used. The macros of a notebook's own `notation` are not applied, so they are not used.
3. Sets and classes are both written with `\Class{…}`. The formula `\IsElement(x)` means that `x` is a set, that is, that `x` is an element of some class. In running text, say that `x` is a set, or name the class of which it is an element. Do not use “is an element” as a bare predicate.
4. Class variables are uppercase and members lowercase, as `theory-node.md` states.
5. Once relations are introduced, running text and property clauses write `xRy` for `\Tuple{x, y} \in R`, unless the ordered pair itself is under discussion or a relation is being defined by comprehension as a class of pairs.
6. The names of theories (`\MK`, `\ZF`, …) are macros for formulas only. Running text spells the name out or writes its abbreviation as text, for instance “Morse–Kelley set theory (MK)”.

## Statements, proofs, and formulas

A statement head holds its kind and, optionally, a name in `statementName`, for example the name “Extensionality” of an axiom. The name aids navigation; it is not part of the claim.

A proof is an `environment` of kind `proof` that stands directly after the statement it proves. A proof ends with the inline mark `{ "type": "qed", "attrs": { "kind": "end" } }` at the end of its last paragraph. When a proof falls into substantial steps, such as the two directions of a biconditional or the cases of an induction, the end of each step may carry the mark of kind `step`. When a proof ends with a block formula, a final paragraph holding only the mark follows it.

A displayed formula is a `blockMath`. Text that continues the sentence after a display is a paragraph without `opens`; text that begins a new paragraph after a display has `"opens": true`. A paragraph that follows a paragraph is indented by the editor and needs no attribute. Multi-line derivations use `aligned` inside one `blockMath`.

## Cross-references

A reference to a statement is a `statementRef` whose `target` is its id. The form `full` prints the word and the number, as in “Lemma 1.1.3”; `number` prints the number alone; `name` prints the name. A reference to an axiom uses `full`, and so reads “Axiom n”. Do not write “above” or “below” for a statement that can be referenced. A heading cannot be referenced; refer to it by its title in quotation marks.

## Headings

A heading has level 2 and divides a page into titled stretches. Chapters and sections are pages, not headings.

## Typography

Text nodes hold typeset characters, not TeX input conventions.

| Write | Not |
| --- | --- |
| “double quotation marks” and ‘single’ ones | `"…"`, ``` ``…'' ```, `` `…' ``, or `'…'` |
| The apostrophe ’, as in Kelley’s | `'` |
| The en dash –, as in Morse–Kelley or 1949–1955 | `--` |
| The em dash —, without spaces in running text | `---` |
| An ordinary space | `~`, `\ `, or `\,` in text |
| An `italic` mark | `\emph{…}`, `\textit{…}` |
| An inline formula for mathematics | `$…$` inside a text node |

Formulas keep TeX input: inside `latex`, quotation marks are written as the macros of `settings.json` write them. The library check reports straight quotation marks, TeX quotes and dashes, and leftover TeX commands in text nodes.
