# Prose

This rule states how the pages of this workspace are written: the register of each kind of block, the notation, the structure of proofs and formulas, cross-references, and typography. The page skill of Phereclus states which nodes a document may hold. Pages are written in English.

## Register

| Kind of block | Where | Bar |
| --- | --- | --- |
| Statement | The body of a theory-node | Written in first-order-logic-styled natural language. Quantifiers are explicit, a definition is a biconditional or an equation with `:=`, and the claim stands in a displayed formula where precision matters. Motivation, history, and examples stay outside. |
| Proof | A `proof` environment | Written as a traditional mathematical argument, not as a trace of inferences. Each claim is stated with explicit binders, and each step whose ground the words do not discharge cites the earlier statement it rests on. A direction of a biconditional, or the terms at which a statement is instantiated, are named only where the reader could not see them at once. |
| Exposition | Paragraphs and headings between statements, and the statements `notation`, `remark`, `example`, and `note` | Freer: history, motivation, and reading guidance are allowed. Any mathematical claim, abbreviation, or standing convention in it is still stated with explicit binders, biconditionals, or displayed formulas. |

A short lead-in sentence in a statement is allowed; it does not replace the quantified claim. The form “sentence, then a display” is preferred, for instance “In symbols,” followed by a block formula. An expository block is not a substitute for a theory-node.

## Notation

1. A symbol that `settings.json` defines under `notation.macros` is written with that macro, in inline and in block formulas alike. Do not introduce a parallel command or ad hoc formatting.
2. New notation is added to `notation.macros` in `settings.json` first, with a description that states its intent, and is then used. The macros of a notebook's own `notation` are not applied, so they are not used.
3. Sets and classes are both written with `\Class{…}`. The formula `\IsElement(x)` means that `x` is a set, that is, that `x` is an element of some class. In running text, say that `x` is a set, or name the class of which it is an element. Do not use “is an element” as a bare predicate.
4. Class variables are uppercase and members lowercase, as `theory-node.md` states.
5. Once relations are introduced, running text and property clauses write `xRy` for `\Tuple{x, y} \in R`, unless the ordered pair itself is under discussion or a relation is being defined by comprehension as a class of pairs.
6. Once the value of a function is introduced, a clause that names what a function \(f\) assigns to an element \(x\) of its domain is written \(y = f(x)\). This takes the place of both `\Tuple{x,y} \in f` and the infix of the preceding clause. The membership `\Tuple{x,y} \in f` is kept when it clarifies that equation or a class of pairs, and when two pairs are compared, as in the clauses that say that a class is a function or that it is injective.
7. The names of theories (`\MK`, `\ZF`, …) are macros for formulas only. Running text spells the name out or writes its abbreviation as text, for instance “Morse–Kelley set theory (MK)”.

## Statements, proofs, and formulas

A statement head holds its kind and, optionally, a name in `statementName`, for example the name “Extensionality” of an axiom. The name aids navigation; it is not part of the claim.

A proof is an `environment` of kind `proof` that stands directly after the statement it proves. A proof ends with the inline mark `{ "type": "qed", "attrs": { "kind": "end" } }` at the end of its last paragraph. When a proof falls into substantial steps, such as the two directions of a biconditional or the cases of an induction, the end of each step may carry the mark of kind `step`. When a proof ends with a block formula, a final paragraph holding only the mark follows it.

A proof is organized by its claims. It may open with one sentence that states the idea; each part then says what it shows and gives the reason. A membership law that the proof uses repeatedly is stated once and is afterwards invoked by name, as in “by the description of \(G\)”. A routine argument, such as the two inclusions that precede an appeal to extensionality, is written as briefly as its content allows. A side condition, such as that a pair is a set, is mentioned where it does work.

When the theory-node is linked to Lean, its proof follows the argument of the Lean proof: the same constructions, the intermediate claims of the helper lemmas, and an order compatible with their dependence. It does not follow the tactics. No sentence corresponds to a single `obtain`, `.mp`, or `.mpr`, and an unfolding of a definition is not narrated. A simplification or an intuitive wording, as `.agents/skills/user/writing/config/proof.md` allows, may compress several Lean steps into one sentence; it does not replace a construction or an intermediate claim of the Lean proof by another argument. When a clearer argument would take another route, ask the human whether the page or the Lean should change.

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
