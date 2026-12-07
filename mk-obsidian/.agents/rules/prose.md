# Prose

This rule states how the notes of this vault are written: the register of each kind of passage, the notation, the structure of proofs and formulas, links, and typography. Notes are Markdown, read in Obsidian, and written in English. The sections of a wiki-node are fixed by `wiki-node.md`.

## Register

| Kind of passage | Where | Bar |
| --- | --- | --- |
| Statement | `## _Statement_` of a wiki-node | Written in first-order-logic-styled natural language. The claim is first said in a short sentence that names, in words, the notions it concerns, and the same claim is then displayed, with explicit quantifiers. The sentence is what a reader can read, and it is where a name another node introduces is linked; a formula does not provide that place. A definition is a biconditional or an equation with `:=`. Motivation, history, and examples stay outside. The defining equation does not repeat an existence claim that `## _Existence_` narrates. |
| Existence | `## _Existence_` of a definition | Written as a traditional mathematical argument, in the register of a proof. It narrates the argument of the existence module listed in `lean`, and it does not state the existence as a claim of its own. A sentence such as “There is a class with no members”, placed before the argument, is not written. It does not narrate tactics, and it does not repeat the defining equation. |
| Proof | `## _Proof_` of a wiki-node | Written as a traditional mathematical argument, not as a trace of inferences. Each claim is stated with explicit binders, and each step whose ground the words do not discharge links to the wiki-node it rests on. The ground is named in words, as “by the definition of the empty class”, so that the link has a place; the membership law or the equation the argument then uses may be displayed. A direction of a biconditional, or the terms at which a statement is instantiated, are named only where the reader could not see them at once. Beside a link to another wiki-node, those terms are not restated when the surrounding formula already shows the instance; § Links states the case. |
| Exposition | `## _Notation_` and `## _Remark_` of a wiki-node, and the notes of `discussions/` | Freer: history, motivation, and reading guidance are allowed. Any mathematical claim, abbreviation, or standing convention in it is still stated with explicit binders, biconditionals, or displayed formulas. |

The sentence does not replace the display, and the display does not replace the sentence. The sentence states the claim in words and names each notion that another node introduces; the display states the same claim with its quantifiers. The two are joined by “i.e.,” or by “In symbols,”, and no blank line stands between that sentence and the display. The specimen is the statement that the empty class is a subclass of every class:

```markdown
The [[empty-class|empty class]] is a subclass of every class; i.e.,
$$
\forall X\, (\emptyset \subseteq X).
$$
```

A sentence of this length is enough. It is not an occasion for motivation or for a second statement of the claim. Exposition is not a substitute for a wiki-node. A name that the same node is introducing, such as the _empty class_ in its own definition, is written in italics and is not a link to that node.

## Notation

The notation of the vault is the list `macros` in `.obsidian/plugins/latex-macros-preamble/data.json`. Each entry holds `name`, `definition`, `previewTex`, and `usage`; the plugin makes every entry available to the formulas of every note. That file is the only source of notation, and an update of the plugin leaves it in place.

1. A symbol that the list defines is written with its macro, in inline and in displayed formulas alike, and is used as its `usage` states; read the `usage` before the first use of a macro. Do not introduce a parallel command or ad hoc formatting.
2. Apart from the macros, a formula contains only the standard commands that the library check admits, listed under `notation.standardCommands` in `.agents/skills/library-check/config/spec.json`, and the environments listed beside them. Font and class commands such as `\mathbb`, `\mathrm`, `\mathcal`, `\operatorname`, and `\mathrel`, escaped braces, and angle brackets are never written directly; each of them either stands inside a macro or is not yet notation of the vault. A note defines no macro of its own: `\newcommand`, `\def`, and their kin are not used.
3. Only the human adds, renames, or changes an entry of the list, and only the human extends the standard commands of the check. An agent that needs a symbol the list lacks, or meets one in a source, does not invent it. It proposes to the human a name, a definition, and a `usage`, and writes the formula only after the human has added the entry. Until then the agent either says the matter in words or leaves the formula out and reports the gap.
4. Sets and classes are both written with `\Class{…}`. The formula `\IsElement(x)` means that `x` is a set, that is, that `x` is an element of some class. In running text, call `x` a set when the claim is this property. When the verb is “belongs to”, or the sentence places an object in a class, call that object an element of the class; the same word is used when a class is said to consist of those objects. Do not use “is an element” as a bare predicate.
5. Class variables are uppercase and members lowercase, as `wiki-node.md` states.
6. Once relations are introduced, running text and property clauses write `xRy` for `\Tuple{x, y} \in R`, unless the ordered pair itself is under discussion or a relation is being defined by comprehension as a class of pairs.
7. Once the value of a function is introduced, a clause that names what a function $f$ assigns to an element $x$ of its domain is written $y = f(x)$. This takes the place of both `\Tuple{x,y} \in f` and the infix of the preceding clause. The membership `\Tuple{x,y} \in f` is kept when it clarifies that equation or a class of pairs, and when two pairs are compared, as in the clauses that say that a class is a function or that it is injective.
8. The names of theories (`\MK`, `\ZF`, …) are macros for formulas only. Running text spells the name out or writes its abbreviation as text, for instance “Morse–Kelley set theory (MK)”.

## Statements, proofs, and formulas

Every formula is wrapped in `$` or `$$`, and in no other delimiter. `\(...\)` and `\[...\]` are not used.

An inline formula stays in the line, as `$x \in Y$`. A displayed formula has `$$` on a line of its own, the TeX, and `$$` on a line of its own. When the display continues the preceding sentence, or the sentence continues after the display, no blank line stands between that text and the `$$` line:

```markdown
In symbols,
$$
x \in Y,
$$
where $Y$ is a class.
```

A display on one line is not used:

```markdown
$$ x \in Y $$
```

Multi-line derivations use `aligned` inside one such display. A blank line stands before the display only when the display opens a new paragraph, and after it only when a new paragraph or a heading follows.

The proof of a wiki-node is its `## _Proof_` section, and the section ends where the proof ends; no end mark is written. When a proof falls into substantial steps, such as the two directions of a biconditional or the cases of an induction, each step opens a paragraph that names it, as in “($\Rightarrow$)”.

A proof is organized by its claims. It may open with one sentence that states the idea; each part then says what it shows and gives the reason. A membership law that the proof uses repeatedly is stated once and is afterwards invoked by name, as in “by the description of $G$”. A routine argument, such as the two inclusions that precede an appeal to extensionality, is written as briefly as its content allows. A side condition, such as that a pair is a set, is mentioned where it does work.

The proof of a wiki-node follows the argument of its Lean proof: the same constructions, the intermediate claims of the helper lemmas, and an order compatible with their dependence. It does not follow the tactics. No sentence corresponds to a single `obtain`, `.mp`, or `.mpr`, and an unfolding of a definition is not narrated. A simplification or an intuitive wording, as `.agents/skills/writing/config/proof.md` allows, may compress several Lean steps into one sentence; it does not replace a construction or an intermediate claim of the Lean proof by another argument. When a clearer argument would take another route, ask the human whether the note or the Lean should change.

## Links

Every link in the vault is a wikilink of the form `[[path|text]]`, with both parts present.

1. The path is the path of the target note relative to the directory of the note that holds the link, without the extension `.md`. A note in the same directory is reached by its filename alone; a note elsewhere is reached through `../` and directory names. A path from the vault root, a leading `./` or `/`, and the extension `.md` are not written. This is the form that Obsidian writes under its setting `newLinkFormat: relative`.
2. The text is always written, even when it equals the filename. When the target is a wiki-node, the text is exactly one of its aliases, in the part of speech and the case that the sentence uses. An article the sentence needs stands outside the link, so the lowercase noun is written `the [[axiom-of-extensionality|axiom of extensionality]]`. A verb inside a sentence takes the lowercase form of that verb, as `We [[axiom-schema-of-class-comprehension|define]]`. In a review file the text is the first alias, and no article is added.
3. A heading of a note is linked, when necessary, as `[[path#heading|text]]`.

From `wiki-nodes/set-theory/russells-paradox.md`, for instance, the node `wiki-nodes/set-theory/axiom-schema-of-class-comprehension.md` is linked as `[[axiom-schema-of-class-comprehension|define]]`. From `review/set-theory.md`, the node of Russell’s paradox is linked as `[[../wiki-nodes/set-theory/russells-paradox\|Russell’s Paradox]]`. The bar is escaped because the link stands in a table cell.

The first occurrence in a note of a name that another wiki-node introduces, in running text, is a link to that node, and a word inside a formula is never linked. The sentence is therefore written so that the name stands in words. A statement or a proof that leaves the notion only inside a formula has no place to attach the link. A later occurrence of the same name is not linked, except where the sentence invokes that node as the ground of a step, as “by the definition of the [[empty-class|empty class]]”, or uses a verb alias to invoke the node. The same verb used for some other act is not a link. The words that the opening node defines, such as class, member, set, proper class, and subclass, are the exception: every reader has read that node first, so they are not linked, and no note links to the opening node. Notes are not numbered, so a reference never prints a number. An axiom or a famous theorem is cited by its ordinary name, and that name is the link, as in “by the [[axiom-of-extensionality|axiom of extensionality]]”. Do not write “above” or “below” for a node that can be linked.

A sentence that links to another wiki-node does not, beside the link, restate what that node already states, once the surrounding formula shows the instance. The parameters of the application are of this kind. The statement of Russell’s paradox therefore reads `We [[axiom-schema-of-class-comprehension|define]] $R := \Class{x : x \notin x}$.` The clause “with $n = 0$ and $\phi(x) := x \notin x$” is not added. The class-builder already exhibits that instance, and the linked node states how the schema is applied.

## Headings

The headings of a wiki-node are those that `wiki-node.md` fixes. The italic h2 headings `## _…_` mark the structured sections of a node of type `axiom`, `definition`, or `theorem`, and no other note uses them; the opening node has no headings. The headings of a review file are those that `review.md` fixes.

## Typography

Text outside formulas holds typeset characters, not TeX input conventions.

| Write | Not |
| --- | --- |
| “double quotation marks” and ‘single’ ones | `"…"`, ``` ``…'' ```, `` `…' ``, or `'…'` |
| The apostrophe ’, as in Kelley’s | `'` |
| The en dash –, as in Morse–Kelley or 1949–1955 | `--` |
| The em dash —, without spaces in running text | `---` |
| An ordinary space | `~`, `\ `, or `\,` in text |
| Italics, `_…_` | `\emph{…}`, `\textit{…}` |
| An inline formula in `$…$`, a display with `$$` on its own lines, and no blank line where the sentence continues | `\(...\)`, `\[...\]`, Unicode symbols, TeX outside `$…$`, `$$` on the same line as the formula, or a blank line between a display and the sentence it continues |

Bold is not used in running text. Inside a formula, quotation marks are written as the macros write them. The library check reports straight quotation marks, TeX quotes and dashes, leftover TeX commands in text, a formula delimiter other than `$` and `$$` on its own line, and a blank line between a display and the sentence it continues.
