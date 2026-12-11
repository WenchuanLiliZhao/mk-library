# Prose

This rule states how the notes of this vault are written: the register of each kind of passage, the notation, the structure of proofs and formulas, links, and typography. Notes are Markdown, read in Obsidian, and written in English. The sections of a wiki-node are fixed by `wiki-node.md`.

## Register

| Kind of passage | Where | Bar |
| --- | --- | --- |
| Statement | `## _Statement_` of a wiki-node | Written in first-order-logic-styled natural language. The claim is first said in a short sentence that names, in words, the notions it concerns. A display follows when this statement introduces a formula of its own: the matrix of an axiom, a defining equation or a class-builder, or the quantifiers of a property this node lays down. The sentence binds every variable and states what it ranges over; that display is the matrix and does not repeat those binders or those range conditions. When the claim only joins notions that other nodes already state, or draws one such notion from others, the sentence names those notions and does not display their matrices. The sentence is what a reader can read, and it is where a name another node introduces is linked; a formula does not provide that place. A definition is a biconditional or an equation with `:=`. A biconditional is read “if and only if”, and is not read “exactly when”. Every condition the statement uses is written in the section: what each variable ranges over, what each formula may contain, and what each abbreviation written there means. Such a condition is not left to another node. A uniqueness claim that the sentence says by “at most one”, or by “there exists a unique” or “the unique”, is not displayed again; § Notation states the two ways. Motivation, history, and examples stay outside. |
| Proof | `## _Proof_` of a wiki-node | Written as a traditional mathematical argument, not as a trace of inferences. Each claim is stated with explicit binders, and each step whose ground the words do not discharge links to the wiki-node it rests on. The ground is named in words, as “by the definition of the empty class”, so that the link has a place; the membership law or the equation the argument then uses may be displayed. A direction of a biconditional, or the terms at which a statement is instantiated, are named only where the reader could not see them at once. Beside a link to another wiki-node, those terms are not restated when the surrounding formula already shows the instance; § Links states the case. |
| Exposition | `## _Convention_` and `## _Remark_` of a wiki-node, and the notes of `discussions/` | Freer: history, motivation, and reading guidance are allowed. Any mathematical claim, abbreviation, or standing convention in it is still stated with explicit binders, biconditionals, or displayed formulas. |

A display is the formula this statement introduces. It is not a copy of formulas that other nodes have already stated. The sentence names each notion that another node introduces. When a display is present, a binder or a range that the sentence has already given is not written again in it, the two are joined by “i.e.,” or by “In symbols,”, and no blank line stands between that sentence and the display. A display that only assembles the matrices of notions the sentence has named is not written, and one that a human has removed is not restored. The specimen of a display that belongs is the statement that the empty class is a subclass of every class:

```markdown
Let $X$ be a class. The [[empty-class|empty class]] is a subclass of $X$; i.e.,
$$
\emptyset \subseteq X.
$$
```

A sentence of this length is enough. It is not an occasion for motivation or for a second statement of the claim. Exposition is not a substitute for a wiki-node. A name that the same node is introducing, such as the _empty class_ in its own definition, is written in italics and is not a link to that node.

A notion that another wiki-node introduces, and that the statement uses, is linked in the statement, in running text, and that link is the first link to the node in the note. When the sentence of the claim can say the name, the name is the link. When the notion stands only as a symbol, the statement adds a clause that reads the symbol and holds the link:

```markdown
For classes $X$ and $Y$, if $X \subseteq Y$, then $\Power{X} \subseteq \Power{Y}$, where $\Power{Z}$ is the [[power-class|power class]] of $Z$ for each class $Z$.
```

The form preferred when the words will bear the name is the specimen above: the sentence names the notion, and the display states the claim. A link names only the node it points to. The verb that licenses a definition, such as “defined” for the axiom schema of class-comprehension, licenses the class-builder; each notion another node introduces, and that stands in the defining clause, is linked in the statement on its own. A node is linked once for the notion the sentence is using. A further name that the same node introduces is not linked again, and a clause is not written in order to give that name a place. The value of a function is of this kind once the function has been named and linked: the sentence writes $f(x)$, and it does not add “the value of $f$ at $x$” in order to link the function node again. The domain, the range, the image, and the inverse of a relation are of this kind once the relation has been named and linked. A symbol is likewise left unglossed when the same statement has already called that symbol’s notion by its own name and linked it, and the display spells that notion out. When a sentence calls $f$ a function, links that word, and writes $f \subseteq X \times Y$, the Cartesian product in that formula needs no clause and no link of its own. The words and symbols of the opening node are not linked. A later section may link the same node where a step rests on it; that link does not take the place of the one in the statement.

## Notation

This section fixes the macros of formulas. It is not the section `## _Convention_` of a wiki-node, which records a notation, an eliminable shorthand, or an appellation that belongs with one node, as `wiki-node.md` states.

The notation of the vault is the list `macros` in `.obsidian/plugins/latex-macros-preamble/data.json`. Each entry holds `name`, `definition`, `previewTex`, and `usage`; the plugin makes every entry available to the formulas of every note. That file is the only source of notation, and an update of the plugin leaves it in place.

1. A symbol that the list defines is written with its macro, in inline and in displayed formulas alike, and is used as its `usage` states; read the `usage` before the first use of a macro. Do not introduce a parallel command or ad hoc formatting.
2. Apart from the macros, a formula contains only the standard commands that the library check admits, listed under `notation.standardCommands` in `.agents/skills/library-check/config/spec.json`, and the environments listed beside them. The alphabet commands `\mathcal`, `\mathscr`, `\mathfrak`, `\mathbb`, `\mathbf`, `\mathrm`, `\mathsf`, and `\mathit` are among them, so a letter may be set in another typeface, as $\mathcal{A}$ for a class of classes. They set single letters only: a name of more than one letter, as `\mathrm{Min}`, is a symbol that the list lacks, and rule 3 governs it. Where a macro already denotes the symbol, rule 1 governs and the macro is written: `\mathcal{P}(x)` becomes `\Power{x}`, and the check reports the direct form. Escaped braces and angle brackets are not written directly; they stand inside `\Class` and `\Tuple`. A note defines no macro of its own: `\newcommand`, `\def`, and their kin are not used.
3. Only the human adds, renames, or changes an entry of the list, and only the human extends the standard commands of the check. An agent that needs a symbol the list lacks, or meets one in a source, does not invent it. It proposes to the human a name, a definition, and a `usage`, and writes the formula only after the human has added the entry. Until then the agent either says the matter in words or leaves the formula out and reports the gap.
4. Sets and classes are both written with `\Class{…}`. The formula `\IsElement(x)` means that `x` is a set, that is, that `x` is an element of some class. In running text, call `x` a set when the claim is this property. When the verb is “belongs to”, or the sentence places an object in a class, call that object an element of the class; the same word is used when a class is said to consist of those objects. Do not use “is an element” as a bare predicate.
5. Class variables are uppercase and members lowercase, as `wiki-node.md` states.
6. Once relations are introduced, running text and property clauses write `xRy` for `\Tuple{x, y} \in R`, unless the ordered pair itself is under discussion or a relation is being defined by comprehension as a class of pairs.
7. Once the value of a function is introduced, a clause that names what a function $f$ assigns to an element $x$ of its domain is written $y = f(x)$. This takes the place of both `\Tuple{x,y} \in f` and the infix of the preceding clause. When the function is an operation, in the sense the convention of the function node states, the value at a pair is written $x f y$. Injectivity is this clause: for elements $x$ and $x'$ of the domain, $f(x) = f(x')$ implies $x = x'$. The membership `\Tuple{x,y} \in f` is kept when the clause defines that value, when it says that a class is a function, when a class of pairs is defined by comprehension, and when the clause cites a relation whose own definition is that membership, such as composition, the inverse relation, restriction, image, domain, or range.
8. The names of theories (`\MK`, `\ZF`, …) are macros for formulas only. Running text spells the name out or writes its abbreviation as text, for instance “Morse–Kelley set theory (MK)”.
9. A uniqueness claim that is the whole of a property, and that the sentence has already said by “at most one”, or by “there exists a unique” or “the unique”, is not displayed again. A definition of an object as the unique set with a property is said in words in the same way. A defining equation or a class-builder is displayed as § Register states. The quantifiers of a uniqueness claim are displayed when the passage discusses or cites that formal statement. When the claim is that there is at most one such object, the sentence says “at most one”. When existence is already in force, or the claim itself includes existence, the sentence says “there exists a unique” or “the unique”. The single-valuedness of a function is of the first kind. A function between a class $X$ and a class $Y$ whose domain is $X$, and the value of a function at an element of its domain, are of the second kind.
10. A relation or a function stands between two classes; it is never said to go from one to the other. For classes $X$ and $Y$, a relation between $X$ and $Y$ is a subclass of $X \times Y$, and the class named first is the first factor, so the two are not exchanged. The phrases “from … to” and “from … onto” are not used of a relation, a function, or a bijection, and $f : X \to Y$ is not written. A function between $X$ and $Y$ need not have domain $X$; where a claim needs that, the sentence says “whose domain is $X$”, and a proof that concludes it proves the domain equation. A phrase that gives a visual image, as “$f$ maps $\mathbb{R}^3$ into $\mathbb{R}^2$”, stands only in a remark, and the human writes it.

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

In a proof that an agent writes, each intermediate claim at the top level of the Lean proof that the proof states, a `have`, a helper lemma, or a case, opens its own paragraph with a bold sentence that states the claim and nothing else, as in `**Claim: The union $f \cup g$ is a [[function|function]].**`. Its reason or its proof follows in the same paragraph, after the bold sentence; a sentence of the form “Since $A$, the theorem gives $B$” becomes the claim “$B$” followed by its reason. A construction, a membership law, the conclusion of the theorem, and a step inside the proof of a claim, a nested `have` among them, are not set in bold. Claim sentences are needed only in a longer proof, one that states three or more such claims; a shorter proof is written without them. Claim sentences that the human has added, changed, or removed stay as the human left them.

## Links

Every link in the vault is a wikilink of the form `[[path|text]]`, with both parts present.

1. The path is the path of the target note relative to the directory of the note that holds the link, without the extension `.md`. A note in the same directory is reached by its filename alone; a note elsewhere is reached through `../` and directory names. A path from the vault root, a leading `./` or `/`, and the extension `.md` are not written. This is the form that Obsidian writes under its setting `newLinkFormat: relative`.
2. The text is always written, even when it equals the filename. When the target is a wiki-node, the text is exactly one of its aliases, in the part of speech and the case that the sentence uses. An article the sentence needs stands outside the link, so the lowercase noun is written `the [[axiom-of-extensionality|axiom of extensionality]]`. A verb inside a sentence takes the lowercase form of that verb, as `We [[axiom-schema-of-class-comprehension|define]]`. In a review file the text is the first alias, and no article is added.
3. A heading of a note is linked, when necessary, as `[[path#heading|text]]`.

From `wiki-nodes/set-theory/russells-paradox.md`, for instance, the node `wiki-nodes/set-theory/axiom-schema-of-class-comprehension.md` is linked as `[[axiom-schema-of-class-comprehension|define]]`. From `review/set-theory.md`, the node of Russell’s paradox is linked as `[[../wiki-nodes/set-theory/russells-paradox|Russell’s Paradox]]`. In a review item the bar is written `|`.

The first occurrence in a note of a name that another wiki-node introduces, in running text, is a link to that node, and a word inside a formula is never linked. The sentence is therefore written so that the name stands in words. A statement or a proof that leaves the notion only inside a formula has no place to attach the link. When the statement uses the notion, that first link stands in the statement; if the sentence of the claim does not name it, a clause of the statement reads the symbol, as § Register states. Once that node has been linked, a further name it introduces does not receive a clause or a second link; § Register states the case of the value $f(x)$. A later occurrence of the same name is not linked, except where the sentence invokes that node as the ground of a step, as “by the definition of the [[empty-class|empty class]]”, or uses a verb alias to invoke the node. The same verb used for some other act is not a link. The words that the opening node defines, such as class, member, set, proper class, subclass, and subset, are the exception: every reader has read that node first, so they are not linked, and no note links to the opening node. Notes are not numbered, so a reference never prints a number. An axiom or a famous theorem is cited by its ordinary name, and that name is the link, as in “by the [[axiom-of-extensionality|axiom of extensionality]]”. Do not write “above” or “below” for a node that can be linked.

A sentence that links to another wiki-node does not, beside the link, restate what that node already states, once the surrounding formula shows the instance. The parameters of the application are of this kind. The statement of Russell’s paradox therefore reads `We [[axiom-schema-of-class-comprehension|define]] $R := \Class{x : x \notin x}$.` The clause “with $n = 0$ and $\phi(x) := x \notin x$” is not added. The class-builder already exhibits that instance, and the linked node states how the schema is applied. A definition by the class-builder invokes the schema in the same way, as `the empty class $\emptyset$ is [[axiom-schema-of-class-comprehension|defined]] by`, and a definition whose license is a theorem links that theorem in its lead-in, as `wiki-node.md` § What licenses a definition states.

The conditions under which the present statement is made stand apart from that restraint. They are written in the statement: what each variable ranges over, what each formula may contain, and what each abbreviation written there means. This holds even when another node lays down the same conditions for a claim of its own. The statement does not read “let $\phi(X)$ and $E(X)$ be as in the definition of the union”.

## Headings

The headings of a wiki-node are those that `wiki-node.md` fixes. The italic h2 headings `## _…_` mark the structured sections of a node of type `axiom`, `definition`, or `theorem`. The opening node has no headings. The headings of a review file are those that `review.md` fixes. Once the human has confirmed the question, a discussion uses `## _chat_` and `## _decision_`, and the h4 speaker headings under the first. Until then the note holds only the proposed question. `discussions/AGENTS.md` fixes both.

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

Bold is not used in running text, except for the claim sentences of a proof that § Statements, proofs, and formulas describes. Inside a formula, quotation marks are written as the macros write them. The library check reports any other bold, straight quotation marks, TeX quotes and dashes, leftover TeX commands in text, a formula delimiter other than `$` and `$$` on its own line, and a blank line between a display and the sentence it continues.
