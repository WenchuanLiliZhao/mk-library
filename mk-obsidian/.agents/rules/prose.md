# Prose

This rule states how the notes of this vault are written. Notes are Markdown, read in Obsidian, and written in English. The sections of a wiki-node are fixed by `wiki-node.md`.

The rule has two parts. § Requirements binds every passage, whoever wrote it, and a review or a check fails a passage that departs from it. Its purpose is that a note never misleads its reader about what the Lean proves or about how the Lean proves it, and that the vault stays mechanically sound. § Default style binds the drafts of an agent. A passage that the human has written or revised, as `wiki-node.md` § Revisions by the human states, is not judged by § Default style: a departure from it in such a passage is not a finding, is not reported, and is not repaired. An agent that drafts beside such a passage may follow the wording of the human instead of § Default style. A todo block and an issue block are not passages, as `wiki-node.md` § Blocks states.

## Requirements

### Agreement with Lean

1. The statement of a wiki-node makes the claim of the main declarations of its modules, as `wiki-node.md` § Coverage states. How a class is declared is read in `wiki-nodes/opening.md` § Declaration, and how a variable is declared together with a notion is read in the `## _Declaration_` of the node of that notion; this rule states neither. Every other condition the statement uses is written in the section: what each variable ranges over, what each formula may contain, and what each abbreviation written there means. No other such condition is left to another node. A definition writes its defining clause.
2. The proof of a wiki-node follows the argument of its Lean proof: the same constructions, the intermediate claims of the helper lemmas, and an order compatible with their dependence. It follows the argument, not the tactics. The section `## _Verification_` of a definition is such a proof: each of its parts follows the ground and the Lean proof that `wiki-node.md` § Verification assigns to that part, and this item and items 3 to 5 hold for it as for `## _Proof_`.
3. A paragraph may read a step in words, join several steps of the Lean proof in one sentence, or leave out a step. It does not depart from the path of the Lean proof. A departure is a different construction, a different intermediate claim, a claim stronger or weaker than the one the Lean proof establishes at that point, or a ground of a step on which the Lean proof does not rest. A departure fails the passage whoever wrote it.
4. When a paragraph leaves out or joins a part of the Lean proof, the note records the correspondence as § Correspondence comments states. An omission, a joining of steps, or a shorter wording that the comment restores is not a departure.
5. A step that is read off a definition or a shape, and that no statement in force underwrites, is handled as `.agents/skills/writing/config/proof.md` states.
6. When a clearer argument would take another route, ask the human whether the note or the Lean should change.

### Correspondence comments

A statement or a proof is written as a mathematics book is written, not as a line-by-line counterpart of its Lean proof. Readability is a sufficient reason for a paragraph to simplify; it is stated here once, and no comment in a module repeats it. The paragraph still follows the argument of the Lean proof, as § Agreement with Lean states, and what it simplifies is stated in full in the correspondence comment.

A correspondence comment is an Obsidian comment that follows such a paragraph of `## _Statement_`, `## _Verification_`, or `## _Proof_`, either on the next line or after one blank line. Its opening `%%` and its closing `%%` stand on lines of their own, and the first line between them is the sentence “This comment belongs to the nearest paragraph above, and what follows states that paragraph in full.” A blank line follows that sentence, and the rest of the comment is written after the blank line. That sentence is the pointer. It fixes the paragraph the comment belongs to: the nearest paragraph above the comment, a display that ends it included. When the comment also concerns an earlier paragraph, the text after the blank line names that paragraph.

The text after the blank line states the argument of that paragraph in full: every step that the paragraph reads in words, joins, or leaves out is written out, along the same path. It is written as mathematics, in the wording its author prefers, and § Default style does not apply to it. It is not a trace of the formal proof and narrates no tactic; it may name a Lean declaration where that locates a step. `wiki-nodes/set-theory/power-class-equals-the-universe.md` is the instance.

```markdown
%%
This comment belongs to the nearest paragraph above, and what follows states that paragraph in full.

The argument of the paragraph, stated in full.
%%
```

An Obsidian comment in a wiki-node is a correspondence comment. A comment that stands inside a todo block or an issue block is not one, as `wiki-node.md` § Blocks states. A comment of any other kind, an HTML comment among them, is not written there.

1. The comment states the same argument as the paragraph, without its simplifications. It does not take another path. A simplification that leaves the path is repaired in the paragraph.
2. The human writes a correspondence comment, or an agent writes it at the human’s request, for a paragraph that the human has written or revised. An agent does not write one to excuse a paragraph of its own drafting; a draft of an agent states the argument in the paragraph.
3. A paragraph under a correspondence comment is a passage revised by the human, as `wiki-node.md` § Revisions by the human states. A review reads the comment together with the paragraph.
4. A change to the paragraph, or to the argument the comment records, updates the comment in the same change, so that it remains true.
5. When the human keeps a paragraph against a finding, as `reports.md` states, the comment records that decision in one further sentence after the argument. The sentence names the finding and the date, and a later review does not report that finding again.

A review of agreement weighs a comment in this order. First it judges whether the argument in the comment follows the Lean proof, as § Agreement with Lean states. Then it judges whether the simplifications of the paragraph outside depart from the path of that argument. A paragraph with no correspondence comment is judged alone, and that paragraph carries the argument in full.

The library check verifies the form and the place of a correspondence comment. It reads the prose after the pointer only for the punctuation of § Typography, and it reports that punctuation as a warning.

### Scope of a variable

A variable is in force only in the wiki-node that declares it. This holds for a variable of the theory and for a variable of the metalanguage alike, such as a letter for a formula, a letter for a class-valued expression, an index, or the number of the variables of a schema. A passage of another node that needs such a variable declares it anew. A word that a node defines through a variable of its own, so that its sense depends on that variable, is in force only in that node in the same way, and another node does not use it to describe what it cites. A name, an alias, or a notation that a node introduces for a notion is not a variable; it is linked and written as § Links states.

A passage that cites an axiom schema or a theorem whose statement declares such variables writes the instance it uses with variables of its own, and the link names the ground. The statement and the convention of `wiki-nodes/set-theory/axiom-schema-of-class-comprehension.md` declare such variables and such words, and `wiki-node.md` § Verification item 2 states how a verification writes its instance of that schema.

### Notation

This section fixes the macros of formulas. The basic notation stands in `wiki-nodes/opening.md` § Convention and is not among the macros. The section `## _Convention_` of a wiki-node is defined in `wiki-node.md` § Body.

The macros are the list `macros` in `.obsidian/plugins/latex-macros-preamble/data.json`. Each entry holds `name`, `definition`, `previewTex`, and `usage`; the plugin makes every entry available to the formulas of every note. That file is the only source of the macros, and an update of the plugin leaves it in place.

1. A symbol that the list defines is written with its macro, in inline and in displayed formulas alike, and is used as its `usage` states; read the `usage` before the first use of a macro. Do not introduce a parallel command or ad hoc formatting.
2. Apart from the macros, a formula contains only the standard commands that the library check admits, listed under `notation.standardCommands` in `.agents/skills/library-check/config/spec.json`, and the environments listed beside them. The alphabet commands `\mathcal`, `\mathscr`, `\mathfrak`, `\mathbb`, `\mathbf`, `\mathrm`, `\mathsf`, and `\mathit` are among them, so a letter may be set in another typeface. They set single letters only: a name of more than one letter, as `\mathrm{Min}`, is a symbol that the list lacks, and rule 3 governs it. Where a macro already denotes the symbol, rule 1 governs and the macro is written: `\mathcal{P}(x)` becomes `\Power{x}`, and the check reports the direct form. Escaped braces and angle brackets are not written directly; they stand inside `\Class` and `\Tuple`. A note defines no macro of its own: `\newcommand`, `\def`, and their kin are not used.
3. Only the human adds, renames, or changes an entry of the list, and only the human extends the standard commands of the check. An agent that needs a symbol the list lacks, or meets one in a source, does not invent it. It proposes to the human a name, a definition, and a `usage`, and writes the formula only after the human has added the entry. Until then the agent either says the matter in words or leaves the formula out and reports the gap.

### Formulas

Every formula is wrapped in `$` or `$$`, and in no other delimiter. `\(...\)` and `\[...\]` are not used. An inline formula stays in the line, as `$…$`. A displayed formula has `$$` on a line of its own, the TeX, and `$$` on a line of its own; a display on one line, as `$$ \ldots $$`, is not used. Multi-line derivations use `aligned` inside one such display.

### Link form

Every link in the vault is a wikilink of the form `[[path|text]]`, with both parts present.

1. The path is the path of the target note relative to the directory of the note that holds the link, without the extension `.md`. A note in the same directory is reached by its filename alone; a note elsewhere is reached through `../` and directory names. A path from the vault root, a leading `./` or `/`, and the extension `.md` are not written. This is the form that Obsidian writes under its setting `newLinkFormat: relative`.
2. The text is always written, even when it equals the filename. When the target is a wiki-node, the text is exactly one of its aliases, in the part of speech and the case that the sentence uses. An article the sentence needs stands outside the link, so the lowercase noun is written `the [[axiom-of-extensionality|axiom of extensionality]]`. A verb inside a sentence takes the lowercase form of that verb, as `We [[axiom-schema-of-class-comprehension|define]]`.
3. A heading of a note is linked, when necessary, as `[[path#heading|text]]`.

From `wiki-nodes/set-theory/russells-paradox.md`, for instance, the node `wiki-nodes/set-theory/axiom-schema-of-class-comprehension.md` is linked as `[[axiom-schema-of-class-comprehension|define]]`.

A wiki-node does not link to the opening node. A definition is licensed, and links its license, as `wiki-node.md` § What licenses a definition states.

### Headings

The headings of a wiki-node, the opening node included, are those that `wiki-node.md` § Body fixes.

## Default style

An agent drafts in this style, and the register review of the skill `node-review` judges a draft of an agent by it. The notes that the human has written are its specimens as much as the notes this section names.

### Before writing

Before a passage is written or reviewed, read the `## _Statement_`, the `## _Convention_`, the `## _Declaration_`, and, for a definition, the `## _Verification_` of the node being written and of each node whose notion the passage uses, the opening node `wiki-nodes/opening.md` among them whenever the passage uses its words or declares a class. Write each notion as those sections state, declare each variable by a form that a `## _Declaration_` states, omit a form that a convention declines, and meet `declaration.md` § Closure. The purpose is that a passage writes a notion as its own node does.

### Register

| Kind of passage | Where | Bar |
| --- | --- | --- |
| Statement | `## _Statement_` of a wiki-node | Written in first-order-logic-styled natural language. The claim is first said in a short sentence that names, in words, the notions it concerns. A display follows when this statement introduces a formula of its own: the matrix of an axiom, a defining equation or a class-builder, or the quantifiers of a property this node lays down. The sentence binds every variable, and how a class is declared is read as § Agreement with Lean item 1 states. Any other range is stated in the sentence. That display is the matrix and does not repeat those binders or those range conditions. When the claim only joins notions that other nodes already state, or draws one such notion from others, the sentence names those notions and does not display their matrices. A name another node introduces is linked as § Links states. A definition is a biconditional or an equation with `:=`. A biconditional is read “if and only if”, and is not read “exactly when”. The conditions of the statement are written as § Agreement with Lean states. A uniqueness claim is displayed only as § Notation in words item 2 states. Motivation, history, and examples stay outside. |
| Proof | `## _Proof_` and `## _Verification_` of a wiki-node | Written as a traditional mathematical argument, not as a trace of inferences. Each claim is stated with explicit binders, and how a class is declared among them is read as § Agreement with Lean item 1 states. Each step whose ground the words do not discharge links to the wiki-node it rests on. The ground is named in words, as “by the definition of the …”, so that the link has a place; the membership law or the equation the argument then uses may be displayed. A fact that is read off at once from a definition the same proof has already linked may be used without naming that definition again. A direction of a biconditional, or the terms at which a statement is instantiated, are named only where the reader could not see them at once. Whether those terms are written beside a link to another wiki-node is stated in § Links. |
| Declaration | `## _Declaration_` of a wiki-node | Written as `declaration.md` § Wording an entry states. |
| Exposition | `## _Convention_` and `## _Remark_` of a wiki-node | Freer: history, motivation, and reading guidance are allowed. Any mathematical claim, abbreviation, or standing convention in it is still stated with explicit binders, biconditionals, or displayed formulas, and how a class is declared among those binders is read as § Agreement with Lean item 1 states. |

A display is the formula this statement introduces. It is not a copy of formulas that other nodes have already stated. The sentence names each notion that another node introduces. When a display is present, a binder or a range that the sentence has already given is not written again in it, and a class declared as § Agreement with Lean item 1 states is not given a further range there. The sentence and the display are joined by “i.e.,” or by “In symbols,”, and no blank line stands between that sentence and the display. A display that only assembles the matrices of notions the sentence has named is not written, and one that a human has removed is not restored. The specimen of a display that belongs is `wiki-nodes/set-theory/empty-class-subclass.md`.

A statement is as short as that specimen. It is not an occasion for motivation or for a second statement of the claim. Exposition is not a substitute for a wiki-node. A name that the same node is introducing is written in italics and is not a link to that node. `wiki-nodes/set-theory/empty-class.md` § Statement is an instance.

A notion that another wiki-node introduces, and that the statement uses, is linked as § Links states. The specimen is `wiki-nodes/set-theory/power-of-a-subclass.md`.

The form preferred when the words will bear the name is the statement of `wiki-nodes/set-theory/empty-class-subclass.md`. A link names only the node it points to. The verb that licenses a definition names only its license, as `wiki-node.md` § What licenses a definition states. Each notion another node introduces, and that stands in the defining clause, is linked in the statement on its own.

A step is not replaced by “clearly” or “intuitively”; a definition is not stated by “means that” or “consists of” without a formula; an essential premise is not cited by “as usual” or “as before”.

### Proofs

The proof of a theorem is its `## _Proof_` section, and the section ends where the proof ends; no end mark is written. The section `## _Verification_` of a definition is written as this section writes a proof. When a proof falls into substantial steps, such as the two directions of a biconditional or the cases of an induction, each step opens a paragraph that names it, as in “($\Rightarrow$)”.

A proof is organized by its claims. It may open with one sentence that states the idea; each part then says what it shows and gives the reason. A membership law that the proof uses repeatedly is stated once and is afterwards invoked by name, as in “by the description of …”, unless the proof has just introduced the class by a definition that it links, in which case the law is invoked by name without being stated. A step that names a definition as its ground, as “by the definition of the …” with its link, does not invoke a law by name in this sense, and the law is not stated before it. A membership law that this proof has already stated, and whose definition it has already linked, is afterwards invoked by name without a further link. The link stays where the law is stated. A routine argument, such as the two inclusions that precede an appeal to extensionality, is written as briefly as its content allows. A side condition is mentioned where it does work.

No sentence corresponds to a single `obtain`, `.mp`, or `.mpr`, and an unfolding of a definition is not narrated.

In a proof that an agent writes, each intermediate claim at the top level of the Lean proof that the proof states, a `have`, a helper lemma, or a case, opens its own paragraph with a bold sentence that states the claim and nothing else, as in `**Claim: …**`. Its reason or its proof follows in the same paragraph, after the bold sentence; a sentence of the form “Since $A$, the theorem gives $B$” becomes the claim “$B$” followed by its reason. A construction, a membership law, the conclusion of the theorem, and a step inside the proof of a claim, a nested `have` among them, are not set in bold. Claim sentences are needed only in a longer proof, one that states three or more such claims; a shorter proof is written without them.

### Displays in running text

When a display continues the preceding sentence, or the sentence continues after the display, no blank line stands between that text and the `$$` line:

```markdown
In symbols,
$$
\ldots,
$$
where the sentence continues.
```

A blank line stands before the display only when the display opens a new paragraph, and after it only when a new paragraph or a heading follows.

### Long formulas

A formula that is wide when it is set is hard to read, and the cause is mostly that it is deeply nested or repeats what stands near it. The library check measures the width of each formula and warns of one that exceeds the limit of its kind, under `formulaWidth` in `.agents/skills/library-check/config/spec.json`. The width is a sign of the cause and not the fault itself, so a warning asks for a judgment and not for a line break.

An agent takes the first of these repairs that leaves the passage easy to read, and combines them when one is not enough:

1. Remove a repetition. A condition that the passage has already displayed is not displayed again. The later sentence says that the condition holds, and names the variables of which it holds.
2. Say the outer part in words, and display only the inner condition. The outer part is the outer quantifiers, the conditions that a variable is a set, and the short conjuncts that stand beside the inner condition. The words are those of ordinary mathematical prose, and the quantifiers keep the order of the formula. A condition that stands outside the scope of the outer quantifiers is said before them, so that the sentence ends with the display and nothing after it seems to belong to that scope.
3. Break the line. A formula that has to be seen whole, as the matrix of an axiom or a defining equation, is set in `aligned`. A defining equation is broken before its `:=` and keeps it, and a chain of equivalences or equalities is broken before each link; the line that begins with `:=` or with a link has one `\quad`. Any other formula is broken first before its outermost connective, so that each side of that connective begins a line, and then, only in a line that still exceeds the limit, before the outermost connective of that line. Every line begins with `&`, since `aligned` otherwise sets it flush right. After the `&`, a line that begins with the outermost connective has one `\quad`, and a line that begins with a connective further inside has one `\quad` more for each connective that encloses it and at which the formula is broken as well, so that the indentation shows the nesting. A line that begins with `\land` or `\lor` has `{}` before it, since TeX otherwise drops the space after it. `wiki-nodes/set-theory/replacement-theorem.md` § Statement is the instance.

A repair changes the wording and not the claim. Every quantifier keeps its order and its scope, every condition that a variable is a set stays, and a biconditional stays one. Every variable of a display is bound by the sentence that the display belongs to, and a later sentence that uses the display binds its variables again. After a repair the agent reads the passage against the Lean declaration it states, since no check finds a quantifier that has moved. A repair does not drop a condition, name a part of the formula by a new letter or a new notation, or cut the formula into displays that no words join. A display of a `## _Statement_` or of a `## _Convention_` is not deleted on account of its width: it is shortened by the second repair or broken by the third. When its sentence already says the whole claim in words, those words stay and the display is broken. Such a repair is a small change in the sense of `wiki-node.md` § Status. `wiki-nodes/set-theory/composition.md` § Verification is the instance of the first two repairs.

An agent repairs the formulas of the passages it drafts, and those it is asked to repair. It reports any other warning and leaves the passage. When a formula is clearer as it stands, the agent leaves it and proposes to the human an entry of `kept` with the reason; only the human adds one.

### Notation in words

1. The names of theories (`\MK`, `\ZF`, …) are macros for formulas only. Running text spells the name out or writes its abbreviation as text, for instance “Morse–Kelley set theory (MK)”.
2. A uniqueness claim that is the whole of a property, and that the sentence has already said by “at most one”, or by “there exists a unique” or “the unique”, is not displayed again. A definition of an object as the unique set with a property is said in words in the same way. A defining equation or a class-builder is displayed as § Register states. The quantifiers of a uniqueness claim are displayed when the passage discusses or cites that formal statement. When the claim is that there is at most one such object, the sentence says “at most one”. When existence is already in force, or the claim itself includes existence, the sentence says “there exists a unique” or “the unique”.

### Links

The first occurrence in a note of a name that another wiki-node introduces, in running text, is a link to that node, and a word inside a formula is never linked. The sentence is therefore written so that the name stands in words. A statement or a proof that leaves the notion only inside a formula has no place to attach the link. When the statement uses the notion, that first link stands in the statement. When the sentence of the claim can say the name, the name is the link. When the notion stands only as a symbol, the statement adds a clause that reads the symbol and holds the link. A node is linked once for the notion the sentence is using. A further name that the same node introduces is not linked again, and a clause is not written in order to give that name a place. `wiki-nodes/set-theory/function.md` and `wiki-nodes/set-theory/relation.md` are instances. A symbol is likewise left unglossed when the same statement has already called that symbol’s notion by its own name and linked it, and the display spells that notion out. A later occurrence of the same name is not linked, except where the sentence invokes that node as the ground of a step, as “by the definition of the [[empty-class|empty class]]”, or uses a verb alias to invoke the node. Invoking by name a membership law that this proof has already stated is not such a ground-link, as § Proofs states. That link does not take the place of the one in the statement. A word or a symbol that the opening node introduces is not linked. Notes are not numbered, so a reference never prints a number. An axiom or a famous theorem is cited by its ordinary name, and that name is the link, as in “by the [[axiom-of-extensionality|axiom of extensionality]]”. Do not write “above” or “below” for a node that can be linked.

A sentence that links to another wiki-node does not, beside the link, restate what that node already states, once the surrounding formula shows the instance, including the classes at which it is applied. `wiki-nodes/set-theory/russells-paradox.md` § Statement is the instance.

### Typography

Text outside formulas holds typeset characters, not TeX input conventions.

| Write | Not |
| --- | --- |
| “double quotation marks” and ‘single’ ones | `"…"`, ``` ``…'' ```, `` `…' ``, or `'…'` |
| The apostrophe ’, as in Kelley’s | `'` |
| The en dash –, as in Morse–Kelley or 1949–1955 | `--` |
| The em dash —, without spaces in running text | `---` |
| An ordinary space | `~`, `\ `, or `\,` in text |
| Italics, `_…_` | `\emph{…}`, `\textit{…}` |

Bold is not used in running text, except for the claim sentences of § Proofs. Inside a formula, quotation marks are written as the macros write them. The library check reports a departure from this section, and a blank line that § Displays in running text excludes, as a warning; it reports a delimiter that § Formulas excludes as an error.
