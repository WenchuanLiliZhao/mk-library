# Wiki-nodes

This rule states what a wiki-node is, its front matter, the structure of its body, how it pairs with Lean modules, when it is complete, and the blocks the human may leave in it. The comment forms of a pairing are in `lean-link.md`, the Lean side is governed by `lean-workflow.md` and `lean-trusted-base.md`, and the requirements and the default style of the prose are in `prose.md`.

## What a wiki-node is

A wiki-node is a note under `wiki-nodes/` that states one axiom, one definition, or one theorem of the theory, and that is checked in Lean. The opening node stands at the root of `wiki-nodes/` and states what every other node presupposes, as § The opening node states. Notes elsewhere in the vault are not wiki-nodes.

A wiki-node other than the opening node stands in one subdirectory per subject, such as `wiki-nodes/set-theory/`. No other note stands at the root of `wiki-nodes/`. The filename of a wiki-node is a lowercase slug followed by `.md`, and that slug is not the title. A slug is the node's title in lowercase, with each space replaced by a hyphen and with apostrophes omitted; a hyphen already in the title is kept. Thus the title Axiom Schema of Class-Comprehension has the filename `axiom-schema-of-class-comprehension.md`, and Russell’s Paradox has `russells-paradox.md`. A result known by a historical name takes that name in full as its title. The title of a theorem ends with Theorem, and the title of a lemma ends with Lemma. A historical name that already ends with its own designation, such as Paradox or Laws, keeps that designation. A historical variant is an alias, in the forms of § Aliases. A slug that contains a hyphen is not an alias. A filename is unique in the whole vault, so that a name in the switcher of Obsidian or in a report names one note.

The anchor of a wiki-node is its path from the vault root, for instance `wiki-nodes/set-theory/russells-paradox.md`. When a wiki-node is renamed or moved, its anchor changes, and every Lean header that names it is updated in the same change.

## Front matter

Every wiki-node opens with front matter of exactly these fields:

| Field | Value |
| --- | --- |
| `aliases` | A non-empty list of strings. |
| `type` | `axiom`, `definition`, or `theorem`, and `opening` for the opening node only. A lemma or a corollary is a `theorem`. |
| `lean` | A list of module paths from the vault root, such as `lean/MkLib/SetTheory/Axioms/SchemaOfClassComprehension.lean`, in the order of their imports. |
| `status` | `drafted`, `ready`, or `reviewed`. |
| `category` | A string, the subject of the directory that holds the node. |
| `sub-category` | A string, the group under which the node stands in the view of its subject in the review base. |
| `update` | The date of the last change of content, written `YYYY-MM-DD`. |

### Aliases

1. The first alias is the title of the node. The filename is the slug of that title. A slug that contains a hyphen is not an alias; when the title is one word, the lowercase form of that word may equal the filename.
2. An alias is one grammatical form of the name, and the case belongs to the form. The list includes each form a sentence may use, and a link uses the form and the case that the sentence uses.
3. A noun is listed in the singular and in the plural, each in title case and in lowercase, as in `Empty Class`, `empty class`, `Empty Classes`, and `empty classes`. A name that is not counted has no plural.
4. A verb is listed in the base form, the third-person singular, the past participle, and the present participle, and in the past tense when that differs from the past participle. Each of these is listed in lowercase and with an initial capital, as in `define` and `Define`, `defines` and `Defines`, `defined` and `Defined`, `defining` and `Defining`. A preposition does not inflect; it is listed in lowercase and with an initial capital, as in `into` and `Into`.
5. When the name has historical variants, rules 3 and 4 apply to each variant.
6. No alias appears in two wiki-nodes.
7. Besides the forms of the name, a noun that the node's `## _Convention_` introduces is an alias, in the forms of rule 3, in either of two cases. The noun may name one of the node's symbols; `wiki-nodes/set-theory/axiom-schema-of-class-comprehension.md` is the instance. Or the noun may be a customary name that reads a notion the statement has already laid down, under a condition the convention states; `wiki-nodes/set-theory/function.md` is the instance. An appellation that stands in a theorem, as § Body states, is an alias of that theorem. A link with such a text stands where the sentence names that notion. A shorthand of § Shorthands in a convention is an alias of its host node in the same way, in the forms of rules 3 and 4. A word that the opening node defines is never such an alias.

A link to a node has the form that `prose.md` § Link form states, and its text is one of that node's aliases. A verb alias is the form by which the sentence invokes the node, as `define` in `We [[axiom-schema-of-class-comprehension|define]]`. The same verb, used for some other act, is not a link to the node.

### Status

`status` is one of `drafted`, `ready`, and `reviewed`, in that order. `ready` is set from `drafted`, and `reviewed` from `ready`.

| Value | When it is set | Set by |
| --- | --- | --- |
| `drafted` | The node is under construction. A proof outline, a proof, or a draft of a verification may be present, and `lean` is empty. | An agent or the human |
| `ready` | Every module in `lean` exists and passes the trust audit, a `theorem` has a proof, and a `definition` meets the presence that § Body states for `## _Verification_`. | An agent or the human |
| `reviewed` | The human is reviewing the node. | The human |

A small change leaves `status` as it is. A small change does not alter what the node asserts or the argument by which it is shown: an alias, the display text of a link, punctuation, the spacing of a formula, or a grammatical correction that preserves the assertion. A large change alters the claim, the argument of a proof or of a verification, or the mathematical content of a convention or a remark; adding a verification is a large change. A large change to a node whose `status` is `reviewed` sets `status` to `ready`. Either kind of change sets `update` to its date.

### Category

`category` is the subject of the directory that holds the node. A hyphen in the directory name becomes a space, and each word is capitalized, so the directory `wiki-nodes/set-theory/` has the category `Set Theory`. The opening node stands in no subject directory; its `category` is `Opening`. A node that is moved into another subject directory has `category` set to that directory’s name in the same change.

### Sub-category

`sub-category` is the group under which the node stands in the view of its subject in `review/node-review.base`, written as that view’s `groupOrder` writes it. The opening node’s `sub-category` is `Opening`, and no other node has that value. A change of `sub-category` moves the node in the base in the same change, as `review.md` § Keeping the order states.

### Revisions by the human

A passage that the human has written or revised, as the human's request, a suggestion left in the note, a correspondence comment of `prose.md` § Correspondence comments, or a comment of `lean-link.md` § Comments on revisions by the human shows, is not rewritten by an agent unless the human asks, and a part of the Lean proof that the passage leaves out is not restored. Such a passage is not judged by `prose.md` § Default style. When coverage, a requirement of `prose.md` § Requirements, or an error of the library check fails on such a passage, the agent leaves the passage as it is and writes a report, as `reports.md` states; the human decides what follows. When the human gives a reason for a revision other than the one `prose.md` § Correspondence comments states, or asks that the correspondence stand in the module, the agent records it in the module as `lean-link.md` § Comments on revisions by the human states. When the same reason has been given for a second node, the agent proposes to the human a sentence for this rule set that states it once, and the comments that carry it are then removed. A todo block is carried out and then removed, and an issue block is left as it stands, as § Blocks states.

## Body

The body of every wiki-node, the opening node included, consists of the h2 sections below, in this order, with their names in italics. A heading of the form `## _…_` marks these sections.

| Section | Content | Presence |
| --- | --- | --- |
| `## _Statement_` | The axiom, the defining clause, or the claim of the theorem, with every condition it uses written in the section, as `prose.md` states. | Required |
| `## _Convention_` | A settled way of writing or of naming that belongs with the node and is tied to a notion the statement has already laid down. It may be a notation, an eliminable shorthand, or an appellation. An eliminable shorthand may be accompanied by the equivalence that eliminates it, and that equivalence is mathematical content of the section. An appellation reads the notion already stated, under the condition the section gives, and adds no symbol and no assertion. `wiki-nodes/set-theory/function.md` and `wiki-nodes/set-theory/axiom-schema-of-class-comprehension.md` are the instances. When a name presupposes a property that its notion has only under a condition, and a theorem shows that property, the appellation stands in the `## _Convention_` of that theorem rather than in the node that defines the notion, and the theorem is the ground of the name; `wiki-nodes/set-theory/relation-induced-by-a-strict-ordering-is-an-ordering.md` is the instance. | Optional |
| `## _Declaration_` | The forms by which a passage introduces a variable together with a notion that the statement has already laid down, and what each form puts in force, as `declaration.md` states. | Optional; absent from a `theorem` |
| `## _Verification_` | The existence claim of each class to which § Verification item 1 gives a part, and its proof, as § Verification states. | Required for a `definition` whose `status` is `ready` or `reviewed` when a module it covers chooses a class with `Classical.choose`. A `drafted` definition may hold a draft of it. Absent from a definition that lists modules none of which makes such a choice, and from an `axiom`, a `theorem`, and the opening node |
| `## _Proof_` | The proof. | Required for a `theorem` whose `status` is `ready` or `reviewed`; absent from an `axiom`. A `definition` writes the existence argument of its classes in `## _Verification_`, not here |
| `## _Remark_` | Further discussion of the node. | Optional |

Under `## _Remark_`, every remark opens with an h3 title, even when there is only one:

```markdown
## _Remark_

### On the quantifier of the axiom

…
```

No other heading of level 1 or 2 stands in the body.

## Blocks

A block of either kind below is an Obsidian callout. A todo block may stand anywhere in the body of a wiki-node, the opening node included, in any section or outside the sections. An issue stands as § The issue block states. A block is not part of the section it stands in, and it is not a passage of the note. It adds no assertion. `prose.md` does not judge its wording. The library check allows it in any section and does not judge its text as a passage. A wikilink in a block is still a link of the note, as `prose.md` § Link form states. The human writes a block. An agent does not add one.

The first line of a block is `> [!todo]` or `> [!issue]`, and a title may follow on that line. A line of the block may be indented, as a blockquote may. Each further line begins with `>` after that indent. The block ends at the first line that does not, and at a line that opens a callout of another type.

### The todo block

A todo block records a temporary task. The title and the lines that follow are the task.

```markdown
> [!todo] Title
> The task, in the words the human leaves.
```

An agent that finds a todo block first finds every todo block in the wiki-nodes, the opening node included. When more than one is present, the agent classifies them by what each asks, and from that classification decides the order in which they are carried out. The classes are not fixed in advance. The agent then carries out each task in that order. The work meets the rule that governs it. A decision that a rule reserves for the human is not taken: that block stays, and the agent tells the human what was reserved. When a task has been carried out, the agent deletes that block in the same change. A block whose task has not been carried out is not deleted. The task is a request of the human, so a passage that the task asks to change is changed as the task asks, including a passage that § Revisions by the human protects.

### The issue block

An issue block records work that is unfinished and that cannot be discharged as a temporary task. It is a record of that work, as an issue on a repository is a record, and it is not a task an agent takes up. The title and the lines that follow are the record.

An issue stands immediately under the paragraph it concerns. That place is the reference to the paragraph. The paragraph carries no block identifier, and the issue does not link to the paragraph, or to the note that holds it, in order to point at the paragraph. A link of the form `[[path#^identifier|text]]` is not used for that purpose.

```markdown
> [!issue] Title
> The matter, in the words the human leaves.
```

An agent that finds an issue block leaves the block as it is written. The agent does not carry out the work the block records, and it does not delete the block.

## The opening node

The opening node is the note `wiki-nodes/opening.md`. It states the background logic of MK, its primitives, and the abbreviations of its metalanguage. A word that it defines is not linked when another note uses it, as `prose.md` § Links states. It stands at the root of `wiki-nodes/`, outside every subject directory, because it belongs to no subject. It is paired with Lean modules and reviewed for coverage like every other wiki-node.

1. Its `type` is `opening`, and no other note has that type. Its front matter, aliases, and status follow the sections above.
2. Its `lean` lists exactly the vault modules, in the order of their imports, and the header of each vault module names it.
3. Its body has the sections of § Body, and it has neither `## _Proof_` nor `## _Verification_`.
4. Coverage is as for every node: every declaration of the vault modules is recoverable from the body, and everything the body claims is stated by one of them. The remark “On the Lean modules” describes the framework in which the declarations are made and is not part of that agreement.
5. It is the first node of the reading order of every subject, as `review.md` § Views states.

## Several proofs of one theorem

A theorem that has several proofs is split into several wiki-nodes, one for each proof, and each has its own module. One proof is the main node: it is the proof that needs the fewest axioms, and it takes aliases by the rules above. Every other node has exactly one alias, the title of the main node followed by what distinguishes it, such as `… via Foundation`. Its `## _Statement_` is one sentence that links to the statement of the main node, and its `## _Proof_` gives its own proof. Its module is named after the main module with the same distinction, such as `NaturalNumbersAreNotSelfContainedViaFoundation.lean`.

## Pairing

Each wiki-node pairs with the modules listed in its `lean` field, and each such module pairs with exactly one wiki-node.

| Constraint | Rule |
| --- | --- |
| A wiki-node | Lists in `lean` every module that it covers. |
| A paired module | Names exactly one wiki-node in its header, as `lean-link.md` states. |
| Helper lemmas in a paired module | Allowed, and not linked separately. |
| Forbidden | A header that names two nodes; a node whose `status` is `ready` or `reviewed` and that has no module; a paired module whose node is absent. |

The barrel `lean/MkLib.lean`, companion API files, and verification modules are not paired; `lean-link.md` states the markers they carry instead.

The vault modules are a closed list: `lean/MkLib/Primitives.lean`, `lean/MkLib/IsElement.lean`, and `lean/MkLib/MemImpliesIsElement.lean`. They hold the primitives of the theory and the conventions of its logical setup, and every node may rely on them. They are paired with the opening node and with no other node. A change to them is a review item of `lean-trusted-base.md`. Adding a module to this list needs the approval of the human, and `vaultModules` in `.agents/skills/library-check/config/spec.json` is changed in the same change.

### Bundling

One wiki-node may cover several modules when their declarations are of the same kind, short, and genuinely parallel, as with the injective, surjective, and bijective nodes, or with the notions the function node keeps together. A definition of an object may also stand in the node of the property that licenses it, when the defining clause names the unique set with a property, its uniqueness is the property that node defines, and its existence is the hypothesis of the clause. `wiki-nodes/set-theory/function.md` and `wiki-nodes/set-theory/relation.md` are the instances. Apart from that case, do not bundle declarations of different kinds, a declaration that needs its own proof or discussion, or concepts that are merely adjacent. A bundled node has one anchor, and its parts are not separately linked. Each module's declaration is still recoverable from the body, for instance as one displayed formula per concept. When a bundled declaration later needs its own treatment, it becomes its own wiki-node, and its module's header is changed to name the new node.

### Shorthands in a convention

A predicate is a shorthand of a wiki-node when it is obtained from the notion that node states by existential quantification alone, or when it only gives that notion another name. `wiki-nodes/set-theory/injective.md` § Convention is an instance, and so is `wiki-nodes/set-theory/bijective.md`. A shorthand has no wiki-node and no Lean declaration of its own. It stands in the `## _Convention_` of the node it abbreviates, the host node, together with its notation if it has one, and the forms of its name are aliases of the host node by rules 3 and 4 of § Aliases. A link whose text names the shorthand points to the host node. A theorem whose claim is said with the shorthand keeps it in its title and its statement, as Embedding Is Transitive does, and its modules state the expansion, as `lean-workflow.md` § Statement style states.

The subsection does not cover a constant or an operation: it names a class, needs the license of § What licenses a definition, and keeps its own definition. Nor does it cover a predicate that joins the notions of several nodes or adds a condition of its own. Such a predicate is a definition, bundled or not, under § Bundling, unless the convention of a node only gives it a name, as an appellation. `wiki-nodes/set-theory/function.md` is the instance of both. The abbreviations of the opening node stand in `wiki-nodes/opening.md` § Convention, and this subsection does not govern them. When it is doubtful whether a predicate is a shorthand, it is reported to the human, who decides.

A shorthand stays in its host node while it is used only as a way of saying its expansion. When it becomes the subject of a group of theorems of its own, or when its expansion makes the statements that use it hard to read, it is reported to the human. The human decides whether it becomes a wiki-node with a definition in Lean, or whether Lean writes it with a notation, and until then it stays in the convention.

## Coverage

The body of a wiki-node fully expresses the main declaration of every module it covers: its quantifiers, its hypotheses, and its conclusion. Lean may encode proof conveniences, such as `Fin n`, `Classical.choose`, or guard hypotheses; the node states the mathematical content. A hypothesis or a conjunct `IsElement …` is not such a convenience: the node states it of the same variable, by a declaration form that says it, by a membership from which it follows, in words, or in the formula. A quantifier written in a formula carries that condition in the formula, unless the sentence that displays the formula already states it of the variable in one of the other ways. `declaration.md` § Declaration forms states what a form may be taken to say.

| The node expresses | The node need not express |
| --- | --- |
| The main declaration of each covered module | Proof scripts and tactics |
| Side conditions that belong to the claim | Helper lemmas in the same module, apart from those that § Verification names |
| In `## _Verification_`, the existence claim and the property of the class that § Verification has the section state | |
| | Encoding details of Lean |
| | A lead-in of a definition that justifies the defining clause by citing an earlier wiki-node |

The node and the main declarations make the same mathematical claim, and the agreement holds in both directions: everything the main declarations state is recoverable from the body, and everything the body claims, apart from such a lead-in, is stated by a main declaration of a covered module or, in `## _Verification_`, by the instance of an axiom, the theorem, or the declaration that § Verification assigns to that part of the section. An appellation in `## _Convention_` adds no assertion, and the modules need not declare it. A todo block and an issue block add no assertion, as § Blocks states. A `## _Declaration_` adds no assertion either: the expansion of each entry is recovered through the statement of this node and the statements of the nodes it links, and the modules need not declare it. An equivalence in that section that only unfolds a definition already stated by this node, or by a node the section links, is recovered through that statement or that link, and the modules need not declare the shorthand. A claim that joins notions other nodes already state, or that draws one such notion from others, is expressed as `prose.md` § Register states, and the agreement with Lean is read through those names. The absence of that copy is not a gap, and the copy is not put back in order to close one. The defining declaration of a definition is recovered in `## _Statement_`. A passage of `## _Remark_` that the text marks as an intuition, a picture, or a heuristic, as with “intuitively” or “in the picture”, asserts nothing in this sense, and no module need state it; a sentence of a remark without such a mark is checked as any other claim. A lead-in counts as one only when each claim in it links to an earlier wiki-node. When they diverge, fix the side that is wrong before `status` is set to `ready`, and say which side it was. No tool decides coverage; it is decided by reading, and the human has the last word.

### What licenses a definition

A definition introduces a name for a class: a constant or an operation on classes. `wiki-nodes/set-theory/empty-class.md` and `wiki-nodes/set-theory/complement.md` are instances. The name may be used only because the defining clause determines exactly one class for each choice of its parameters.

1. When the defining clause is the class-builder, with or without parameters, the license is one instance of the axiom schema of class-comprehension. Why it determines one class is read in `wiki-nodes/set-theory/axiom-schema-of-class-comprehension.md` § Remark. The statement invokes that axiom by its verb alias, and the library check requires this link of every definition whose statement uses `\Class`. `wiki-nodes/set-theory/empty-class.md` § Statement is an instance. The defining module chooses the witness from that instance with `Classical.choose`, or builds the class from a helper class that it chooses in this way, states of the class so chosen what `lean-workflow.md` § Statement style item 6 requires, and adds no separate existence theorem. The instance is written out in `## _Verification_`, as § Verification states. A constant and an operation are treated alike; in Lean they differ only in whether the definition takes arguments.
2. When the license is a claim that needs a proof of its own, that claim is a theorem, with its own wiki-node and module, read before the definition. The defining module imports that module and chooses its witness from the theorem, and the statement of the definition opens with a lead-in that links to it. `## _Verification_` links that theorem and states the instance it uses, as § Verification states.
3. A lemma inside a defining module that proves such a claim for that module alone is a helper lemma. It has no node of its own, and its proof is written in `## _Verification_`. When its proof is more than an instance of class-comprehension, it is reported to the human, who decides whether it becomes a theorem of its own.

### Verification

The section `## _Verification_` of a definition shows that each class to which item 1 gives a part exists, and it states what the module then proves of that class. A module applies `Classical.choose` only where `lean-workflow.md` § Statement style item 7 allows it.

The section opens with a lead-in, a short paragraph of its own that stands before the first part and states the purpose of the section. The reader learns from it why the definition calls for a proof, and for which choices of its variables the existence is claimed.

- It names the parameters of the definition, or says that the definition has none. The word is read in `wiki-nodes/opening.md` § Convention, The parameters of a definition. When the notation of the class leaves a parameter unwritten, the lead-in says so. When the definition depends on a formula or on a class-valued expression, the lead-in says “depends on”, and not “parameter”. This use of the word concerns the definition, and item 2 still governs how a part writes its instance of class-comprehension.
- It then says that the section verifies that the class exists, and what the section proves of that class afterwards. It speaks of uniqueness only when item 4 has the part state it.
- It binds its variables in the sentence that announces the existence. When the section declares them by a sentence that begins with “Let”, that sentence opens the lead-in, and it stays in force for the part that follows.
- One lead-in serves the whole section. When the section has several parts, the lead-in names the parameters of each definition.
- It asserts nothing that the statement and the parts do not show, and it neither cites a ground nor holds a link.

`wiki-nodes/set-theory/universal-class.md` is the instance for a definition without parameters, `wiki-nodes/set-theory/complement.md` for a definition with parameters, `wiki-nodes/set-theory/initial-segment.md` for a notation that leaves a parameter unwritten, `wiki-nodes/set-theory/union.md` for a definition that depends on a formula and an expression, `wiki-nodes/set-theory/composition.md` for a lead-in that opens with a declaration, `wiki-nodes/set-theory/relation.md` for a section of several parts, and `wiki-nodes/set-theory/function.md` for a part that states uniqueness.

1. The section has one part for each class that `## _Statement_` defines and that a covered module either chooses with `Classical.choose` or builds from a helper class that the same module chooses. The parts stand in the order of `lean` and, within a module, in the order of the declarations of those classes. A part may hold several paragraphs, as `prose.md` § Proofs states. A helper class, which the statement does not define, has no part of its own: the part concerns the class that the statement defines, for the variables that the statement declares, and writes the instance that gives that class. `wiki-nodes/set-theory/ordered-pair.md` is the instance. A class that a module builds only from classes that other modules choose has no part.
2. A part first states the existence claim, with explicit binders, and its ground. When the ground is an instance of class-comprehension, the existence claim is that instance, written with the variables of this node: it opens with a binder for each class that the instance holds fixed, or, when such a class is an expression in variables of this node, for those variables, the existential binder of the class follows, a binder of the members follows that, and the condition of membership is written out in full, in a formula or partly in words, as `prose.md` § Long formulas states. The part links that axiom as the ground of the step, as `prose.md` § Links states. It does not describe the instance in the words that the statement or the convention of that axiom declares, such as its formula, its variable, or its parameters, as `prose.md` § Scope of a variable states. Whether the module passes a fixed class to the schema as an argument or writes it into the property is an encoding detail, as § Coverage states. When the ground is a theorem with its own node, as item 2 of § What licenses a definition states, the part links that theorem and states the instance it uses, and does not repeat its proof. When the ground is a helper lemma, as item 3 of that section states, the part proves the lemma along its Lean proof.
3. The part then says that the defined class is such a class, and states the property that the module proves of it by `Classical.choose_spec`, in the form that declaration gives. When the module also proves a further form of that property, as `lean-workflow.md` § Statement style item 2 requires for the class-builder, the part states that form, with the reason for each change, along the Lean proof of that form. A class built from a helper class is not itself chosen, and the two sentences above do not apply to it. The part then states the property that the module proves of the class itself, with the reasons that the Lean proof of that declaration gives; the unfolding of the helper class in that proof is an encoding detail. A module that lacks the declaration is given one.
4. Under class-comprehension, the part does not show that its class is the only one with its property; where that is read is stated in item 1 of § What licenses a definition. When the license is a theorem or a helper lemma, and the module proves that the chosen class is the only one with the property, the part states that as well, along its Lean proof.
5. The section is a proof. It meets `prose.md` § Agreement with Lean, it is written in the register of a proof, as `prose.md` § Register and § Proofs state, and a correspondence comment may follow any of its paragraphs. A definition that § Body requires to have the section, and lacks it, fails coverage.

`wiki-nodes/set-theory/empty-class.md` and `wiki-nodes/set-theory/complement.md` are the instances.

## Order follows Lean dependencies

If module B imports module A, the node of B is read after the node of A. Reading order is fixed by the review base, as `review.md` states. Within one node's `lean`, a module stands after every module it imports.

## Naming of variables

The letters of variables follow `wiki-nodes/opening.md` § Convention. In Lean the same letters are declared `X Y : Class`, and a hypothesis about one of them is named `hX` or `hY`.

## Checking

```bash
python3 .agents/skills/library-check/scripts/check.py
```

Run it after any change to a wiki-node, to a Lean header, or to the location of a module, and before reporting work as done.
