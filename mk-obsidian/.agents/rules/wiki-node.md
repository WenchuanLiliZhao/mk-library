# Wiki-nodes

This rule states what a wiki-node is, its front matter, the structure of its body, how it pairs with Lean modules, and when it is complete. The comment forms of a pairing are in `lean-link.md`, the Lean side is governed by `lean-workflow.md` and `lean-trusted-base.md`, and the register of the prose is in `prose.md`.

## What a wiki-node is

A wiki-node is a note under `wiki-nodes/` that states one axiom, one definition, or one theorem of the theory, and that is checked in Lean. One further wiki-node, the opening node, stands at the vault root and states what every other node presupposes, as § The opening node states. Notes elsewhere in the vault are not wiki-nodes; in particular, a statement written in `discussions/` is prose, as `discussions.md` states.

Wiki-nodes stand in one subdirectory per subject, such as `wiki-nodes/set-theory/`, and no note stands at the root of `wiki-nodes/`. The filename of a wiki-node is a lowercase slug followed by `.md`, and that slug is not the title. A slug is the node's title in lowercase, with each space replaced by a hyphen and with apostrophes omitted; a hyphen already in the title is kept. Thus the title Axiom Schema of Class-Comprehension has the filename `axiom-schema-of-class-comprehension.md`, and Russell’s Paradox has `russells-paradox.md`. A result known by a historical name takes that name in full as its title. The title of a theorem ends with Theorem, and the title of a lemma ends with Lemma. A historical name that already ends with its own designation, such as Paradox or Laws, keeps that designation. A historical variant is an alias, in the forms of § Aliases. A slug that contains a hyphen is not an alias. A filename is unique in the whole vault, so that a name in the switcher of Obsidian or in a report names one note.

The anchor of a wiki-node is its path from the vault root, for instance `wiki-nodes/set-theory/russells-paradox.md`. When a wiki-node is renamed or moved, its anchor changes, and every Lean header that names it is updated in the same change.

## Front matter

Every wiki-node opens with front matter of exactly these fields:

| Field | Value |
| --- | --- |
| `aliases` | A non-empty list of strings. |
| `type` | `axiom`, `definition`, or `theorem`, and `opening` for the opening node only. A lemma or a corollary is a `theorem`. |
| `lean` | A list of module paths from the vault root, such as `lean/MkLib/SetTheory/Axioms/SchemaOfClassComprehension.lean`, in the order of their imports. |
| `drafted` | `true` or `false`. |
| `ready` | `true` or `false`. |
| `reviewed` | `true` or `false`. |
| `published` | `true` or `false`. |
| `update` | The date of the last change of content, written `YYYY-MM-DD`. |

### Aliases

1. The first alias is the title of the node. The filename is the slug of that title. A slug that contains a hyphen is not an alias; when the title is one word, the lowercase form of that word may equal the filename.
2. An alias is one grammatical form of the name, and the case belongs to the form. The list includes each form a sentence may use, and a link uses the form and the case that the sentence uses.
3. A noun is listed in the singular and in the plural, each in title case and in lowercase, as in `Empty Class`, `empty class`, `Empty Classes`, and `empty classes`. A name that is not counted has no plural.
4. A verb is listed in the base form, the third-person singular, the past participle, and the present participle, and in the past tense when that differs from the past participle. Each of these is listed in lowercase and with an initial capital, as in `define` and `Define`, `defines` and `Defines`, `defined` and `Defined`, `defining` and `Defining`. A preposition does not inflect; it is listed in lowercase and with an initial capital, as in `into` and `Into`.
5. When the name has historical variants, rules 3 and 4 apply to each variant.
6. No alias appears in two wiki-nodes.
7. Besides the forms of the name, a noun that the node's `## _Convention_` introduces is an alias, in the forms of rule 3, in either of two cases. The noun may name one of the node's symbols; thus `singleton` names $\Class{a}$ at the axiom schema of class-comprehension. Or the noun may be a customary name that reads a notion the statement has already laid down, under a condition the convention states; thus `mapping` names a function. A link with such a text stands where the sentence names that notion. A shorthand of § Shorthands in a convention is an alias of its host node in the same way, in the forms of rules 3 and 4. A word that the opening node defines is never such an alias.

A link to a node has the form that `prose.md` § Links states, and its text is one of that node's aliases. A verb alias is the form by which the sentence invokes the node, as `define` in `We [[axiom-schema-of-class-comprehension|define]]`. The same verb, used for some other act, is not a link to the node.

### Status

`drafted`, `ready`, and `reviewed` light in that order, and a flag that has been lit stays `true`. `drafted` is `true` on every node. `ready` is `true` only when `drafted` is `true`. `reviewed` is `true` only when `ready` is `true`. `published` is not part of this sequence.

| Flag | When it is true | Set by |
| --- | --- | --- |
| `drafted` | The node is under construction. A proof outline or a proof may be present, and, while `ready` is still `false`, `lean` is empty. | An agent or the human |
| `ready` | Every module in `lean` exists and passes the trust audit, and a `theorem` has a proof. | An agent or the human |
| `reviewed` | The human is reviewing the node. | The human |
| `published` | The article is visible. | The human only |

`published` is set by the human alone. It controls visibility after publication: the article is visible only when `published` is `true`. It does not light with the other three, and it does not require them.

A small change leaves `drafted`, `ready`, `reviewed`, and `published` as they are, and leaves the review entry as it is. A small change does not alter what the node asserts or the argument by which it is shown: an alias, the display text of a link, punctuation, the spacing of a formula, or a grammatical correction that preserves the assertion. A large change alters the claim, the argument of a proof, or the mathematical content of a convention or a remark. A large change to a node with `reviewed` or `published` true sets those two to `false` and leaves `drafted` and `ready` true. Either kind of change sets `update` to its date. A node whose `ready` is `false` has no entry in its review file. A node whose `ready` is `true` has an entry, and that entry’s four boxes repeat `drafted`, `ready`, `reviewed`, and `published`. A change of `type` or of these flags updates the entry in the same change, as `review.md` states.

### Revisions by the human

A passage that the human has written or revised, as the human's request, a suggestion left in the note, or a comment of `lean-link.md` § Comments on revisions by the human shows, is not rewritten by an agent unless the human asks, and a part of the Lean proof that the passage leaves out is not restored. When a check or a review fails on such a passage, the agent reports the failure and proposes a change without making it. When the human gives the reason for a revision, the agent records it in the module as that section states. When the same reason has been given for a second node, the agent proposes to the human a sentence for this rule set that states it once, and the comments that carry it are then removed.

## Body

The body of a node of type `axiom`, `definition`, or `theorem` consists of the h2 sections below, in this order, with their names in italics. A heading of the form `## _…_` marks one of these structured sections and is used nowhere else in the vault; the opening node, whose body is stated in its own section below, has none.

| Section | Content | Presence |
| --- | --- | --- |
| `## _Statement_` | The axiom, the defining clause, or the claim of the theorem, with every condition it uses written in the section, as `prose.md` states. | Required |
| `## _Convention_` | A settled way of writing or of naming that belongs with the node and is tied to a notion the statement has already laid down. It may be a notation, an eliminable shorthand, or an appellation. An eliminable shorthand may be accompanied by the equivalence that eliminates it, and that equivalence is mathematical content of the section. An appellation reads the notion already stated, under the condition the section gives, and adds no symbol and no assertion. The writing $x f y$ of an operation with the definition of a function, and the class-builder with the axiom schema of class-comprehension, are instances. | Optional |
| `## _Proof_` | The proof. | Required for a `theorem` whose `ready` is `true`; absent from an `axiom` |
| `## _Remark_` | Further discussion of the node. | Optional |

The use of uppercase letters for classes and lowercase letters for their members, which the opening node calls a convention of reading, is a convention that eliminates nothing and marks no second sort. It is the same kind of entry, and it stands in the opening node because that node has no headings.

Under `## _Remark_`, every remark opens with an h3 title, even when there is only one:

```markdown
## _Remark_

### On the quantifier of the axiom

…
```

No other heading of level 1 or 2 stands in the body.

## The opening node

The opening node is the note `classes-and-sets.md` at the vault root. It states the background logic of MK, its primitives, and the abbreviations that every subject uses: class, membership, set, proper class, subclass, proper subclass, and, when both classes are sets, subset and superset. A word that it defines is not linked when another note uses it, as `prose.md` § Links states. It stands at the vault root, outside `wiki-nodes/`, because it belongs to no subject and is read before every subject; it is nonetheless a wiki-node, paired with Lean modules and reviewed for coverage like every other.

1. Its `type` is `opening`, and no other note has that type. Its front matter, aliases, and status follow the sections above.
2. Its `lean` lists exactly the vault modules, in the order of their imports, and the header of each vault module names it.
3. Its body is continuous prose, as the opening of a monograph is, and has no heading of any level. It treats four matters in this order. The first is the background logic: the logic and its sorts, how formulas are built, and what an axiom schema stands for. The second is the objects and the primitives of the theory and the place of identity; there the intuition of a class as a collection may stand, marked as an intuition, since the theory does not define the word. The third is the abbreviations of the metalanguage, each written as a formula of the primitive language with the words that read it, together with each claim of a vault module that is not a primitive and its reason. The last is how the Lean modules render the logic.
4. Coverage is as for every node: every declaration of the vault modules is recoverable from the body, and everything the body claims is stated by one of them. The paragraphs on the background logic and on its rendering in Lean describe the framework in which the declarations are made and are not part of that agreement, and a word that only reads an abbreviation, such as “proper class” for a class that is not a set, is not a further claim.
5. It stands in no review file; it is read before every review file.

## Several proofs of one theorem

A theorem that has several proofs is split into several wiki-nodes, one for each proof, and each has its own module. One proof is the main node: it is the proof that needs the fewest axioms, and it takes aliases by the rules above. Every other node has exactly one alias, the title of the main node followed by what distinguishes it, such as `… via Foundation`. Its `## _Statement_` is one sentence that links to the statement of the main node, and its `## _Proof_` gives its own proof. Its module is named after the main module with the same distinction, such as `NaturalNumbersAreNotSelfContainedViaFoundation.lean`.

## Pairing

Each wiki-node pairs with the modules listed in its `lean` field, and each such module pairs with exactly one wiki-node.

| Constraint | Rule |
| --- | --- |
| A wiki-node | Lists in `lean` every module that it covers. |
| A paired module | Names exactly one wiki-node in its header, as `lean-link.md` states. |
| Helper lemmas in a paired module | Allowed, and not linked separately. |
| Forbidden | A header that names two nodes; a node whose `ready` is `true` and that has no module; a paired module whose node is absent. |

The barrel `lean/MkLib.lean`, companion API files, and verification modules are not paired; `lean-link.md` states the markers they carry instead.

The vault modules are a closed list: `lean/MkLib/Primitives.lean`, `lean/MkLib/IsElement.lean`, and `lean/MkLib/MemImpliesIsElement.lean`. They hold the primitives of the theory and the conventions of its logical setup, and every node may rely on them. They are paired with the opening node and with no other node. A change to them is a review item of `lean-trusted-base.md`. Adding a module to this list needs the approval of the human, and `vaultModules` in `.agents/skills/library-check/config/spec.json` is changed in the same change.

### Bundling

One wiki-node may cover several modules when their declarations are of the same kind, short, and genuinely parallel, as with injective, surjective, and bijective functions, or with a function and a function between $X$ and $Y$. A definition of an object may also stand in the node of the property that licenses it, when the defining clause names the unique set with a property, its uniqueness is the property that node defines, and its existence is the hypothesis of the clause; the value of a function stands in this way with the definition of a function. A relation, its domain, its range, the image under it, and its inverse stand in one node in the same way. Apart from that case, do not bundle declarations of different kinds, a declaration that needs its own proof or discussion, or concepts that are merely adjacent. A bundled node has one anchor, and its parts are not separately linked. Each module's declaration is still recoverable from the body, for instance as one displayed formula per concept. When a bundled declaration later needs its own treatment, it becomes its own wiki-node, and its module's header is changed to name the new node.

### Shorthands in a convention

A predicate, that is, a property of classes or a relation between classes, is a shorthand of a wiki-node when it is obtained from the notion that node states by existential quantification alone, or when it only gives that notion another name. Thus $X$ embeds into $Y$ when there is an injection between $X$ and $Y$ whose domain is $X$, and $X$ and $Y$ are equipotent when there is a bijection between $X$ and $Y$; the first is a shorthand of the injective node, and the second of the bijective node. A shorthand has no wiki-node and no Lean declaration of its own. It stands in the `## _Convention_` of the node it abbreviates, the host node, together with its notation if it has one, and the forms of its name are aliases of the host node by rules 3 and 4 of § Aliases. A link whose text names the shorthand points to the host node. A theorem whose claim is said with the shorthand keeps it in its title and its statement, as Embedding Is Transitive does, and its modules state the expansion, as `lean-workflow.md` § Statement style states.

The subsection does not cover a constant or an operation: it names a class, needs the license of § What licenses a definition, and keeps its own definition. Nor does it cover a predicate that joins the notions of several nodes or adds a condition of its own, as a function between $X$ and $Y$ whose domain is $X$ does. Such a predicate is a definition, bundled or not, under § Bundling, unless the convention of a node only gives it a name, as an appellation; a transformation, which is a function between $X$ and $X$ whose domain is $X$, is an instance. A notion that the `## _Statement_` of a node defines is not a shorthand, even when it is the existential closure of another notion that the same statement defines; being a relation, which is being a relation between some $X$ and some $Y$, is the instance. The abbreviations of the opening node are governed by § The opening node and not by this subsection. When it is doubtful whether a predicate is a shorthand, it is reported to the human, who decides.

A shorthand stays in its host node while it is used only as a way of saying its expansion. When it becomes the subject of a group of theorems of its own, or when its expansion makes the statements that use it hard to read, it is reported to the human. The human decides whether it becomes a wiki-node with a definition in Lean, or whether Lean writes it with a notation, and until then it stays in the convention.

## Coverage

The body of a wiki-node fully expresses the main declaration of every module it covers: its quantifiers, its hypotheses, and its conclusion. Lean may encode proof conveniences, such as `Fin n`, `Classical.choose`, or guard hypotheses; the node states the mathematical content.

| The node expresses | The node need not express |
| --- | --- |
| The main declaration of each covered module | Proof scripts and tactics |
| Side conditions that belong to the claim, such as $\IsElement(x)$ in comprehension | Helper lemmas in the same module |
| | Encoding details of Lean |
| | A lead-in of a definition that justifies the defining clause by citing an earlier wiki-node |

The node and the main declarations make the same mathematical claim, and the agreement holds in both directions: everything the main declarations state is recoverable from the body, and everything the body claims, apart from such a lead-in, is stated by a main declaration of a covered module. An appellation in `## _Convention_` adds no assertion, and the modules need not declare it. An equivalence in that section that only unfolds a definition already stated by this node, or by a node the section links, is recovered through that statement or that link, and the modules need not declare the shorthand. A claim that joins notions other nodes already state, or that draws one such notion from others, is expressed by naming those nodes. Their matrices are not copied into this node, and the agreement with Lean is read through those names. The absence of that copy is not a gap, and the copy is not put back in order to close one. The defining declaration of a definition is recovered in `## _Statement_`. A passage of `## _Remark_` that the text marks as an intuition, a picture, or a heuristic, as with “intuitively” or “in the picture”, asserts nothing in this sense, and no module need state it; a sentence of a remark without such a mark is checked as any other claim. A lead-in counts as one only when each claim in it links to an earlier wiki-node. When they diverge, fix the side that is wrong before `ready` is set to `true`, and say which side it was. No tool decides coverage; it is decided by reading, and the human has the last word.

### What licenses a definition

A definition introduces a name for a class: a constant, as $\emptyset$, or an operation on classes, as $Y \setminus X$. The name may be used only because the defining clause determines exactly one class for each choice of its parameters.

1. When the defining clause is the class-builder $\Class{x : \phi}$, with or without parameters, the license is one instance of the axiom schema of class-comprehension, and its uniqueness is the axiom of extensionality, as the node of that axiom states once under its convention and its remark. The statement invokes that axiom by its verb alias, as in `the empty class $\emptyset$ is [[axiom-schema-of-class-comprehension|defined]] by`, and the library check requires this link of every definition whose statement uses `\Class`. The defining module chooses the witness from that instance with `Classical.choose`, and nothing further is written or formalized. A constant and an operation are treated alike; in Lean they differ only in whether the definition takes arguments.
2. When the license is a claim that needs a proof of its own, that claim is a theorem, with its own wiki-node and module, read before the definition. The defining module imports that module and chooses its witness from the theorem, and the statement of the definition opens with a lead-in that links to it.
3. A lemma inside a defining module that proves such a claim for that module alone is a helper lemma and is not narrated. When its proof is more than an instance of class-comprehension, it is reported to the human, who decides whether it becomes a theorem of its own.

## Order follows Lean dependencies

If module B imports module A, the node of B is read after the node of A. Reading order is fixed by the review files, as `review.md` states. Within one node's `lean`, a module stands after every module it imports.

## Naming of variables

In notes and in Lean, classes are written with uppercase $X$, $Y$, $Z$, including witness classes; members are lowercase $x$, $z$; formula parameters are $x_1, \ldots, x_n$. In Lean, write `X Y : Class` and hypotheses `hX`, `hY`.

## Checking

```bash
python3 .agents/skills/library-check/scripts/check.py
```

Run it after any change to a wiki-node, to a Lean header, or to the location of a module, and before reporting work as done.
