# Glossary

This glossary records the terms of the vault’s construction: the objects an agent must find in order to read or change the notes, the Lean, and the checks. Each entry names the file that fixes the term, so that a prompt can point there. Use a term here in the sense given. When a term of the construction is used in a new sense, or a new such term is coined, add an entry in the same change. A mathematical term is not entered here; § Mathematics states where its sense is read.

## How to write an entry

1. Entries are in English and in alphabetical order within each section. The heading of an entry is the term in lowercase, unless it is a proper name or a code identifier.
2. The first sentence defines the term as a complete sentence with a finite verb: “A wiki-node is …”, not “Wiki-node: …”.
3. An entry names where the term is enacted, as a path from the vault root, for instance `.agents/rules/wiki-node.md`.
4. An entry may add one sentence on what the term is not, when a confusion is likely.
5. An entry states usage and does not argue. A rule is changed in its rule file, not here.

## Workflow terms

### anchor

An anchor is the identifier by which one side of a Lean link names the other: the path of a wiki-node from the vault root, and the path of a Lean module from the vault root. Enacted in `.agents/rules/lean-link.md`. A printed name or number is never an anchor.

### author node

An author node is a note `authors/<slug>.md` for one person who speaks in a discussion, whose first alias is the name that the discussion prints. Enacted in `discussions/AGENTS.md` § Authors. It is not a wiki-node, and an AI has no author node.

### companion API file

A companion API file is a new Lean module, named `<OldModule>Api.lean`, that states public lemmas derived from an old module without editing it. Enacted in `.agents/rules/lean-workflow.md`. It is not paired with a wiki-node.

### convention

A convention of a wiki-node is an entry of its section `## _Convention_`: a notation, an eliminable shorthand, or an appellation tied to a notion the statement has already laid down. An eliminable shorthand may carry the equivalence that eliminates it, and that equivalence is mathematical content of the section. An appellation adds no symbol and no assertion. Enacted in `.agents/rules/wiki-node.md` § Body. The convention of reading in `classes-and-sets.md`, by which uppercase and lowercase mark no second sort, is a convention with no eliminating equivalence. The word does not name the macros of formulas; those are fixed in `.agents/rules/prose.md` § Notation.

### discussion

A discussion is a note `discussions/<YYYY>/<MM>/<DD>-<slug>.md` that records an important exchange between the author and an AI or other people. Its chat is a sequence of turns under speaker headings, and its decision states what was decided and the changes made because of it. Enacted in `.agents/rules/discussions.md` and `discussions/AGENTS.md`. It is not a wiki-node, whatever it states.

### host node

The host node of a shorthand is the wiki-node whose notion the shorthand abbreviates, and in whose `## _Convention_` the shorthand stands. Enacted in `.agents/rules/wiki-node.md` § Shorthands in a convention. The injective node is the host node of embedding.

### opening node

The opening node is the wiki-node `classes-and-sets.md` at the vault root, of type `opening`, which states the background logic, the primitives, and the basic abbreviations of MK, and which is paired with the vault modules. Enacted in `.agents/rules/wiki-node.md` § The opening node. It stands in no review file.

### review file

A review file is a note in `review/` that orders the wiki-nodes of one subject as the table of contents of a book. Enacted in `.agents/rules/review.md`. Each numbered item names a node, repeats its `type` as a capitalized word, and repeats `drafted`, `ready`, `reviewed`, and `published` as four task boxes.

### shorthand

A shorthand is a predicate obtained from the notion of one wiki-node by existential quantification alone, or a second name for that notion, which has no wiki-node and no Lean declaration of its own. Enacted in `.agents/rules/wiki-node.md` § Shorthands in a convention and `.agents/rules/lean-workflow.md` § Statement style. The eliminable shorthand of the entry convention is the wider term; a shorthand in this sense is one kind of it.

### trusted axiom

A trusted axiom is a constant listed in `lean/trusted-axioms.txt`, on which a declaration of the library may depend. Enacted in `.agents/rules/lean-trusted-base.md`.

### vault module

A vault module is one of the three Lean modules that hold the primitives of the theory and the conventions of its logical setup, `Primitives.lean`, `IsElement.lean`, and `MemImpliesIsElement.lean`, and on which every wiki-node may rely. Enacted in `.agents/rules/wiki-node.md` § Pairing. It is paired with the opening node and with no other node. That sense of convention is the logical setup, not the section `## _Convention_`.

### wiki-node

A wiki-node is a note under `wiki-nodes/` that states one axiom, definition, or theorem, or is the opening node, and is paired with one or more Lean modules. Enacted in `.agents/rules/wiki-node.md`. A note in `discussions/` is not a wiki-node, whatever it states.

## Mathematics

A mathematical term is read from the vault, and this glossary does not define one. The primitives and the basic abbreviations are stated in the opening node `classes-and-sets.md`. Every later notion is stated in its wiki-node under `wiki-nodes/`; the review file of the subject gives the order in which those nodes are read, and the filename is the slug of the node’s title. The notation of a formula is the entry of that symbol in `.obsidian/plugins/latex-macros-preamble/data.json`, as `.agents/rules/prose.md` § Notation states. An agent takes the sense and the wording from those notes.
