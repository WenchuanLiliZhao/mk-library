# Glossary

This glossary records the terms of the vault’s construction: the objects an agent must find in order to read or change the notes, the Lean, and the checks. Each entry names the file that fixes the term, so that a prompt can point there. Use a term here in the sense given. When a term of the construction is used in a new sense, or a new such term is coined, add an entry in the same change. A mathematical term is not entered here; § Mathematics states where its sense is read.

## How to write an entry

1. Entries are in English and in alphabetical order within each section. The heading of an entry is the term in lowercase, unless it is a proper name or a code identifier.
2. An entry has at most two sentences. The first says what the term names, in a few words, as a complete sentence with a finite verb. The second names the file and the section that fix the term.
3. A rule is changed in its rule file, not here.

## Workflow terms

### anchor

An anchor is the path by which one side of a Lean link names the other. It is fixed in `.agents/rules/lean-link.md` § Anchors.

### category

A category is the subject of the directory that holds a wiki-node. It is fixed in `.agents/rules/wiki-node.md` § Category.

### companion API file

A companion API file is a Lean module that states public lemmas derived from an old module. It is fixed in `.agents/rules/lean-workflow.md` § Companion API files.

### convention

A convention is an entry of a wiki-node’s section `## _Convention_`. It is fixed in `.agents/rules/wiki-node.md` § Body.

### correspondence comment

A correspondence comment is an Obsidian comment, delimited by `%%`, that belongs to a paragraph of a wiki-node and states that paragraph in full. It is fixed in `.agents/rules/prose.md` § Correspondence comments.

### declaration form

A declaration form is a phrase that introduces a variable and puts a condition on it in force, and it stands in an entry of a section `## _Declaration_`. It is fixed in `.agents/rules/declaration.md` § Declaration forms; a “declaration” without “form” or “section” in the rules is a Lean declaration.

### host node

The host node of a shorthand is the wiki-node in whose `## _Convention_` the shorthand stands. It is fixed in `.agents/rules/wiki-node.md` § Shorthands in a convention.

### issue block

An issue block is a callout in a wiki-node that records unfinished work an agent does not take up. It is fixed in `.agents/rules/wiki-node.md` § The issue block.

### opening node

The opening node is the wiki-node `wiki-nodes/opening.md`. It is fixed in `.agents/rules/wiki-node.md` § The opening node.

### report

A report is a file in `reports/` that puts before the human a failure on a passage the human has revised. It is fixed in `.agents/rules/reports.md`.

### review base

The review base is the base `review/node-review.base`, which fixes the order in which the wiki-nodes are read. It is fixed in `.agents/rules/review.md` § What the review base is.

### shorthand

A shorthand is a predicate that abbreviates the notion of one wiki-node and has no node of its own. It is fixed in `.agents/rules/wiki-node.md` § Shorthands in a convention and in `.agents/rules/lean-workflow.md` § Statement style.

### sub-category

A sub-category is the group under which a wiki-node stands in the view of its subject in the review base. It is fixed in `.agents/rules/wiki-node.md` § Sub-category.

### todo block

A todo block is a callout in a wiki-node that records a temporary task an agent carries out and then removes. It is fixed in `.agents/rules/wiki-node.md` § The todo block.

### trusted axiom

A trusted axiom is a constant listed in `lean/trusted-axioms.txt` on which a declaration of the library may depend. It is fixed in `.agents/rules/lean-trusted-base.md` § The axiom whitelist.

### vault module

A vault module is one of the Lean modules that hold the primitives and the logical setup, and it is paired with the opening node. It is fixed in `.agents/rules/wiki-node.md` § Pairing; “convention” in that Lean sense means the logical setup, not `## _Convention_`.

### verification

The verification of a definition is its section `## _Verification_`, which records the existence claim from which a defining module chooses a class and what the module then proves of that class; it is neither a verification module of `.agents/rules/example-verification.md` nor the checks of `.agents/rules/lean-workflow.md` § Verification. It is fixed in `.agents/rules/wiki-node.md` § Verification.

### wiki-node

A wiki-node is a note under `wiki-nodes/` that states one axiom, one definition, or one theorem, or is the opening node, and that is paired with Lean. It is fixed in `.agents/rules/wiki-node.md`.

## Mathematics

A mathematical term is read from the notes, and this glossary does not define one. It is read in the opening node `wiki-nodes/opening.md` or in the wiki-node that states it. The macros of a formula are fixed in `.agents/rules/prose.md` § Notation, and the basic notation stands in `wiki-nodes/opening.md` § Convention.
