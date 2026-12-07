# Glossary

This glossary fixes the sense of the terms used in this vault, in its rules, its skills, its notes, and its Lean. Use a term here in the sense given. When a term is used in a new sense, or a new term is coined, add an entry in the same change.

## How to write an entry

1. Entries are in English and in alphabetical order within each section. The heading of an entry is the term in lowercase, unless it is a proper name or a code identifier.
2. The first sentence defines the term as a complete sentence with a finite verb: “A wiki-node is …”, not “Wiki-node: …”.
3. A workflow term then names where it is enacted, as a path from the vault root, for instance `.agents/rules/wiki-node.md`. A mathematical term names the wiki-node that defines it, by its path, and its macro in `.obsidian/plugins/latex-macros-preamble/data.json` when it has one. A term whose wiki-node is not yet in the vault says so, and the path is added when the node arrives.
4. An entry may add one sentence on what the term is not, when a confusion is likely.
5. An entry states usage and does not argue. A rule is changed in its rule file, not here.

## Workflow terms

### anchor

An anchor is the identifier by which one side of a Lean link names the other: the path of a wiki-node from the vault root, and the path of a Lean module from the vault root. Enacted in `.agents/rules/lean-link.md`. A printed name or number is never an anchor.

### companion API file

A companion API file is a new Lean module, named `<OldModule>Api.lean`, that states public lemmas derived from an old module without editing it. Enacted in `.agents/rules/lean-workflow.md`. It is not paired with a wiki-node.

### opening node

The opening node is the wiki-node `classes-and-sets.md` at the vault root, of type `opening`, which states the background logic, the primitives, and the basic abbreviations of MK, and which is paired with the vault modules. Enacted in `.agents/rules/wiki-node.md` § The opening node. It stands in no review file.

### review file

A review file is a note in `review/` that orders the wiki-nodes of one subject as the table of contents of a book. Enacted in `.agents/rules/review.md`. Each row names a node, repeats its `type`, and repeats `drafted`, `ready`, `reviewed`, and `published` as four checkboxes.

### trusted axiom

A trusted axiom is a constant listed in `lean/trusted-axioms.txt`, on which a declaration of the library may depend. Enacted in `.agents/rules/lean-trusted-base.md`.

### vault module

A vault module is one of the three Lean modules that hold the primitives of the theory and the conventions of its logical setup, `Primitives.lean`, `IsElement.lean`, and `MemImpliesIsElement.lean`, and on which every wiki-node may rely. Enacted in `.agents/rules/wiki-node.md` § Pairing. It is paired with the opening node and with no other node.

### wiki-node

A wiki-node is a note under `wiki-nodes/` that states one axiom, definition, or theorem, or is the opening node, and is paired with one or more Lean modules. Enacted in `.agents/rules/wiki-node.md`. A note in `discussions/` is not a wiki-node, whatever it states.

## Mathematical terms

### class

A class is an object of MK; every variable of the theory ranges over classes. Defined in `classes-and-sets.md` at the vault root. There are no objects of MK that are not classes.

### element

An element of a class is a member of that class. Running text uses this word when an object belongs to a class or lies in one. The word is not a bare predicate for $\IsElement(x)$; that use belongs to set. The phrase is fixed in `.agents/rules/prose.md`.

### image

The image of a class $A$ under a class $R$ is the class $R[A] := \Class{y : \exists x\,(x \in A \land \Tuple{x, y} \in R)}$. Its wiki-node is not yet in the vault. It is not the value of a function at a set.

### preimage

The preimage of a class $A$ under a class $R$ is the image of $A$ under the inverse relation, the class $R^{-1}[A]$. It is defined with the image, and it has no separate Lean declaration.

### set

A set is a class that is an element of some class; $\IsElement(x)$ abbreviates $\exists Y\,(x \in Y)$. Defined in `classes-and-sets.md` at the vault root, with the vault module `lean/MkLib/IsElement.lean`; macro `\IsElement`. Running text calls such a class a set.

### subclass

A class $X$ is a subclass of a class $Y$, written $X \subseteq Y$, when every member of $X$ is a member of $Y$. Defined in `classes-and-sets.md` at the vault root, with the vault module `lean/MkLib/Primitives.lean`. A proper subclass, written $X \subsetneq Y$, is a subclass that is not equal to $Y$.

### universal class

The universal class is the class of all elements, $\Universe := \Class{x : \IsElement(x)}$; macro `\Universe`. Its wiki-node is not yet in the vault. It is not the domain of discourse, which is not an object of MK.

### value

The value of a function $f$ at a set $x$ in the domain of $f$ is the unique class $y$ such that $\Tuple{x, y} \in f$. This is written $y = f(x)$. Its wiki-node is not yet in the vault. Running text sometimes calls this value the image of $x$ under $f$; that name and the image of a class are different objects.
