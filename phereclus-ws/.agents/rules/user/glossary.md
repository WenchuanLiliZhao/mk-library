# Glossary

This glossary fixes the sense of the terms used in this library, in its rules, its skills, its pages, and its Lean. Use a term here in the sense given. When a term is used in a new sense, or a new term is coined, add an entry in the same change.

## How to write an entry

1. Entries are in English and in alphabetical order within each section. The heading of an entry is the term in lowercase, unless it is a proper name or a code identifier.
2. The first sentence defines the term as a complete sentence with a finite verb: “A theory-node is …”, not “Theory-node: …”.
3. A workflow term then names where it is enacted, as a path relative to the workspace root, for instance `.agents/rules/user/theory-node.md`. A mathematical term names the theory-node that defines it, by its anchor `<notebook-id>/<statement-id>`, and its macro in `settings.json` when it has one.
4. An entry may add one sentence on what the term is not, when a confusion is likely.
5. An entry states usage and does not argue. A rule is changed in its rule file, not here.

## Workflow terms

### anchor

An anchor is the identifier by which one side of a Lean link names the other: `<notebook-id>/<statement-id>` for a theory-node, the word `workspace` for the whole workspace, and a path from the workspace root for a Lean module. Enacted in `.agents/rules/user/lean-link.md`. A title or a printed number is never an anchor.

### companion API file

A companion API file is a new Lean module, named `<OldModule>Api.lean`, that states public lemmas derived from an old module without editing it. Enacted in `.agents/rules/user/lean-workflow.md`. It is not paired with a theory-node.

### theory-node

A theory-node is a statement of kind `axiom`, `definition`, `theorem`, `lemma`, or `corollary`, which is stated in a page and paired with one or more Lean modules. Enacted in `.agents/rules/user/theory-node.md`. A `remark`, `example`, `note`, or `notation` statement is not a theory-node.

### trusted axiom

A trusted axiom is a constant listed in `assets/lean/trusted-axioms.txt`, on which a declaration of the library may depend. Enacted in `.agents/rules/user/lean-trusted-base.md`.

### workspace module

A workspace module is one of the three Lean modules that hold the primitives of the theory and the conventions of its logical setup, `Primitives.lean`, `IsElement.lean`, and `MemImpliesIsElement.lean`, and that concern the whole workspace rather than any theory-node. Enacted in `.agents/rules/user/theory-node.md` § Pairing. It carries the header marker `mklib:link workspace`, and no page comment names it.

## Mathematical terms

### element

An element of a class is a member of that class. The word is not a bare predicate for \(\IsElement(x)\); that use belongs to set. The phrase is fixed in `.agents/rules/user/prose.md`.

### image

The image of a class \(A\) under a class \(R\) is the class \(R[A] := \{y : \exists x\,(x \in A \land \langle x, y \rangle \in R)\}\). Defined by `OOmU2-javcTjXeumC1sWZ/Vt3pN8wKqL2mR6sY0aHcE`. It is not the value of a function at a set.

### preimage

The preimage of a class \(A\) under a class \(R\) is the image of \(A\) under the inverse relation, the class \(R^{-1}[A]\). Defined by `OOmU2-javcTjXeumC1sWZ/Vt3pN8wKqL2mR6sY0aHcE`. It is a name for that image, and it has no separate Lean declaration.

### set

A set is a class that is an element of some class; \(\IsElement(x)\) abbreviates \(\exists Y\,(x \in Y)\). Defined in the workspace module `assets/lean/MkLib/IsElement.lean`, not in a theory-node; macro `\IsElement`. Running text calls such a class a set.

### universal class

The universal class is the class of all elements, \(\mathscr{U} := \{x : \mathfrak{M}(x)\}\). Defined by `OOmU2-javcTjXeumC1sWZ/l9IKbI1G_qv0xIpsEn4ca`; macro `\Universe`. It is not the domain of discourse, which is not an object of MK.

### value

The value of a function \(f\) at a set \(x\) in the domain of \(f\) is the unique class \(y\) such that \(\langle x, y \rangle \in f\). This is written \(y = f(x)\). Defined by `OOmU2-javcTjXeumC1sWZ/MNE4cr6fJuhC6PZCXqEXd`. Running text sometimes calls this value the image of \(x\) under \(f\); that name and the image of a class are different objects.
