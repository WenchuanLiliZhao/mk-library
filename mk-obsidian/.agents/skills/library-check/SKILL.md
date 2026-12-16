---
name: library-check
description: Checks the wiki-nodes, the review base, wikilinks, typography, and every Lean link in both directions of this vault, read-only. Use it after changing a wiki-node, a Lean header, or a module's location, and before reporting work as done.
---

# Library check

The check reads the wiki-nodes, the review base, and the Lean modules under `lean/MkLib/`, and reports where they disagree with `.agents/rules/wiki-node.md`, `.agents/rules/lean-link.md`, `.agents/rules/review.md`, and `.agents/rules/prose.md`. It never writes a file.

## Run

From the vault root:

```bash
python3 .agents/skills/library-check/scripts/check.py
python3 .agents/skills/library-check/scripts/check.py --inventory
python3 .agents/skills/library-check/scripts/check.py --json
python3 .agents/skills/library-check/scripts/check.py --root /path/to/vault
```

The vault root defaults to the directory that contains this skill. `--inventory` lists every wiki-node with its type, its `status`, and its modules. `--json` prints `{"findings": [...], "inventory": [...]}` instead of the text report. Exit 0 means no error, 1 at least one error, and 2 a setup error. Warnings do not change the exit code. The last line of the text report is `N errors, M warnings`.

## Checks

| # | Check | Severity |
| --- | --- | --- |
| 1 | Front matter is present and holds exactly the configured fields: `aliases` and `lean` are lists, `type`, `status`, `category`, `sub-category`, and `update` are scalars, the type is known, and `status` is `drafted`, `ready`, or `reviewed`. `category` and `sub-category` are non-empty strings. `category` is the subject directory’s name, with each hyphen turned into a space and each word capitalized. The opening node’s `category` is `Opening`. The opening node’s `sub-category` is `Opening`, and no other node has `sub-category` `Opening`. `update` is a real calendar date. The opening note exists and is the only note of type opening. | error |
| 2 | Aliases are non-empty, the first alias is the title, and the filename is the slug of that title. The slug is not an alias when it contains a hyphen. No alias is shared by two wiki-nodes, and every Markdown filename stem in the vault other than `AGENTS` is unique. A file under `draft/` is left out of that comparison. A wiki-node other than the opening node stands in a subject directory, and the opening node stands at the root of `wiki-nodes/`. | error; a repeated alias inside one node is a warning |
| 3 | A node whose `status` is `drafted` lists no module, apart from the opening node, whose `lean` is the vault modules, and a node whose `status` is `ready` or `reviewed` lists at least one. A type that requires a proof has a proof section when `status` is `ready` or `reviewed`. | error |
| 4 | The body of every node, the opening node included, uses only the configured h2 sections, each at most once and in the configured order, with the required sections present and the forbidden sections absent. A remark section consists of h3 remarks. A declaration section consists of h3 entries, and each entry is a list of items whose labels are the configured ones, in the configured order and multiplicities. A theorem has no declaration section. A todo block and an issue block, as `.agents/rules/wiki-node.md` § Blocks states, are not read as the content of a section. | error |
| 5 | Every Lean link holds in both directions. Each listed module exists and names that wiki-node, and each paired module is listed by the wiki-node it names. Each vault module names the opening node, the opening node lists exactly those modules, and no other node lists one. A `mklib:link vault` marker is obsolete. The barrel has no marker and is listed by no node. | error |
| 6 | Every wikilink in a wiki-node has display text, and its target is a path relative to the linking note, without a leading `/` or `./` and without a `.md` suffix. The target resolves to a file in the vault, and the written path is the shortest relative path from the linking note. When the target is a wiki-node, the text equals one of its aliases, with any article outside the link. No wiki-node links to the opening node. An embed is resolved and need not carry display text. | error |
| 7 | In one node's module list, a module stands after every module it imports, directly or through other modules under `lean/MkLib/`. | error |
| 8 | Text outside formulas and code contains no bold except a claim sentence `**Claim: ….**` at the start of a line inside `## _Proof_`, no straight double quote, TeX quote, TeX dash, `\emph{`, `\textit{`, `\textbf{`, or tilde. A formula is wrapped in `$` or in `$$` on its own line; `\(...\)`, `\[...\]`, and `$$` on the same line as the formula are rejected. A display that continues the preceding sentence, or that the sentence continues after, is not set off by a blank line. The prose of a correspondence comment, after its marker, is read the same way for a straight double quote, a TeX quote, a TeX dash, an ASCII apostrophe, and a tilde. A mark inside a formula or a code span of that comment is not read. The text of a todo block or an issue block is not read. | error for a formula delimiter, `\(...\)`, `\[...\]`, or `$$` on the same line as the formula; every other finding of this check is a warning |
| 9 | The review base at the configured path exists and parses. Every view has the configured layout. Each category of a wiki-node other than the opening node is a subject, and that subject has one view of the same name, grouped by `sub-category`. Its `manualOrder` lists the opening node and every node of the subject once: an entry that is not a wiki-node, a repeated entry, a node of another category, and a missing node are errors. Its `groupOrder` lists each `sub-category` of those nodes once, with `Opening` first: a missing value, a value no listed node has, a repeat, and `Opening` not first are errors. The overview view named in the configuration exists and groups by `category`. Its `manualOrder` is the opening node followed, for each subject in the overview’s `groupOrder`, skipping `Opening`, by that subject view’s reading order without the opening node. The first position where the two differ is an error, as is an entry that is not a wiki-node and a repeated entry. Its `groupOrder` is `Opening` followed by each subject once. A view with any other name is not read. The reading order of a view is the groups of `groupOrder`, and within a group the order of `manualOrder`; a group value absent from `groupOrder` follows the listed groups. A node whose module imports a module of a second node stands after that second node in the reading order of each subject view and of the overview. | error |
| 10 | Every control word in a formula of a wiki-node is a macro from the macros file or a standard command. A macro is followed by as many brace groups as its definition takes. A standard command followed by a brace group that a macro's definition contains, as `\mathcal{P}` inside `\Power`, is rejected in favour of that macro. An alphabet command such as `\mathrm` sets one letter; with a brace group of more than one letter, as `\mathrm{Min}`, it is rejected. `\begin` and `\end` name an allowed environment. Escaped braces and a vertical bar are rejected, and the other listed control symbols are allowed. A local definition is rejected. The macros file must parse, and each entry has a non-empty name, definition, and usage, with a unique name of ASCII letters. A formula inside a todo block or an issue block is not read. | error; a macros file or spec.json that differs from HEAD is a warning |
| 11 | The statement of a definition that uses the class-builder macro links the node that licenses it, the axiom schema of class-comprehension. A definition licensed by a theorem is read by the reviewer, not by this check. The macro and the license link are read in the statement apart from a todo block or an issue block. | error |
| 12 | A comment `mklib:note` has the form `-- mklib:note human YYYY-MM-DD: <reason>` and stands in a module paired with a wiki-node. | error |
| 13 | An Obsidian comment in a wiki-node body is a correspondence comment. Its opening `%%` and its closing `%%` stand on lines of their own, the next line is “This comment belongs to the nearest paragraph above, and what follows states that paragraph in full.”, a blank line follows that sentence, and at least one non-blank line follows the blank line. The comment stands in `## _Statement_` or `## _Proof_`. Going upward, at most one blank line stands before the nearest non-blank line, and that line is not a heading and not the close of another comment. A `%%` inside a fenced block, inline code, or a formula is not read. A wiki-node has no HTML comment outside a fenced block, inline code, or a formula. A comment inside a todo block or an issue block is not read. | error |

## Configuration

The script reads `config/spec.json` on every run. That file holds the front-matter fields, the allowed types, the allowed values of `status`, the body sections in order, the sections every node must contain, the sections forbidden for a given type, the types that require a proof, the vault modules, and the barrel path. Under `declaration` it holds the entry labels in their fixed order, each with its minimum and maximum multiplicity. Under `definitionLicense` it holds the class-builder macro and the path of the node that a definition using it must link. Under `opening` it holds the path and the type of the opening node. Under `review` it holds the path of the review base, the layout of its views, and the name of the overview view. Under `notation` it holds the path of the macros file, the allowed environments, and the standard commands. The list of standard commands and data.json are changed by the human only.

## Tests

From the vault root:

```bash
python3 -m unittest discover -s .agents/skills/library-check/scripts -p 'test_*.py'
```
