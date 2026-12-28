# Rules

Add a rule as `.agents/rules/<name>.md`, and register it in the table below.

| Rule | What it states |
| --- | --- |
| [no-restatement.md](no-restatement.md) | What the notes hold and what the rules hold. Read it before writing or changing any rule, skill, or index. |
| [wiki-node.md](wiki-node.md) | What a wiki-node is, its filename and anchor, its front matter, the sections of its body, the todo block and the issue block, several proofs of one theorem, its pairing with Lean modules, bundling, shorthands in a convention, coverage, what licenses a definition, the verification of a definition, and order. Read it before adding, moving, or deleting a note under `wiki-nodes/`, and when an agent finds a todo block or an issue block. |
| [declaration.md](declaration.md) | What a declaration form is, the entries of a section `## _Declaration_`, which forms a note may write, and how an entry is worded. Read it before writing or reviewing a `## _Declaration_`, or a passage that declares a variable. |
| [lean-link.md](lean-link.md) | How a wiki-node and a Lean module name each other, the markers of modules that are not paired, and how links are kept true while notes change. Read it before touching a `lean` field or a Lean header. |
| [review.md](review.md) | What the review base is, how it orders the wiki-nodes, and how that order is kept. Read it before writing in `review/`, and before adding, deleting, or moving a wiki-node or changing its `sub-category`. |
| [lean-workflow.md](lean-workflow.md) | Enrollment one pair at a time, the drafting cadence of a Lean module, the style of its statements, and companion API files. Read it before writing Lean. |
| [lean-trusted-base.md](lean-trusted-base.md) | Closed dependencies, the axiom whitelist, the one placeholder, banned constructs, the guarded files, and who commits. Guarded. Read it before writing Lean. |
| [example-verification.md](example-verification.md) | When an example is checked in Lean and how verification modules stay apart from the theory. Read it before writing an example or a verification module. |
| [prose.md](prose.md) | The requirements that every passage meets: agreement with the Lean proof, correspondence comments, the scope of a variable, notation through the macros file, formula delimiters, the form of links, and headings. The default style in which an agent drafts: register, proofs, displays, long formulas, links, and typography. Read it before writing a note. |
| [reports.md](reports.md) | When a failure on a passage revised by the human becomes a report, where the report stands, its layout, and how it is closed. Read it before writing in `reports/`, and whenever a check or a review fails on such a passage. |
| [glossary.md](glossary.md) | The terms of the vault’s construction, each pointing to the file that fixes it, and where a mathematical term is read. |
