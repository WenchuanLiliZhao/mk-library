# User rules

Add a rule as `.agents/rules/user/<name>.md`, and register it in the table below. Phereclus does not replace this file.

| Rule | What it states |
| --- | --- |
| [theory-node.md](theory-node.md) | What a theory-node is, its id, its pairing with Lean modules, bundling, coverage, existence that licenses a definition, order, and the prose-only notebooks. Read it before adding, moving, or deleting a statement of kind `axiom`, `definition`, `theorem`, `lemma`, or `corollary`. |
| [lean-link.md](lean-link.md) | The fixed comment forms that link a page to a Lean module, on both sides, and how links are kept true while pages change. Read it before touching a `mklib:` comment or a Lean header. |
| [lean-workflow.md](lean-workflow.md) | Enrollment one pair at a time, the drafting cadence of a Lean module, the style of its statements, and companion API files. Read it before writing Lean. |
| [lean-trusted-base.md](lean-trusted-base.md) | Closed dependencies, the axiom whitelist, the one placeholder, banned constructs, the guarded files, and who commits. Guarded. Read it before writing Lean. |
| [example-verification.md](example-verification.md) | When an example is checked in Lean and how verification modules stay apart from the theory. |
| [prose.md](prose.md) | The register of statements, proofs, and exposition; notation through `settings.json`; proofs, formulas, references, headings, and typography in pages. Read it before writing a page. |
| [glossary.md](glossary.md) | The sense of the terms used in this library, and how to add an entry. |
