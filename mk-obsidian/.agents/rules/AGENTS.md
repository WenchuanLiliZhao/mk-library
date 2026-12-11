# Rules

Add a rule as `.agents/rules/<name>.md`, and register it in the table below.

| Rule | What it states |
| --- | --- |
| [wiki-node.md](wiki-node.md) | What a wiki-node is, its filename and anchor, its front matter, the sections of its body, several proofs of one theorem, its pairing with Lean modules, bundling, shorthands in a convention, coverage, what licenses a definition, and order. Read it before adding, moving, or deleting a note under `wiki-nodes/`. |
| [lean-link.md](lean-link.md) | How a wiki-node and a Lean module name each other, the markers of modules that are not paired, and how links are kept true while notes change. Read it before touching a `lean` field or a Lean header. |
| [review.md](review.md) | What a review file is, its order, and where the human records a verdict. Read it before writing in `review/` or changing `drafted`, `ready`, `reviewed`, or `published` on a wiki-node. |
| [discussions.md](discussions.md) | What `discussions/` holds, what a discussion is not, and who opens one; the structure of a discussion stands in `discussions/AGENTS.md`. Read both before writing there. |
| [lean-workflow.md](lean-workflow.md) | Enrollment one pair at a time, the drafting cadence of a Lean module, the style of its statements, and companion API files. Read it before writing Lean. |
| [lean-trusted-base.md](lean-trusted-base.md) | Closed dependencies, the axiom whitelist, the one placeholder, banned constructs, the guarded files, and who commits. Guarded. Read it before writing Lean. |
| [example-verification.md](example-verification.md) | When an example is checked in Lean and how verification modules stay apart from the theory; where examples stand is not yet decided. |
| [prose.md](prose.md) | The register of statements, proofs, and exposition; notation through the macros file; proofs, formulas, links, headings, and typography in notes. Read it before writing a note. |
| [glossary.md](glossary.md) | The terms of the vault’s construction, each pointing to the file that fixes it, and where a mathematical term is read. |
