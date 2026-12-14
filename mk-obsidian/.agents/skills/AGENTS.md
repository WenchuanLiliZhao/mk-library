# Skills

Add a skill as `.agents/skills/<name>/SKILL.md`, and register it in the table below.

| Skill | Use it to |
| --- | --- |
| [library-check](library-check/SKILL.md) | Check the wiki-nodes, the review files, the links between notes, typography, and every Lean link in both directions, and list the wiki-nodes with their modules. Run it after any change to a wiki-node, a Lean header, or a module's location. |
| [trust-audit](trust-audit/SKILL.md) | Verify that a green build of `lean/` can be trusted: closed imports, banned constructs, the axiom whitelist, kernel replay, and the guarded files. Guarded. Use it with `--draft` while drafting, and without flags before every commit or when the human asks whether a green build can be trusted. |
| [lean-audit](lean-audit/SKILL.md) | Audit Lean modules against the statement style of `lean-workflow.md`, read-only. Use it after a pair is complete, when a section is finished, or when the human asks for a style audit of Lean. |
| [node-review](node-review/SKILL.md) | Review or draft a wiki-node on coverage of its Lean and, for the drafts of an agent, on register, by two separate subagents. Use it when enrolling a wiki-node, before a node becomes ready, when a statement or a proof is rewritten, or when the human asks whether a node and its Lean agree. |
| [complete-prose](complete-prose/SKILL.md) | Complete a stretch of a note from a goal that the human states. |
| [writing](writing/SKILL.md) | Write or revise the prose of a note. Its scenes stand in `config/`. |
| [figures](figures/SKILL.md) | Draw a still figure for a note. Use it when adding or changing a figure of a note, a figure callout, or a script under `figures/`. |
| [migrate-to-vault](migrate-to-vault/SKILL.md) | Temporary, invoked by the human only. Migrate wiki-nodes and their Lean up to a target the human names, and keep the ledger. |
| [check-note](check-note/SKILL.md) | Invoked by the human only. Check one wiki-node for the correspondence of its prose with its Lean, and list suggestions on its English grammar and its wikilinks. |
