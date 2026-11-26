# User skills

Add a skill as `.agents/skills/user/<name>/SKILL.md`, and register it in the table below. Phereclus does not replace this file.

| Skill | Use it to |
| --- | --- |
| [library-check](library-check/SKILL.md) | Check statement ids, references, typography, and every Lean link in both directions, and list the theory-nodes with their modules. Run it after any change to a statement, a Lean header, or a module's location. |
| [trust-audit](trust-audit/SKILL.md) | Verify that a green build of `assets/lean` can be trusted: closed imports, banned constructs, the axiom whitelist, kernel replay, and the guarded files. Guarded. |
| [lean-audit](lean-audit/SKILL.md) | Audit Lean modules against the statement style of `lean-workflow.md`, read-only. |
| [node-review](node-review/SKILL.md) | Review or draft a theory-node on register and on coverage of its Lean, by two separate subagents. |
| [complete-prose](complete-prose/SKILL.md) | Complete a stretch of a page from a goal that the human states. |
| [migrate-from-tex](migrate-from-tex/SKILL.md) | Temporary. Migrate the theory-nodes of the foundations-of-mathematics skeleton, with their proofs and Lean, in one run, and keep the ledger by which the human reviews the result section by section. Delete this skill and this row when the migration is finished. |
