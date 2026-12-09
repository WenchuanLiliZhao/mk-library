# Skills

Add a skill as `.agents/skills/<name>/SKILL.md`, and register it in the table below.

| Skill | Use it to |
| --- | --- |
| [library-check](library-check/SKILL.md) | Check the wiki-nodes, the review files, the links between notes, typography, and every Lean link in both directions, and list the wiki-nodes with their modules. Run it after any change to a wiki-node, a Lean header, or a module's location. |
| [trust-audit](trust-audit/SKILL.md) | Verify that a green build of `lean/` can be trusted: closed imports, banned constructs, the axiom whitelist, kernel replay, and the guarded files. Guarded. |
| [lean-audit](lean-audit/SKILL.md) | Audit Lean modules against the statement style of `lean-workflow.md`, read-only. |
| [node-review](node-review/SKILL.md) | Review or draft a wiki-node on register and on coverage of its Lean, by two separate subagents. |
| [complete-prose](complete-prose/SKILL.md) | Complete a stretch of a note from a goal that the human states. |
| [writing](writing/SKILL.md) | Write a note. A passage may keep an intuition the language does not underwrite. A recovery is written once for a given intuitive method; where a similar method is already earlier in the reading order, nothing further is written. A clause that already names a concept carries no parenthetical definition link. An axiom or a famous theorem is cited by its name, and the name is the link. The article stands outside that link, and the sentence does not restate the instance the linked node already states. A proof follows its Lean argument as a traditional narrative, not as a trace of tactics. Scenes are indexed from the skill and written in `config/`. |
| [figures](figures/SKILL.md) | Draw a still figure for a note as an SVG written by a script, 700 px wide, in the text inks of the page, and place it in a figure callout whose width the plugin `mk-figure` sets. |
| [migrate-to-vault](migrate-to-vault/SKILL.md) | Temporary, invoked by the human only. Migrate wiki-nodes and their Lean from `phereclus-ws` and the TeX skeleton as far as a target the human names (a milestone node, a section, or a chapter), writing each unit anew under the rules of this vault with the sources as references, and keep the ledger. When nothing is left, it asks whether to delete itself and the migration context. |
