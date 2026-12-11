# MK library vault

This folder is an Obsidian vault that states the theory of Morse–Kelley set theory (MK) as notes and checks each axiom, definition, and theorem in Lean. It is self-contained: its rules, skills, notes, notation, and Lean project all stand inside it.

## Directories

| Directory | Holds |
| --- | --- |
| `.agents/` | The rules (`rules/`) and the skills (`skills/`) of the vault. |
| `.obsidian/` | The configuration of Obsidian and its plugins. |
| `lean/` | The Lean project: `lakefile.lean`, `lean-toolchain`, `trusted-axioms.txt`, the barrel `MkLib.lean`, and the modules under `MkLib/`. Build it with `cd lean && lake build`. |
| `wiki-nodes/` | The wiki-nodes, one subdirectory per subject. Each states one axiom, definition, or theorem and is paired with Lean modules. |
| `review/` | One review file per subject: the reading order of its wiki-nodes, as the table of contents of a book. |
| `discussions/` | The record of important discussions between the author and an AI or other people, in prose and not paired with Lean. `discussions/AGENTS.md` fixes their structure. |
| `authors/` | One note per person who speaks in a discussion. Its first alias is the name that the discussion prints. |
| `figures/` | The figures of the notes, one subdirectory per subject. A figure usually has its own directory. The variants of one drawing may share one directory and one script, which writes one SVG for each variant. Each SVG name is unique in the vault. The skill `figures` governs them. |

At the root stands the opening node, `classes-and-sets.md`, which states the background logic, the primitives, and the basic abbreviations of MK, and is paired with the vault modules. Read it before any subject.

The notation of every formula is the list `macros` in `.obsidian/plugins/latex-macros-preamble/data.json`, which the plugin `latex-macros-preamble` loads. That file is the only source of notation in the vault, and only the human changes it. A formula uses its macros and the standard symbols that the library check admits, and nothing else; `.agents/rules/prose.md` § Notation states the details. A wiki-node records a notation, an eliminable shorthand, or an appellation in `## _Convention_`, as `.agents/rules/wiki-node.md` states. That section is not the macros file.

## Rules and skills

Before reading or changing a file here, read the rule that governs it and the skill that covers the task.

- The rules are indexed in `.agents/rules/AGENTS.md`.
- The skills are indexed in `.agents/skills/AGENTS.md`.

Before reporting work as done, run the library check, and, when Lean changed, the trust audit:

```bash
python3 .agents/skills/library-check/scripts/check.py
bash .agents/skills/trust-audit/scripts/trust-audit.sh
```
