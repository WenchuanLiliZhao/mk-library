# MK library vault

This folder is an Obsidian vault that states the theory of Morse–Kelley set theory (MK) as notes and checks each axiom, definition, and theorem in Lean. It is self-contained: its rules, skills, notes, notation, and Lean project all stand inside it.

## Directories

| Directory | Holds |
| --- | --- |
| `.agents/` | The rules and the skills of the vault. |
| `.obsidian/` | The configuration of Obsidian and its plugins. |
| `lean/` | The Lean project. |
| `wiki-nodes/` | The wiki-nodes. Each subject has one subdirectory, and the opening node stands at the root of this directory. Read `.agents/rules/wiki-node.md` before writing there. |
| `review/` | The review base, which orders the wiki-nodes. Read `.agents/rules/review.md` before writing there. |
| `figures/` | The figures of the notes. Read the skill `figures` before writing there. |
| `reports/` | The reports that put a failure on a passage revised by the human before the human. Read `.agents/rules/reports.md` before writing there. |

The opening node is `wiki-nodes/opening.md`, as `.agents/rules/wiki-node.md` § The opening node states.

The macros of formulas are governed by `.agents/rules/prose.md` § Notation, and a notation of a wiki-node stands in its `## _Convention_`, as `.agents/rules/wiki-node.md` § Body states.

## Rules and skills

Before reading or changing a file here, read the rule that governs it and the skill that covers the task.

- The rules are indexed in `.agents/rules/AGENTS.md`.
- The skills are indexed in `.agents/skills/AGENTS.md`.

Before reporting work as done, run the library check, and, when Lean changed, the trust audit:

```bash
python3 .agents/skills/library-check/scripts/check.py
bash .agents/skills/trust-audit/scripts/trust-audit.sh
```
