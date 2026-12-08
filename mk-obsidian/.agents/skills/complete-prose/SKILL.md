---
name: complete-prose
description: Completes a stretch of a note from a goal that the human states, inferring wording and mathematics from the note, the macros of the vault, and the surrounding conventions. Use it when the human asks to finish, repair the grammar of, add abbreviations to, or otherwise complete a stretch of prose, and states only the goal.
---

# Complete prose

The human states only the goal for a stretch of a note. Fill that stretch so that the goal holds. Every concrete choice, such as which primitive is used, which object a letter names, the indexing, the voice, and the notation, comes from the context, not from a textbook default or a fresh design. Exposition written this way does not enroll anything: add no wiki-node, change no `lean` field, and write no Lean unless the human asks for enrollment.

## Read first

1. The stretch and the rest of its note, including unfinished sentences.
2. The list `macros` in `.obsidian/plugins/latex-macros-preamble/data.json`, for the names already in use.
3. The rules `prose.md` and, when the stretch is in a wiki-node, `wiki-node.md`.
4. The wiki-nodes that precede the note in the reading order of the review files, for conventions already fixed, for instance that the natural numbers begin at $0$ and that sets and classes are both written with `\Class`.
5. Any source the note names. Paraphrase it; do not paste it.

## How

1. Keep the author's construction. Do not switch silently to a more common encoding.
2. Finish the text: repair the grammar and complete truncated sentences.
3. Supply only what the goal needs in order to be coherent. If a symbol is mentioned, it lives in some stated set; if strings are formed, say on which alphabet and where concatenation lands. Add no further theory or onboarding unless the goal or the surrounding draft already requires it.
4. A shorthand is introduced with “for”, not with $:=$ or $=$. Juxtaposition of metavariables is concatenation; `\StringOf` is used only when a display mixes `\String{…}` with metavariables, as its `usage` in the macros file states.
5. Use the existing macros, as their `usage` states. A symbol that a macro denotes is not written with a font command instead. A symbol that the list lacks is not added by you; propose it to the human as `prose.md` § Notation states, or say it in words.
6. Stay inside the stretch. Do not rewrite later parts of the note.

## After

Run the library check and fix what the change introduced.
