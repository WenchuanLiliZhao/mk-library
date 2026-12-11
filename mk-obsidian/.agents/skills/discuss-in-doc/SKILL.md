---
name: discuss-in-doc
description: Invoked by the human only. Opens or carries a discussion in discussions/. Before a discussion begins, the agent writes the human's question in English in the note, as a proposed question and not yet as a turn, and asks the human to confirm it. Only after the human confirms does the agent record that question as the first turn and write its own. In a discussion already begun, the agent records a new human turn as an English record, writes its own turn under a heading that names its model and version, completes the front matter, and creates or renames the file by discussions/AGENTS.md.
disable-model-invocation: true
---

# Discuss in a document

The human starts this skill. The discussion lives in a note under `discussions/`. It does not begin until the human has confirmed the question. Until then the note holds that question in English, and the agent asks whether it is the question. After the confirmation, the human’s turn and the agent’s answer both end up in the note, and the answer is not given a second time in chat.

## Read first

1. `discussions/AGENTS.md`, which fixes the path, the front matter, the question that awaits confirmation, the chat, the decision, and how a human turn is recorded.
2. `.agents/rules/discussions.md` and `.agents/rules/prose.md`.
3. Every wiki-node that the discussion names or links, and the Lean modules it names, so that the answer rests on what the library actually states.
4. The list `macros` in `.obsidian/plugins/latex-macros-preamble/data.json`, for any formula.

## Which case

1. The note has no `## _chat_`. The discussion has not begun. This is the case when the human gives no file, and when the human gives a file that holds a question not yet confirmed. The human’s message, or the body of that file, is the question. It may be in another language and without a heading.
2. The note already has `## _chat_`. The discussion has begun. The new human turn is whatever follows the last AI turn; it may stand without a heading and in another language. When the human’s chat message, and not the file, holds the new turn, append that message as the turn.

If the human gives no file, create the note on today’s date, as `discussions/AGENTS.md` § Files states, after choosing a title and a slug for the topic. Create the directories `<YYYY>/<MM>/` when they are missing. If the human gives a file outside `discussions/`, ask whether to move it in or to start a new discussion from it.

## Before the discussion begins

Write the question in the note, in English, as `discussions/AGENTS.md` § Before confirmation states. State it so that an outside reader can see what is being asked: every claim and proposal the human made, with the strength the human gave it, and nothing of the agent’s own view. Where the human’s words admit two readings that differ in substance, write both and do not choose.

Then ask the human, in the chat of the session, whether the question in the note is the one they mean. Stop there. Write no turn under the agent’s name, write no `## _chat_`, and write no `## _decision_`. Set the front matter as step 5 states, with the human alone in `participants`, and check the filename and run the library check as steps 6 and 7 state.

When the human corrects the question, rewrite it in the note and ask again. When the human confirms it, the discussion begins, and the steps below apply. A confirmation is the human saying that the question as written is the one they mean. A correction, a new proposal, or silence is not a confirmation.

## Steps

These steps apply only once the human has confirmed the question, or the note already has `## _chat_`.

1. Identify the speakers. The author is the human of this session, and their author node stands in `authors/`. When the human names another person whose author node is missing, create it as `discussions/AGENTS.md` § Authors states. When the speaker of a turn is unclear, ask.
2. On the confirmation, place the proposed question under `## _chat_` as the first turn, under the human’s heading. Thereafter, record each human turn that is not yet a record. Rewrite it in place under its heading, within `## _chat_`, as `discussions/AGENTS.md` § The record of a human turn states. A turn that a later turn already follows is left as it is. When a passage admits two readings that differ in substance, stop and ask before writing anything.
3. Write the agent’s turn under `#### <model name and version>`, within `## _chat_`, as § The turn of an AI states. Name the model running this session, without an effort level.
4. When the exchange has settled a decision, or a change has been made because of one, write or revise `## _decision_`, as § The decision states. Leave it absent while nothing is decided.
5. Set the front matter: the title as the first alias, `participants` in order of first turn, `status` as it stands (`open` for a new note), and `update` as today’s date. The agent is a participant only once it has a turn.
6. Check the filename against § Files. When it is a placeholder or no longer names the topic, rename it, keeping the date, and rewrite every wikilink in the vault that targets the old path. Search with `rg` for the old stem.
7. Run the library check and fix every finding in the discussion and in any file whose links the rename touched:

   ```bash
   python3 .agents/skills/library-check/scripts/check.py
   ```

## Report

When the discussion has not begun, ask in chat whether the question in the note is the one the human means, and say which file holds it. Do not answer the question. Once the discussion has begun, say in a few sentences which file was written or renamed, which turns were recorded, and any point on which the human must decide. Do not repeat the agent’s turn. Do not commit; the human commits.

## Limits

1. Do not change a wiki-node, a rule, a Lean module, or the macros file in this skill, even when the agent’s turn proposes it. The change waits for the human to ask for it.
2. Do not rewrite an earlier AI turn or a human turn that is already recorded, except to repair a link after a rename.
3. Do not record a discussion the human has not asked to record.
