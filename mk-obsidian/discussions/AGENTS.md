# Discussions

This directory holds the record of discussions between the author and an AI, or between the author and other people. Only an important discussion is kept here: one that settles, or argues for, a choice of the library, such as a notation, a convention, the form of a statement, or an objection to a wiki-node. A routine exchange that leaves nothing for a later reader is not recorded. A discussion is started here only by the human, either directly or through the skill `discuss-in-doc`; an agent does not open one on its own initiative.

A discussion is prose, not a wiki-node. `.agents/rules/discussions.md` states what follows from that. A discussion is written for a reader outside the conversation: someone who knows the vault but did not take part.

## Files

A discussion is the file

```text
discussions/<YYYY>/<MM>/<DD>-<slug>.md
```

1. `<YYYY>/<MM>/<DD>` is the date on which the discussion opened, in the author’s local time. It is not changed when later turns are added.
2. `<slug>` names the topic in two to six lowercase English words joined by hyphens, in ASCII, drawn from the title (the first alias). It is a name, not a sentence: `11-function-notation-and-domain`, not `11-a` or `11-discussion`.
3. The stem `<DD>-<slug>` is unique in the vault, as the library check requires of every note. When it would collide, the slug is made more specific.
4. A file whose stem breaks rule 2, such as a placeholder like `11-a` or `Untitled`, is renamed. So is a file whose slug no longer names the topic because its title has changed. The date part is kept. A rename uses `git mv` when the file is tracked, and every wikilink in the vault that targets the old path is rewritten in the same change.

This file, `AGENTS.md`, is the only file here that is not a discussion.

## Front matter

```yaml
---
aliases:
  - Function notation and the domain of a relation
participants:
  - Wenchuan Zhao
  - Claude Opus 5.5
status: open
update: 2026-12-11
---
```

| Field | Value |
| --- | --- |
| `aliases` | A list. The first alias is the title: an English phrase in sentence case that names the question or the topic. Further aliases are optional. A title that contains a colon is quoted. |
| `participants` | A list of every speaker, in the order of their first turn. A person is written as the first alias of their author node; an AI is written exactly as its turn heading. |
| `status` | `open` while the discussion continues; `closed` when it has ended. A new discussion is `open`. Only the human closes a discussion, or an agent at the human’s request. |
| `update` | The date of the latest turn, as `YYYY-MM-DD`. |

No further field is written. The date of opening is read from the path and is not repeated in the front matter. No field holds a wikilink; the links stand in the body.

## Before confirmation

A discussion does not begin until the human confirms the question. Until then the note holds the proposed question and nothing else: no `## _chat_`, no `## _decision_`, and no turn of an AI. The proposed question is written in English, by the rules of § The record of a human turn, under the human’s h4 heading. The skill `discuss-in-doc` asks the human whether it is the question. When the human confirms, that text becomes the first turn under `## _chat_`. When the human corrects it, it is rewritten, and the discussion still waits.

## The two sections

Once the discussion has begun, the body has two headings of level 2, in this order, and no others. `## _chat_` holds the turns. `## _decision_` holds what the discussion has decided and the changes made because of it. While nothing has been decided, `## _decision_` is absent.

```markdown
## _chat_

#### [[../../../authors/wenchuan-zhao|Wenchuan Zhao]]

...

#### Claude Opus 5.5

...

## _decision_

...
```

## Turns

The turns stand under `## _chat_` and nowhere else. Each turn opens with an h4 heading that names its speaker, and runs to the next such heading.

1. A person’s heading is a wikilink to their author node, written as `.agents/rules/prose.md` § Links states: the shortest path relative to the discussion, without `.md`, and the first alias of the author node as its text. From `discussions/<YYYY>/<MM>/`, that path begins with `../../../authors/`.
2. An AI’s heading is the name of the model as its maker writes it, followed by its version number, as `Claude Opus 5.5`. It is plain text, not a link, and it carries no effort level or deployment suffix. The model that writes a turn names itself; a turn written by another model keeps the heading of that model.
3. The paragraphs a speaker writes between two headings form one turn. Two consecutive turns of the same speaker are merged into one.
4. Under `## _chat_`, no heading other than a speaker’s stands. Inside a turn, structure is given by paragraphs, lists, and displayed formulas.

## The decision

`## _decision_` states each decision in a sentence, and then the change that was made because of it: which notes, rules, or notation changed, and what they now state. A wiki-node it names is linked.

1. It is not a turn, and it names no speaker.
2. It does not recount how the change was carried out. No file that was read, no tool, no check, and no account of the work is written there.
3. It is in English, in the register of exposition that `.agents/rules/prose.md` states.
4. It is revised when a later turn changes a decision, or when a further change is made. A turn under `## _chat_` is not revised for that reason.

## The record of a human turn

A human turn is what the human said, rewritten as a record that an outside reader can follow, in English. The rewriting is done by the agent that records the turn.

1. Fidelity. Every claim, proposal, reason, and doubt of the speaker is kept, with the strength the speaker gave it. Nothing is added, and the agent’s own view does not enter a human turn. A self-correction is recorded as its final position. The speaker’s voice is kept, in the first person.
2. Legibility. A pointer that only the conversation can resolve, such as “this”, “the one above”, or “那个”, is replaced by what it points to. A wiki-node the turn concerns is named in words and linked, as `.agents/rules/prose.md` § Links states. A parenthetical aside that carries content becomes a sentence. Matter addressed to the agent rather than to the discussion, such as a request to record, rename, or translate, is left out, as are greetings and filler.
3. Form. The turn is in English, in the register of exposition that `.agents/rules/prose.md` § Register states, with the notation of § Notation and the typography of § Typography. A term the speaker gave in another language, or in a mixture of languages, is written in the English that the vault uses for it.
4. Ambiguity. When a passage admits two readings that differ in substance, the agent asks the speaker before recording it and does not choose silently.
5. Permanence. The original wording is not kept in the note. Once a later turn follows it, a recorded turn is not rewritten, except at its speaker’s request or to repair a link after a rename.

## The turn of an AI

1. It is written in English, in the register of exposition, with the notation, links, and typography of `.agents/rules/prose.md`.
2. It answers the points of the turns it follows. A disagreement is stated as a disagreement, with its reason. Its length is proportionate to the question.
3. It does not narrate the agent’s work: no account of files read, tools run, or edits made to this note.
4. It may propose a change to a wiki-node, a rule, or the notation. The proposal is stated in the turn; the change itself is made only when the human asks for it, outside the discussion, as `.agents/rules/discussions.md` states.
5. Once written, it is not rewritten, except to repair a link after a rename.

## Authors

Each person who speaks in a discussion has an author node `authors/<slug>.md`, where `<slug>` is the person’s name in lowercase ASCII words joined by hyphens. Its front matter holds `aliases`, a list whose first entry is the name that headings and `participants` print. An agent creates the author node of a new speaker only when the human names that speaker, and does not invent one.

## Checks

The library check reads each discussion for its wikilinks and for the macros in its formulas, as its checks 6 and 11 state, and does not check the structure set out here. This file is exempt from that reading. The agent that writes a discussion keeps this structure itself.
