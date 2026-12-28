---
name: check-note
description: Invoked by the human only. Checks one wiki-node for the correspondence of its prose with its Lean, and lists suggestions on its English grammar and its wikilinks.
disable-model-invocation: true
---

# Check a note

Only the human starts this skill, by naming one wiki-node. It does not enroll a node, and it does not take the place of `node-review`.

## Read first

Read the node and every module named in its `lean` field. Read `.agents/rules/prose.md` § Agreement with Lean, § Correspondence comments, and § Links, `.agents/rules/wiki-node.md` § Coverage, § Verification, § Blocks, and § Revisions by the human, and `.agents/rules/reports.md`. A todo block and an issue block are not passages, as `.agents/rules/wiki-node.md` § Blocks states. None of the three counts judges their text. A wikilink in a block is still a link, as `prose.md` § Link form states.

## Counts

The three counts are kept apart, and each is done by its own subagent. One count hides the faults of the others. Launch them in parallel, review only, following the standing delegation preference of the human for the model. Each prompt is the brief below, followed by the absolute path of the vault, the absolute path of the node, and the absolute path of every module in `lean`.

| Count | What it judges |
| --- | --- |
| Correspondence | Whether the prose follows the Lean proof, as `.agents/rules/prose.md` § Agreement with Lean states, and whether a correspondence comment is missing or untrue, as § Correspondence comments states. |
| Grammar | Suggestions only: sentences of the prose outside the comments that are not grammatical English. |
| Links | Suggestions only: links that `.agents/rules/prose.md` § Links would place and that are absent. |

A subagent edits nothing.

### Brief: correspondence

Read the Lean proof as `.agents/rules/prose.md` § Agreement with Lean states, and read each correspondence comment with the paragraph above it. Judge whether the proof, and the verification when the node has one, follows the Lean proof, and no other question.

1. Where it follows, and a paragraph simplifies a part of the Lean proof, name the paragraph and give the full statement its correspondence comment would carry, as `.agents/rules/prose.md` § Correspondence comments states. Where a comment already states that paragraph in full, say so and give no new text. Where a comment misstates it, give the corrected text.
2. Where it does not follow, name the paragraph and say which side is wrong. Give no comment text. A comment does not put the paragraph on another path, as `.agents/rules/prose.md` § Correspondence comments states.
3. Where the node has neither `## _Proof_` nor `## _Verification_`, or its modules have no proof to follow, say so.

### Brief: grammar

Read the prose outside the comments. A fault is a sentence that is not grammatical English: agreement, an article missing or spare, a fragment, or a modifier that attaches to the wrong word. Quote the sentence and name the fault in one clause. A sentence that is grammatical is not a fault, whatever its register. Do not report register, typography, correspondence, or links, and do not propose a restyling.

### Brief: links

Read `.agents/rules/prose.md` § Links and follow § Before writing. Suggest a link that the section would place and that is absent, above all a ground of a step that names a wiki-node without linking it. Do not report a broken path, a missing display text, or a display text that is not an alias: the library check reports those.

### What a subagent returns

```markdown
# <Count> — <path of the note>

## Verdict
pass | fail

## Findings
- <paragraph or sentence, quoted in one line> — <what is wrong, or the comment text to add or to correct>
```

A count with nothing to report has the verdict pass and no findings. Grammar and links have the verdict pass whatever they suggest.

## The parent

1. Merge the three reports.
2. For a finding of correspondence that gives comment text, write or correct that comment, as `.agents/rules/prose.md` § Correspondence comments states. Do not change the paragraph.
3. For a divergence, write one report, as `.agents/rules/reports.md` states, with the count coverage. Repair nothing, and write no comment for a divergence.
4. List the suggestions of grammar and of links in the reply to the human. Write no report for them, and change no paragraph for them unless the human asks.
5. When no divergence arises, write no report.
6. When a comment was written or corrected, run the library check and fix what the comment introduced.
