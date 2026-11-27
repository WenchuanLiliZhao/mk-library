---
name: migrate-from-tex
description: Temporary. Migrates the theory-nodes of the TeX skeleton of foundations-of-mathematics, with their proofs and their Lean modules, into this workspace in one run, section by section and without waiting for the human, and keeps the ledger that the human then reviews section by section. Use it for the migration run and for every later question about the ledger. Delete this directory when the migration is finished.
---

# Migrate from TeX

This skill exists only for the migration. Everything that the migration alone needs lives in this directory: this file, `ledger.json`, and `scripts/`. The persistent rules in `.agents/rules/user/` govern the result; this skill governs only the passage from the old form to the new one. Read `theory-node.md`, `lean-link.md`, `prose.md`, and `lean-workflow.md` before the run, and the Phereclus skills `workspace`, `notebook`, and `page`.

## Source

| What | Where |
| --- | --- |
| The repository | `/Users/wenchuanzhao/Desktop/my-projects/submodules/foundations-of-mathematics/repo` |
| The manuscript | `outputs/skeletons/foundations-skeleton.tex` in it |
| The Lean library | `lean/MkTex/` and the barrel `lean/MkTex.lean` in it |
| Notation already ported | `notation.macros` in `settings.json`, from `outputs/config/macros.tex` |

The source is read from its working tree, which may differ from its last commit. The source is never edited.

## Scope

The migration carries over the theory-nodes and nothing else. A theory-node is an environment `axiom`, `definition`, `theorem`, `lemma`, or `corollary`. With each theory-node go its proof, the `% mk-tex:link` lines above it, and the Lean modules they name, together with the modules those import.

Everything else is left out: the environments `notation`, `remark`, `example`, and `note` with their proofs; expository text, `para` and `upara`, and their headings; figures and tables outside a theory-node; `% mk-tex:example-verification` blocks and the verification modules they name; and the text of parts and chapters. A label of a left-out statement is recorded in `labels` with `"status": "skipped"`. Parts, chapters, and sections still become notebooks and pages, as stated under Structure, so that the outline is kept; a page whose section has no theory-node has an empty body.

The first section, `section: extensionality and class-comprehension`, was migrated before this scope was fixed and was then reduced to it by hand. The link lines above its opening `para` name the workspace modules of `theory-node.md`; they are not transcribed.

## What is the truth

The live comments on both sides, `mklib:link lean=…` in pages and `mklib:link node=…` in Lean headers, are the only record of a pairing. The ledger records provenance and progress: which TeX label became which statement id, which old module became which new one, the hash of each source file at the time it was migrated, ids reserved for statements not yet migrated, every deviation from a literal transcription, every coverage review, every open question, and which sections the human has reviewed. When the ledger and the workspace disagree, the workspace wins, and the disagreement is reported to the human.

Two scripts keep the correspondence in view while the human edits pages and Lean:

```bash
python3 .agents/skills/user/library-check/scripts/check.py
python3 .agents/skills/user/migrate-from-tex/scripts/reconcile.py
```

The first checks the links and the pages as they stand. The second compares the ledger with the workspace and the source: a migrated statement that has disappeared or lost a link, a migrated module that has moved, a source file whose hash has changed since its migration, a pending module whose section is already migrated, a reserved id that is still unused, a coverage review that is missing, failed, or stale, and an open question.

## What each section must establish

A section is finished only when three agreements hold for it, and each has its own check.

| Agreement | Direction | Check |
| --- | --- | --- |
| Fidelity | From the TeX to the page and the Lean: every theory-node of the section, its proof, its links, its block formulas, and its references are transcribed, and the code of every Lean module, outside its comments, is a literal copy up to the renaming; a changed comment is reported for reading. From the page back to the TeX: nothing stands on the page but those theory-nodes and their proofs, except what a deviation records. | `reconcile.py --section "<label>"` |
| Links | Every comment names a module whose header names that statement, and every header names a statement that carries the comment. | `check.py`, checks 5 to 7 |
| Coverage | From Lean to the node: the body recovers every main declaration. From the node to Lean: every claim of the body is stated by a main declaration. | The coverage review of `node-review`, recorded with `reconcile.py --record-review` |

The first two are decided by the scripts. Coverage is decided by reading, so the script only records the verdict together with the hashes of the statement and its modules at the time of the review. When the human later edits the statement or a module, the default run of `reconcile.py` reports the review as stale. A stale or failed review is a warning, not an error, because the human decides it.

Fidelity is checked during the run only. Once the human has edited a page, `--section` reports the edits as departures from the TeX, which is expected; from then on coverage and links are what must hold.

The register review of `node-review` is not part of the migration. The transcription is literal, and rewriting prose is the human's work afterwards.

## The run

The run migrates every pending section, in the order of the manuscript, without waiting for the human between sections.

### Before the first section

1. Ask the human to close every tab of the editor that shows a notebook of this workspace, and not to edit the workspace until the run is reported. The editor does not watch the disk. This is the only question asked before the report, apart from a stop.
2. Run both scripts. If either reports an error, stop and report it; do not repair an edit of the human by migrating the material again.

### For each section

1. Read the section in the TeX, from its `\section` line to the next `\section`, `\chapter`, or `\part`, and the Lean modules that its theory-nodes link.
2. Create the notebook or the chapter page if the section is the first of its part or its chapter, as stated under Structure.
3. Write the page, as stated under Pages.
4. Bring over the Lean modules, as stated under Lean.
5. Update the ledger: the section's `page` and `status`, every label of a theory-node with its statement id and `"status": "migrated"`, every left-out label with `"status": "skipped"`, every module, every reserved id, every deviation, and every question.
6. Run `reconcile.py --section "<label>"`, `check.py`, and `cd assets/lean && lake build`. Fix every failure that the section introduced. A fidelity finding is fixed by correcting the transcription, or, when the departure is intended, by recording it as a deviation.
7. Run the coverage review of `node-review` for every linked theory-node of the section, in review mode, one subagent per node, with the brief `.agents/skills/user/node-review/coverage.md`, following the standing delegation preference of the human for the model. Record each verdict with `reconcile.py --record-review <notebook-id>/<statement-id> --verdict pass|fail`, adding one `--finding "<text>"` per finding. Do not change the prose or the Lean to make a review pass. The link carried over from the TeX stays in place while the finding is open, as an exception to `theory-node.md` § Coverage that lasts only as long as this skill.
8. Run `reconcile.py` without options. It must report no error and no unreviewed node of the section. Then go on to the next section.

### Questions and stops

A choice that the tables of this skill do not settle is not a reason to stop. Transcribe what the tables do settle, leave the rest as in the source or out, record a question in `questions` of the ledger with the section label, the TeX line, and the question, and go on.

Stop the run, and report, only when the section cannot be finished by the rules of this skill: `lake build` fails after a literal copy, the trust audit finds a violation, or a script reports an error that the section introduced and that a correction of the transcription does not remove. A later section depends on the earlier ones through reserved ids and pending modules, so a section is never skipped.

### After the last section

1. Run `reconcile.py`, `check.py`, `lake build`, and `bash .agents/skills/user/trust-audit/scripts/trust-audit.sh --draft`.
2. Report to the human: the sections migrated, the counts of theory-nodes and modules, the failed coverage reviews, the open questions, the review list of the trust audit, and any finding of the scripts. Point to `reconcile.py --review-list`, which prints the same per section.

### After the run

The human reviews section by section and may edit pages and Lean. When the human resolves a coverage finding by editing one side, run the coverage review of that node again and record the new verdict; the old entry is replaced. When the human answers a question, record the answer with `reconcile.py --resolve-question <index> --answer "<text>"`, and carry it out if it asks for a change. When the human says that a section is reviewed, and only then, run `reconcile.py --mark-reviewed "<label>"`.

## Structure

| TeX | Workspace |
| --- | --- |
| `\part{T}` | A notebook titled T. Copy `notebook.json` of `OOmU2-javcTjXeumC1sWZ`, set `title`, `created`, and `updated`, and start with an empty sidebar. `intro.json` keeps its empty document. |
| `\chapter{T}` | A root page titled T, whose body is one empty paragraph. |
| `\section{T}` | A page titled T, a child of its chapter's page, in manuscript order. Its body holds the theory-nodes of the section and their proofs, in manuscript order; when the section has none, the body is one empty paragraph. |

A title is plain text. Typography is converted as in `prose.md`, and simple mathematics in a title is written with Unicode, for instance ℕ for `$\mathbb{N}$` and ω for `$\omega$`; record such a title as a deviation. `deck` and `brief` stay empty. Use the page id that the ledger holds for the section when there is one; otherwise draw one. The labels of parts, chapters, and sections are kept in the ledger only.

## Pages

The transcription is literal. Words, formulas, and order are kept; only the conversions below are made. A change of wording, a correction of mathematics, or a choice that the tables do not settle is not made silently: it is left as in the source, or recorded as a deviation with its TeX line and a reason, or recorded as a question.

### Blocks

The page holds only `statement` nodes of the five theory kinds and `environment` nodes of kind `proof`. Inside them, the following conversions apply.

| TeX | Document |
| --- | --- |
| `\begin{axiom}`, `definition`, `theorem`, `lemma`, `corollary` | A `statement` of that `kind`. The optional argument `[Name]` becomes the `statementName`; otherwise the name is empty. |
| `\begin{proof} … \end{proof}` of a theory-node | An `environment` of kind `proof` directly after the statement, with an empty `environmentHead`, and the mark `qed` of kind `end` at the end of its last paragraph. `\qedstep` becomes the mark of kind `step`. |
| A run of text ended by a blank line | A `paragraph`. |
| `$$ … $$` | A `blockMath`; the source is trimmed, and the indentation of the TeX file is removed from each line. The text after it is a continuation, or has `"opens": true` when a blank line precedes it in the TeX. |
| `\begin{enumerate}[(i)]` | An `orderedList` with `"label": "(i)"`; a bare `\begin{enumerate}` has no label. `\item[x]` gives that `listItem` the `label` x. |
| `\begin{itemize}` | A `bulletList`. |
| `\begin{tabular}` | A `table`; record it as a deviation for review. |
| `\begin{figure}`, `tikzpicture` | Left out; record a question. |
| `\begin{center}` | Its content, without the wrapper. |
| `\footnote{…}` | A `footnote` whose `text` is the note. |

### Inline content

| TeX | Document |
| --- | --- |
| `$ … $` | An `inlineMath`. |
| `\emph{…}`, `\textit{…}` | Text with the `italic` mark. |
| `\textbf{…}` | Text with the `bold` mark; record it as a deviation, because `prose.md` keeps bold out of running text. |
| `\texttt{…}` | Text with the `code` mark. |
| `Word~\ref{L}` to a theory-node, where Word is the word of the kind of L | One `statementRef` to L with form `full`; Word is dropped, because the reference prints it. |
| `\ref{L}` to an axiom, including `(\ref{L})` | A `statementRef` with form `full`, so the reference reads “Axiom n”; parentheses stay as text. |
| `\ref{L}` to a theory-node elsewhere, including `(\ref{L})` | A `statementRef` to L with form `number`; parentheses stay as text. |
| `\ref{L}` to a left-out statement, `para`, or `upara` | Text: Word, when it is present, followed by the name or the heading of L in quotation marks, or, when L has neither, by the part of the label after its colon in quotation marks. Record it as a deviation. |
| `\ldots` in text | … |

A `statementRef` names a statement id. When L is a theory-node not yet migrated, look it up in `labels` of the ledger; if it is absent, draw an id and add L to `labels` with `"status": "reserved"`. A later section gives the statement exactly that id.

### Typography

Text nodes follow the table of `prose.md`. In particular, ``` ``…'' ``` and ``` ``…" ``` become “…”, `` `…' `` becomes ‘…’, an apostrophe becomes ’, `--` becomes –, `---` becomes —, and `~` and `\ ` become a space. Inside formulas nothing is converted.

### Comments

`% mk-tex:link lean=lean/MkTex/P.lean` above a theory-node becomes the comment `mklib:link lean=assets/lean/MkLib/P.lean` on that statement, one per line, in the same order. Link lines above a left-out block are not transcribed, and their modules are not brought over unless a theory-node needs them. Other TeX comments are dropped; one inside a theory-node that says something about its content is recorded as a deviation.

### Ids

A statement takes the id that `labels` of the ledger holds for its label, and otherwise a newly drawn id, which is then recorded. Every statement of a migrated page has an id.

## Lean

The modules of a section are those linked by its theory-nodes, together with every module they import that is not yet in `assets/lean/`.

1. Copy `lean/MkTex/P.lean` of the source to `assets/lean/MkLib/P.lean`.
2. Replace the identifier `MkTex` by `MkLib` everywhere: imports, `namespace`, qualified names, and notation. Replace the header: `mk-tex:link tex=…::L` becomes `mklib:link node=<notebook-id>/<statement-id>` of L, or `mklib:link workspace` for a workspace module of `theory-node.md`; a module whose L belongs to a later section becomes `mklib:link pending=L`. A module whose L is a left-out statement and that a theory-node imports is a question. In comments, a mention of the TeX file or of a TeX label is replaced by the anchor or removed. Nothing else changes: no declaration, proof, import, or option.
3. Add the module to `assets/lean/MkLib.lean` in the order of the source barrel. Verification modules are not added.
4. When a pending module's section is migrated, its header is changed from `pending=` to `node=`; that is the only edit to an already migrated module.
5. Record the module in `modules` of the ledger with its new path, its marker, and the SHA-256 of its source file.

A failure of `lake build` after a literal copy means that the closure is incomplete or the renaming went wrong; it is not repaired by changing a proof. A defect found in the source, such as an unused import or a node placed before its dependency, is recorded as a deviation and reported, not fixed.

## The ledger

`ledger.json` holds:

| Key | Content |
| --- | --- |
| `source` | The repository, the manuscript, the Lean directory, and the commit that the working tree was on when the ledger began. |
| `outline` | Every part, chapter, and section in manuscript order, with its TeX line and label, the notebook or page it became, its `status`, `pending` or `migrated`, and, for a section, `reviewed`, which is `true` only after the human has said so. |
| `labels` | Each TeX label of a statement: its notebook, its statement id, and its status, `reserved`, `migrated`, or `skipped`. A skipped label has no statement id. |
| `modules` | Each old module path: its new path, its marker (`node`, `workspace`, or `pending`), the label it was linked to, and `sourceSha256`. |
| `deviations` | Each departure from a literal transcription: the section label, the TeX line, and what was done and why. A deviation that concerns a Lean module names its new path in `module`. |
| `reviews` | Each coverage review, keyed by `<notebook-id>/<statement-id>`: the label, the verdict, the findings, the date, the SHA-256 of the statement node, and the SHA-256 of each linked module, as `--record-review` writes them. |
| `questions` | Each choice left to the human: the section label, the TeX line, the question, its `status`, `open` or `resolved`, and, once resolved, the answer. |

Write the ledger as JSON with two-space indentation and a trailing newline. Only this skill writes it. `reviews` is written only through `--record-review`, the answer of a question only through `--resolve-question`, and `reviewed` only through `--mark-reviewed`.

After a change to `scripts/reconcile.py`, run `python3 .agents/skills/user/migrate-from-tex/scripts/test_reconcile.py`, and add a case for every new finding.

## Cleanup

The migration is finished when every entry of `outline` is migrated, every section is reviewed, no module is pending, no reserved id is unused, no question is open, and every linked theory-node has a passing coverage review that is not stale. Then delete this directory and remove its row from `.agents/skills/user/AGENTS.md`. From then on the library check refuses `pending=` markers and references to statements that do not exist, because it relaxes those two checks only while this directory exists.
