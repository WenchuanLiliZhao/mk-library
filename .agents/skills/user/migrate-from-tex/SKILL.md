---
name: migrate-from-tex
description: Temporary. Migrates one section of the TeX skeleton of foundations-of-mathematics, with its Lean modules, into this workspace, and keeps the ledger of what has been migrated. Use it for every migration pass, and read it before touching the ledger. Delete this directory when the migration is finished.
---

# Migrate from TeX

This skill exists only for the migration. Everything that the migration alone needs lives in this directory: this file, `ledger.json`, and `scripts/`. The persistent rules in `.agents/rules/user/` govern the result; this skill governs only the passage from the old form to the new one. Read `theory-node.md`, `lean-link.md`, `prose.md`, and `lean-workflow.md` before the first pass, and the Phereclus skills `workspace`, `notebook`, and `page`.

## Source

| What | Where |
| --- | --- |
| The repository | `/Users/wenchuanzhao/Desktop/my-projects/submodules/foundations-of-mathematics/repo` |
| The manuscript | `outputs/skeletons/foundations-skeleton.tex` in it |
| The Lean library | `lean/MkTex/` and the barrel `lean/MkTex.lean` in it |
| Notation already ported | `notation.macros` in `settings.json`, from `outputs/config/macros.tex` |

The source is read from its working tree, which may differ from its last commit. The source is never edited.

## What is the truth

The live comments on both sides, `mklib:link lean=…` in pages and `mklib:link node=…` in Lean headers, are the only record of a pairing. The ledger records provenance and progress: which TeX label became which statement id, which old module became which new one, the hash of each source file at the time it was migrated, ids reserved for statements not yet migrated, and every deviation from a literal transcription. When the ledger and the workspace disagree, the workspace wins, and the disagreement is reported to the human.

The human edits pages, and sometimes Lean, while the migration is in progress. Two scripts keep that from being lost:

```bash
python3 .agents/skills/user/library-check/scripts/check.py
python3 .agents/skills/user/migrate-from-tex/scripts/reconcile.py
```

The first checks the links and the pages as they stand. The second compares the ledger with the workspace and the source: a migrated statement that has disappeared or lost a link, a migrated module that has moved, a source file whose hash has changed since its migration, a pending module whose section is already migrated, a reserved id that is still unused, and a coverage review that is missing, failed, or stale. Run both at the start and at the end of every pass.

## What a pass must establish

A pass is finished only when three agreements hold for its section, and each has its own check.

| Agreement | Direction | Check |
| --- | --- | --- |
| Fidelity | From the TeX to the page and the Lean: every statement, proof, link, block formula, and reference of the section is transcribed, and the code of every Lean module, outside its comments, is a literal copy up to the renaming; a changed comment is reported for reading. From the page back to the TeX: nothing stands on the page that the section lacks, except what a deviation records. | `reconcile.py --section "<label>"` |
| Links | Every comment names a module whose header names that statement, and every header names a statement that carries the comment. | `check.py`, checks 5 to 7 |
| Coverage | From Lean to the node: the body recovers every main declaration. From the node to Lean: every claim of the body is stated by a main declaration. | The coverage review of `node-review`, recorded with `reconcile.py --record-review` |

The first two are decided by the scripts. Coverage is decided by reading, so the script only records the verdict together with the hashes of the statement and its modules at the time of the review. When the human later edits the statement or a module, the default run of `reconcile.py` reports the review as stale; this is how a correspondence that the human's edit may have broken is kept in view. A stale or failed review is a warning, not an error, because the human decides it.

Fidelity is checked at the pass only. Once the human has edited the page, `--section` reports the edits as departures from the TeX, which is expected, and from then on coverage and links are what must hold.

The register review of `node-review` is not part of a pass. The transcription is literal, and rewriting prose is the human's work after the migration.

## A pass

One pass migrates one section, in the order of the manuscript. Do not start a pass while either script reports an error that the previous pass left.

1. Run both scripts. Report every finding that concerns already migrated material to the human, and wait for a decision on it. Do not repair an edit of the human by migrating the material again.
2. Read the section in the TeX, from its `\section` line to the next `\section`, `\chapter`, or `\part`, and the Lean modules that its nodes link.
3. Create the notebook or the chapter page if the section is the first of its part or its chapter, as stated under Structure.
4. Write the page, as stated under Pages.
5. Bring over the Lean modules, as stated under Lean.
6. Update the ledger: the section's `page` and `status`, every label with its statement id and `"status": "migrated"`, every module, every reserved id, and every deviation.
7. Run `reconcile.py --section "<label>"` for the section, `check.py`, `lake build`, and the trust audit in draft mode. Fix every failure that the pass introduced. A fidelity finding is fixed by correcting the transcription, or, when the departure is intended, by recording it as a deviation.
8. Run the coverage review of `node-review` for every linked theory-node of the section, in review mode, one subagent per node, with the brief `node-review/coverage.md`. Record each verdict with `reconcile.py --record-review <notebook-id>/<statement-id> --verdict pass|fail`, adding one `--finding "<text>"` per finding. Do not change the prose or the Lean to make a review pass: the transcription stays literal and the Lean stays a copy. The link carried over from the TeX stays in place while the finding is open, as an exception to `theory-node.md` § Coverage that lasts only as long as this skill, and the human decides which side is wrong.
9. Run `reconcile.py` once more without options; it must report no unreviewed node of the section.
10. Report to the human: what was migrated, the deviations, the failed coverage reviews with their findings, the review list of the audit, and any finding of the scripts. The human closes and reopens the notebook in the editor, reviews, and commits.

When the human resolves a coverage finding by editing one side, run the coverage review of that node again and record the new verdict; the old entry is replaced.

The editor does not watch the disk. Before a pass writes into a notebook, ask the human to close every tab that shows it.

## Structure

| TeX | Workspace |
| --- | --- |
| `\part{T}` | A notebook titled T. Copy `notebook.json` of `OOmU2-javcTjXeumC1sWZ`, set `title`, `created`, and `updated`, and start with an empty sidebar. Text between `\part` and the first `\chapter` goes to `intro.json`. |
| `\chapter{T}` | A root page titled T. Text between `\chapter` and the first `\section` is its body; otherwise the body is one empty paragraph. |
| `\section{T}` | A page titled T, a child of its chapter's page, in manuscript order. |

A title is plain text. Typography is converted as in `prose.md`, and simple mathematics in a title is written with Unicode, for instance ℕ for `$\mathbb{N}$` and ω for `$\omega$`; record such a title as a deviation. `deck` and `brief` stay empty. Use the page id that the ledger holds for the section when there is one; otherwise draw one. The labels of parts, chapters, and sections are kept in the ledger only.

## Pages

The transcription is literal. Words, formulas, and order are kept; only the conversions below are made. A change of wording, a correction of mathematics, or a choice that the tables do not settle is not made silently: it is either left as in the source or recorded as a deviation with its TeX line and a reason.

### Blocks

| TeX | Document |
| --- | --- |
| A run of text ended by a blank line | A `paragraph`. |
| `$$ … $$` | A `blockMath`; the source is trimmed, and the indentation of the TeX file is removed from each line. The text after it is a continuation, or has `"opens": true` when a blank line precedes it in the TeX. |
| `\begin{axiom}`, `definition`, `theorem`, `lemma`, `corollary`, `notation`, `remark`, `example`, `note` | A `statement` of that `kind`. The optional argument `[Name]` becomes the `statementName`; otherwise the name is empty. |
| `\begin{proof} … \end{proof}` inside a statement | An `environment` of kind `proof` directly after the statement, with an empty `environmentHead`, and the mark `qed` of kind `end` at the end of its last paragraph. `\qedstep` becomes the mark of kind `step`. |
| `\begin{para}` without a title | Its content as ordinary blocks. |
| `\begin{para}[T]`, `\begin{upara}[T]` | A `heading` of level 2 with text T, followed by the content. |
| `\begin{enumerate}[(i)]` | An `orderedList` with `"label": "(i)"`; a bare `\begin{enumerate}` has no label. `\item[x]` gives that `listItem` the `label` x. |
| `\begin{itemize}` | A `bulletList`. |
| `\begin{tabular}` | A `table`; record it as a deviation for review. |
| `\begin{figure}`, `tikzpicture` | Stop and ask the human; the Phereclus figures skill applies. |
| `\begin{center}` | Its content, without the wrapper. |
| `\footnote{…}` | A `footnote` whose `text` is the note. |

### Inline content

| TeX | Document |
| --- | --- |
| `$ … $` | An `inlineMath`. |
| `\emph{…}`, `\textit{…}` | Text with the `italic` mark. |
| `\textbf{…}` | Text with the `bold` mark; record it as a deviation, because `prose.md` keeps bold out of running text. |
| `\texttt{…}` | Text with the `code` mark. |
| `Word~\ref{L}`, where Word is the word of the kind of L | One `statementRef` to L with form `full`; Word is dropped, because the reference prints it. |
| `\ref{L}` elsewhere, including `(\ref{L})` | A `statementRef` to L with form `number`; parentheses stay as text. |
| `\ref{L}` to a `para` or `upara` | The title of its heading in quotation marks, as text; record it as a deviation. |
| `\ldots` in text | … |

A `statementRef` names a statement id. When L is not yet migrated, look it up in `labels` of the ledger; if it is absent, draw an id and add L to `labels` with `"status": "reserved"`. A later pass gives the statement exactly that id.

### Typography

Text nodes follow the table of `prose.md`. In particular, ``` ``…'' ``` and ``` ``…" ``` become “…”, `` `…' `` becomes ‘…’, an apostrophe becomes ’, `--` becomes –, `---` becomes —, and `~` and `\ ` become a space. Inside formulas nothing is converted.

### Comments

`% mk-tex:link lean=lean/MkTex/P.lean` above a node becomes the comment `mklib:link lean=assets/lean/MkLib/P.lean` on that statement, one per line, in the same order. The link lines above the opening `para` of the first section name the workspace modules, and they are not transcribed. A link line above any other expository block is a question for the human. `% mk-tex:example-verification` blocks become the single-line form of `lean-link.md`. Other TeX comments are dropped; one that says something about the content is recorded as a deviation.

### Ids

A statement takes the id that `labels` of the ledger holds for its label, and otherwise a newly drawn id, which is then recorded. Every statement of a migrated page has an id, theory-node or not.

## Lean

The modules of a pass are those linked by the section's nodes, together with every module they import that is not yet in `assets/lean/`.

1. Copy `lean/MkTex/P.lean` of the source to `assets/lean/MkLib/P.lean`.
2. Replace the identifier `MkTex` by `MkLib` everywhere: imports, `namespace`, qualified names, and notation. Replace the header: `mk-tex:link tex=…::L` becomes `mklib:link node=<notebook-id>/<statement-id>` of L, or `mklib:link workspace` for a workspace module of `theory-node.md`; a module whose L belongs to a later section becomes `mklib:link pending=L`. In comments, a mention of the TeX file or of a TeX label is replaced by the anchor or removed. Nothing else changes: no declaration, proof, import, or option.
3. Add the module to `assets/lean/MkLib.lean` in the order of the source barrel. Verification modules are not added.
4. When a pending module's section is migrated, its header is changed from `pending=` to `node=`; that is the only edit to an already migrated module.
5. Record the module in `modules` of the ledger with its new path, its marker, and the SHA-256 of its source file.

Build with `cd assets/lean && lake build`, then run the trust audit with `--draft`. A failure after a literal copy means the closure is incomplete or the renaming went wrong; it is not repaired by changing a proof. A defect found in the source, such as an unused import or a node placed before its dependency, is recorded as a deviation and reported, not fixed.

## The ledger

`ledger.json` holds:

| Key | Content |
| --- | --- |
| `source` | The repository, the manuscript, the Lean directory, and the commit that the working tree was on when the ledger began. |
| `outline` | Every part, chapter, and section in manuscript order, with its TeX line and label, the notebook or page it became, and its `status`, `pending` or `migrated`. |
| `labels` | Each TeX label of a statement: its notebook, its statement id, and its status, `reserved` or `migrated`. |
| `modules` | Each old module path: its new path, its marker (`node`, `workspace`, or `pending`), the label it was linked to, and `sourceSha256`. |
| `deviations` | Each departure from a literal transcription: the section label, the TeX line, and what was done and why. A deviation that concerns a Lean module names its new path in `module`. |
| `reviews` | Each coverage review, keyed by `<notebook-id>/<statement-id>`: the label, the verdict, the findings, the date, the SHA-256 of the statement node, and the SHA-256 of each linked module, as `--record-review` writes them. |

Write the ledger as JSON with two-space indentation and a trailing newline. Only this skill writes it, and `reviews` is written only through `--record-review`.

After a change to `scripts/reconcile.py`, run `python3 .agents/skills/user/migrate-from-tex/scripts/test_reconcile.py`, and add a case for every new finding.

## Cleanup

The migration is finished when every entry of `outline` is migrated, no module is pending, no reserved id is unused, and every linked theory-node has a passing coverage review that is not stale. Then delete this directory and remove its row from `.agents/skills/user/AGENTS.md`. From then on the library check refuses `pending=` markers and references to statements that do not exist, because it relaxes those two checks only while this directory exists.
