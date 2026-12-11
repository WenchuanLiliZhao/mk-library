---
name: migrate-to-vault
description: Temporary, invoked by the human only. Migrates wiki-nodes and their Lean modules into this vault from the Phereclus workspace phereclus-ws and the TeX skeleton of foundations-of-mathematics, as far as a target that the human names (a milestone node, a section, or a chapter). The sources are references: each unit is written anew as a pair of this vault, and the ledger records what came from where and whether each proof follows the source or was redesigned. When nothing is left to migrate, it asks the human whether to delete this skill and the migration context.
disable-model-invocation: true
---

# Migrate to the vault

This skill exists only for the migration, and only the human starts it, by naming a target. Everything that the migration alone needs lives in this directory: this file, `config.json`, `ledger.json`, and `scripts/`. The sources are references. They decide which statements are migrated and in which order, and they supply the mathematical content, the human's revisions, the notation and the remarks, and a candidate argument for each proof. The note and its modules are written anew, as a new pair of `lean-workflow.md`, by the rules of this vault. The source Lean may be read, and a fragment of it that meets those rules may be reused; no module is copied and then repaired. Read `wiki-node.md`, `lean-link.md`, `review.md`, `prose.md`, and `lean-workflow.md` before a run.

## Sources

The sources are read from their working trees and are never edited. Their paths stand in `config.json`.

| What | Where | Use |
| --- | --- | --- |
| Lean modules | `phereclus-ws/assets/lean/MkLib/` | The declarations a unit needs, the paths of its modules, and a candidate argument for its proofs. `importRewrites` in `config.json` maps a source import to its counterpart in this vault. |
| Statements and proofs | The pages of the notebooks of `phereclus-ws` that `config.json` lists | The content of `## _Statement_`, and a candidate argument for `## _Proof_`. These pages are newer than the TeX and carry the human's revisions, so they prevail on content. |
| Notation and remarks | The TeX skeleton of foundations-of-mathematics, and the expository paragraphs and `remark` statements of the page next to the statement | The text of `## _Convention_` and `## _Remark_`. The earlier migration into `phereclus-ws` left out most environments `notation` and `remark`, so the TeX is often their only source. |
| The map from TeX labels to statement ids | `phereclus-ws/.agents/skills/user/migrate-from-tex/ledger.json`, field `labels` | Finding the page statement that corresponds to a TeX environment. |

A source module names its node in its header as `mklib:link node=<notebook-id>/<statement-id>`, and a vault module carries `mklib:link workspace`. In a listed notebook, a top-level page of the sidebar is a chapter and its children are sections. Each listed notebook has a subject, which names the directory `wiki-nodes/<subject>/` and the review file of its nodes. When the page and the TeX disagree on the content of a statement or a proof, the page is used, and the disagreement is recorded in the ledger and reported to the human.

## The planner

The planner reads the sources, the vault, and the ledger, and writes nothing. Run it from the vault root.

```bash
python3 .agents/skills/migrate-to-vault/scripts/plan.py outline
python3 .agents/skills/migrate-to-vault/scripts/plan.py plan "<target>" ["<target>" ...]
python3 .agents/skills/migrate-to-vault/scripts/plan.py show <statement-id>
python3 .agents/skills/migrate-to-vault/scripts/plan.py remaining
```

`outline` lists the chapters and sections with what each has migrated. `plan` resolves targets and lists, in order, the units still to migrate. `show` prints everything a unit needs: the statement, its proof, the remarks and expository paragraphs around it, the TeX environment with the same label and the notation and remarks that follow it, and the source modules. `remaining` counts what is left in the whole source. `plan` also lists the notation gaps of its units. `plan` and `show` mark a unit `redesign` when its source modules contain what the target `checkNoMetaLanguage` of `lean/lakefile.lean` rejects, namely a type of Lean's metalanguage or a use of the choice operator that picks one of several candidates, and they list each such line. Each command takes `--json`.

## Targets

The human names one or more targets when invoking the skill.

| Target | Given as | Units |
| --- | --- | --- |
| Milestone | A node, by its statement name or alias, its statement id, its TeX label, or one of its Lean modules | The node. |
| Section | The title or page id of a section | Every theory statement on that page. |
| Chapter | The title or page id of a chapter | Every theory statement on the chapter page and on its sections. |

To these the planner adds, transitively, every node that owns a module imported by a module of a unit, and the vault modules that the imports reach, and it removes what the ledger records as migrated. A theory statement is a statement of kind `axiom`, `definition`, `theorem`, `lemma`, or `corollary`. When a target is ambiguous or matches nothing, the planner says so; ask the human which was meant, and do not guess. Units outside the plan are not migrated, even when they stand next to one on the source page.

## A run

1. Run `plan` on the targets. If it reports `nothing to migrate for this target`, go to the last section. Otherwise migrate the units in the order the plan gives, each as the next section states. The run starts without asking the human to confirm the plan, with one exception: the plan lists under `notation gaps` the commands in the source formulas of its units that are neither macros of the vault nor standard commands of the library check, and the standard commands whose brace argument a macro’s definition already contains or is a name of more than one letter, as `\mathrm{Min}`. A letter set in another typeface, as `\mathcal{A}` for a class of classes, is therefore not listed. A listed command with a candidate macro is rewritten with that macro when the macro’s `usage` says that it denotes the same thing, as `\mathcal{P}(x)` becomes `\Power{x}`; it is not rewritten when the macro means something else. Every other listed command is a gap. If there are gaps, stop before the first unit: list them with where they occur, propose for each a macro name, a definition, and a `usage`, and let the human add the entries to the macros file, as `prose.md` § Notation states. Resume when every listed command is either rewritten or covered by a new macro.
2. The vault modules are already in the vault and are paired with the opening node, `classes-and-sets.md` at the vault root; a unit does not bring them. The source page’s account of classes, membership, sets, and subclasses lives in that node, so it is not carried over again.
3. The run stops at the first failure that the next section does not tell how to fix, and reports it. The units migrated before it stay migrated.
4. At the end, run the trust audit once more and the library check, and report as § Reporting states.

## Migrating one unit

1. Read the unit with `show`.
2. Settle the design of the proof before anything is written, as `lean-workflow.md` § Drafting a module requires: the lemmas, the case splits, and the shape of any induction. The source's argument is followed when it meets the rules of this vault and uses only nodes that stand before the unit in the reading order of the review files. A unit that the planner marks `redesign`, and a unit whose source argument rests on a later node, as the old proof of the subset theorem rested on the replacement theorem, receives a new argument. Where a source iterates along Lean's natural numbers, the new argument takes the least class closed under the step; where it picks one of several candidates, it takes the whole class of them. Record the design under the unit in the ledger. If no argument within the rules is found, stop the run and report the unit.
3. Write the wiki-node under `wiki-nodes/<subject>/`, as `wiki-node.md` states:
   - The filename is the slug of `wiki-node.md`, as in `axiom-schema-of-class-comprehension.md`. The first alias is the title, as in “Axiom Schema of Class-Comprehension”; the slug is not an alias. The other aliases follow `wiki-node.md` § Aliases.
   - The kinds `lemma` and `corollary` of the source become `theorem`.
   - The statement carries the mathematical content of the source page. The proof is written once the modules of step 5 compile, and it follows their argument, as the writing skill states. The wording of both is that of this vault, as `prose.md` states, and a formulation the source uses is not kept when those rules require another. In particular, once the value of a function is available, an assignment is written with the value, as `prose.md` § Notation states, and the paired declaration is written in that same formulation; a source that states the assignment by membership of an ordered pair is changed on both sides. The formulas use the macros of the vault and nothing else: a direct form that a macro covers, as `\mathcal{P}` for `\Power`, is rewritten with the macro, and no macro is invented. A reference to another statement becomes a link to its wiki-node when that node is in the vault, in the form of `prose.md` § Links; the words of the opening node are not linked. Otherwise it is written as the name in plain text and recorded in the ledger under `pendingLinks`.
   - A source definition of a predicate that is a shorthand of `wiki-node.md` § Shorthands in a convention, as the definitions of embedding and of equipotence are, is not written as a node of its own. Its clause goes into the `## _Convention_` of the host node, the forms of its name become aliases of that node, and no module is written for it. A later unit that uses it writes the expansion, as `lean-workflow.md` § Statement style item 8 states, and a source import of its module is replaced by imports of the modules that the expansion names; for embedding, these are `FunctionFrom` and `Injective`. The unit is recorded in the ledger with the host node as its `node`, an empty `modules`, and a deviation that names the host node.
   - A notation that the page introduces right after the statement, as the class-builder notation after the axiom schema of class-comprehension, goes into `## _Convention_`. A TeX `remark` that belongs to the statement, and a `remark` statement of the page that follows it, go into `## _Remark_` under an h3 title.
   - A definition states no existence claim, as `wiki-node.md` § What licenses a definition states, even when the source page or the TeX proves one beside it; such a proof is recorded in the ledger under `leftBehind`. Its statement links the node that licenses it: a definition by the class-builder invokes the axiom schema of class-comprehension by its verb alias, as `is [[axiom-schema-of-class-comprehension|defined]] by`, which the source does not write; and a definition licensed by a theorem links that theorem in a lead-in, or holds it in plain text under `pendingLinks` while the theorem is not yet in the vault. A lemma inside a defining module that proves the existence or uniqueness of its witness is a helper lemma that the node does not narrate, and it is written to the rules of this vault like every other declaration. When that lemma proves more than an instance of class-comprehension, as `addRel_exists` in `Definitions/Numbers/Addition.lean` does by induction, it is recorded in the ledger under `licenses` and reported, so that the human may later make it a theorem of its own.
   - `drafted` is `true` and the other three flags are `false`, and `lean` is empty, until step 8.
4. Resolve the pending links that this node satisfies: in every note that holds one, replace the plain-text name by the link, and remove the entry from `pendingLinks`.
5. Write each module of the unit as a new module under `lean-workflow.md` § Drafting a module, at the path the source uses under `lean/MkLib/` unless the design calls for another: the statements first, each proved by `sorry`, then one proof per build. Its header carries `mklib:link node=<path of the new note>` and nothing of the source header. Its imports name modules of this vault. A source import that `importRewrites` names, which `show` lists as `import rewrite`, becomes the module it maps to, because the vault no longer keeps the source module, or keeps one of its declarations in that other module: `emptyClass_exists` is gone, and `epsilon_induction`, an axiom of the source's `Foundation.lean`, is a theorem of `Theorems/MembershipInduction.lean`. The declarations meet `lean-workflow.md` § Statement style and state the same claim as the note, in the formulation `prose.md` requires; a helper that only unfolds a relation defined by membership of pairs may keep that membership, and the main declaration does not keep a pair formulation where the note states a value. A fragment of the source module that already meets these rules may be reused. Add the module to the barrel in an order compatible with the imports.
6. Build and audit:
   ```bash
   cd lean && lake build
   cd .. && bash .agents/skills/trust-audit/scripts/trust-audit.sh --draft
   ```
   Until the human commits, the audit may report the guarded files as changed; that report alone does not stop the run, and it is passed on to the human. A failure of the trusted base is not repaired by changing a check, the whitelist, or a guarded file, and it stops the run. A failing proof is fixed in that declaration, under the drafting rules of `lean-workflow.md`. Then write the proof of the note, as step 3 states.
7. Run the coverage review of the node-review skill on the node and its modules, and the register review on the node. Where either fails, fix the side at fault, and fix the other side when `wiki-node.md` § Coverage requires them to state the same claim. A mathematical disagreement between the sources, or a claim the rules of this vault do not settle, is reported and stops the unit. The reviews of units that do not depend on one another may run in parallel.
8. When both reviews pass, list the modules in `lean`, set `ready` to `true` and leave `drafted` true, leave `reviewed` and `published` false, set `update` to the date, and insert an item for the node in `review/<Subject>.md`, as `review.md` states. The item records the node’s `type` and the four boxes for `drafted`, `ready`, `reviewed`, and `published`. Its h2 heading is the title of its chapter and its h3 heading the title of its section; a heading not yet in the file is added where the source sidebar orders it. The items of that section are numbered from 1.
9. Run the library check; it must exit 0.
   ```bash
   python3 .agents/skills/library-check/scripts/check.py
   ```
10. Record the unit in the ledger.

A unit that the planner marks unpaired has no Lean in the source. Its node is written as in step 3 and reviewed for register only; it stays with `drafted` true and an empty `lean`, stands in no review file, and is recorded in the ledger as unpaired.

## What is left behind

A run carries over wiki-nodes only. Expository paragraphs of a page that belong to no statement, such as the opening account of classes and membership or the abbreviation $X \subseteq Y$, have no place among the sections of a wiki-node unless they introduce a convention of one. They are recorded in the ledger under `leftBehind`, with their source, and the human decides where they go. Examples are left behind in the same way, until `example-verification.md` gives them a place.

## The ledger

`ledger.json` holds:

| Key | Content |
| --- | --- |
| `units` | One entry per migrated node: its path; its source page and statement id; its TeX label; each module with its source path and its path in the vault; its design, namely whether the proof follows the source's argument or was redesigned, and for a redesign the reason and the argument used; the verdicts of the reviews with their date; whether it is unpaired; and any disagreement between the sources. |
| `pendingLinks` | References written as plain text because their target was not yet in the vault, with the note that holds them and the source statement id of the target. |
| `leftBehind` | Passages of the sources that were not carried over, with their source and the reason. |
| `licenses` | Lemmas inside a copied defining module that prove the existence or uniqueness of its witness by more than an instance of class-comprehension, with the module, the declaration, and the node; each is a candidate for a theorem of its own. |
| `milestones` | Each target the human named, its kind, its date, and whether it was reached. |

The live `lean` fields and Lean headers are the only record of a pairing. When the ledger and the vault disagree, the vault wins, and the disagreement is reported to the human.

## After a unit is migrated

The vault is then the only place where that node and its modules are edited. A later change to the source is not carried over unless the human asks for it.

## Reporting

At the end of a run, report to the human: the targets and whether each was reached; the units migrated, with their paths; the units redesigned, each with its reason; the outcome of the build, the trust audit, and the library check; the verdicts of the reviews; the disagreements between the sources; the pending links; what was left behind; the lemmas recorded under `licenses`; and the last line of `remaining`.

## When nothing is left

When `plan` finds nothing to migrate for the targets, report that, and run `remaining`. If its count is not zero, the run ends there.

If `remaining` reports `nothing to migrate`, the migration is finished. Show the human what the ledger still holds, namely the open `pendingLinks`, every `leftBehind` entry, every `licenses` entry, and every disagreement between the sources, together with the notebooks of `phereclus-ws` that `config.json` does not list, since nothing of theirs was migrated. Then ask the human, with a question that has the options below, whether to delete this skill and the migration context.

- Delete. Remove exactly the following, then run the library check and report:
  - this directory, `.agents/skills/migrate-to-vault/`, with the ledger, the configuration, and the scripts;
  - its row in `.agents/skills/AGENTS.md`;
  - step 5 of `.agents/skills/node-review/SKILL.md`, which records verdicts in the ledger;
  - in `.agents/rules/lean-workflow.md`, the sentence on the units of the temporary migration skill;
  - in `.agents/rules/example-verification.md`, the clause “and an example met during the migration is reported to the human rather than carried over”;
  - the directory `prompts/`, if it still exists.
- Keep. Change nothing, and say that the skill may be invoked again.

The sources are not touched in either case. Whatever the ledger still held is lost with it on deletion, so the human decides on those entries before answering.
