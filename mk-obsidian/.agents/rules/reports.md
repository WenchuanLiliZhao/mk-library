# Reports

This rule states when an agent writes a report, where the report stands, how it is laid out, and how it is closed. A report is the means by which a failure on a passage revised by the human goes to the human instead of being repaired by the agent.

## When

A report is written when the coverage review of the skill `node-review`, a requirement of `prose.md` § Requirements, or an error of the library check fails on a passage that `wiki-node.md` § Revisions by the human protects. The agent changes nothing in that passage. A departure of such a passage from `prose.md` § Default style, and a warning of the library check, are not reported. A finding on a passage that the human has not revised is handled as the check or the review states, and it is not reported here. The skill `check-note` is an exception: it reports every divergence of argument, whether or not the human revised the passage, and it repairs none. A correspondence comment that the skill adds is not such a finding.

One report covers one wiki-node and one run of reviews or checks. Findings on unprotected passages of the same run may be listed in the report under § Other findings, for the human’s information, when the agent has fixed them or will fix them in the same change.

## Where

A report is the file `reports/<YYYY-MM-DD>-<slug>.md`, where the date is the day of the run and the slug is the filename of the wiki-node without `.md`. A second report for the same node on the same day adds `-2`, `-3`, and so on. A report is written in the language the human uses with the agent. It names files by their paths in code spans and holds no wikilink, so that the library check does not read it as a note.

## Layout

```markdown
# Report: <path of the wiki-node>

Date: <YYYY-MM-DD>. Run: <the reviews or checks, with the verdict of each>.

## Summary

<One paragraph: how many protected passages failed, on which counts, and what the agent recommends.>

## Findings

### 1. <short name of the finding>

- Passage: <section and paragraph, and a quotation of at most one line>.
- Protected by: <the human’s revision, the suggestion, or the correspondence comment that protects it>.
- Count: coverage | requirement | check.
- Finding: <what departs, and the rule and section it departs from>.
- Options:
  1. Keep the passage. <What follows: the sentence that the correspondence comment would record, as `prose.md` § Correspondence comments item 5 states.>
  2. Revise the passage. <The exact Markdown of the revision.>
  3. Change the rule. <Which rule and section, and the sentence that would change.> Omit this option when no change of rule would help.
- Recommendation: <one option, and why, in one or two sentences>.

## Other findings

<Unprotected findings and what was done with them, or “None.”>

## Decision

<Left empty for the human, who writes one option per finding.>
```

Each finding stands on its own: the human can decide it without reading another finding or the review that produced it.

## Closing a report

The agent carries out a decision only when the human asks. A decision to keep a passage is recorded in its correspondence comment, which is written for it if it has none, as `prose.md` § Correspondence comments item 5 states; a decision to revise is applied as written; a decision to change a rule is made in that rule. When every finding of a report has been carried out, the report is deleted in the same change.
