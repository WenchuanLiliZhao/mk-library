# No restatement

This rule divides the work between the notes and the rules. It binds every file under `.agents/`, every `AGENTS.md` of the vault, and the `description` of every skill.

## What each side holds

The notes hold the mathematics. The opening node and the wiki-nodes state, in their sections, every axiom, definition, theorem, proof, notation, shorthand, appellation, reading of a symbol, and remark of the library.

The rules and the skills hold the procedure: what to do, where the content is read, and for what purpose it is read there. They also hold what no note states: the layout of files, the front matter, the form of links, typography, the macros machinery, the Lean workflow, the checks, and who decides.

## The rule

1. A rule states no mathematical content: no formula of the theory, no definition or expansion of one, no choice between notations, no reading of a symbol, and no step of a proof. This holds for an example as for a requirement.
2. Where a rule depends on such content, it names the note and its section, and it says what the reader looks for there. It does not summarize what the reader will find.
3. Where a rule needs an instance, the instance is a note named by its path. The rule does not copy the sentence or the formula of that note.
4. A requirement of procedure is stated in one file. A rule or a skill that depends on it names that file and section and does not state it again. A skill states the steps of its task and sends each step to the rule it meets.
5. A row of an index, and the `description` of a skill, say what the file governs and when it is read. They do not summarize its requirements.
6. A placeholder may show a form, as `$…$` or `[[path|text]]`. A Lean identifier or a marker that the procedure itself uses, as `Classical.choose` or `mklib:link`, is procedure.

When a rule cannot be followed without content that no note states, the content is missing from a note. Report it to the human, who decides which note receives it; the rule does not supply it.

## Examples

A line marked Bad quotes a violation; it is not a requirement.

A notation is the note's, not the rule's:

```markdown
Bad:  Once a function is named and linked, the sentence writes $f(x)$.
Good: A further name that a linked node introduces is written as that node's `## _Convention_` states.
```

An instance is a path, not a copy:

```markdown
Bad:  A shorthand, as “$X$ embeds into $Y$” for an injection whose domain is $X$, has no declaration.
Good: A shorthand has no declaration. `wiki-nodes/set-theory/injective.md` § Convention holds an instance.
```

A skill sends its step to the rule:

```markdown
Bad:  Link a node once; the article stands outside the link; a verb alias takes the lowercase form.
Good: Link as `.agents/rules/prose.md` § Links states.
```
