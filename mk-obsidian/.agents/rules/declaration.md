# Declaration

This rule states what a declaration form is, how the entries of a section `## _Declaration_` are built, which forms a note may write, and how an entry is worded. Where the section stands in the body of a wiki-node, and on which types it is absent, is fixed by `wiki-node.md` § Body.

## Declaration forms

A declaration form is a phrase by which a statement or a proof introduces a variable and puts a condition on it in force at once. The section `## _Declaration_` of a node holds the declaration forms of the notions that its statement lays down. The section of the opening node holds the forms by which a class is declared, and every node may use them. The section introduces no name and no symbol: a name or a notation that it uses is introduced in a `## _Statement_` or a `## _Convention_`.

Every passage that introduces a variable of the theory says what the variable is, by a noun or by a membership. A variable introduced by its letter alone is an error, also when the variable need meet no condition, because a condition left out by mistake could not then be seen. Variables of one kind are declared together after one plural noun, and the noun is not repeated for each of them. An index, or another variable of the metalanguage, is not a variable of the theory in this sense. The forms are read in `wiki-nodes/opening.md` § Declaration.

A form puts in force only what its words say. No condition is inferred from the letter of a variable, from the number of variables that a form names, or from a word that a passage leaves out, and no entry gives a form such a reading. A passage whose variable must meet a condition writes a form that says it, or writes the condition in words or in the formula; this holds for a variable that a passage introduces by “there is” or “for some” as for one that it introduces by “for any”. Which forms put no condition on a class, and which say that a class is a set, is read in `wiki-nodes/opening.md` § Declaration.

## Entries

The section consists of entries. Each entry opens with an h3 title that names what it declares, and one entry holds the forms that put the same conditions in force. Under its title, an entry is a list whose items begin with these labels, in this order:

| Label | Content | Presence |
| --- | --- | --- |
| `Form:` | One form, quoted as a passage writes it. | One or more |
| `Expansion:` | The conditions that each form of the entry puts in force, written as § Wording an entry states. | Exactly one |
| `Applies when:` | The condition under which a form of the entry may be written. | At most one |
| `Does not include:` | A condition that a reader might take a form of the entry to put in force and that it does not put in force. A passage that needs the condition writes it, by another entry or in words. | At most one |
| `Not used:` | A customary form that the library does not write, and the entry whose form is written in its place. The reason, when the node gives one, stands in `## _Remark_`. | Any number |

```markdown
## _Declaration_

### …

- Form: “…”.
- Expansion: For any …, the form puts in force that ….
- Not used: “…”; a form of § … is written instead.
```

## Closure

A form that a `## _Declaration_` lists as not used is not written in any note. A passage that needs a form that no `## _Declaration_` states, and that the forms of the opening node do not cover, is reported to the human, who decides which node receives it.

## Wording an entry

This section belongs to the default style of `prose.md`: it binds the drafts of an agent, and a passage that the human has written or revised is not judged by it, as `prose.md` § Default style states.

A form is quoted as a passage writes it. Every other item is one sentence, or a few, after its label. An expansion is written as a statement is: it binds every variable, links each notion of another node as `prose.md` § Links states, and states exactly the conditions that the form puts in force. Motivation, history, and the reason why a form is not used stand in `## _Remark_`.

`wiki-nodes/opening.md` § Declaration and `wiki-nodes/set-theory/function.md` § Declaration are the instances.
