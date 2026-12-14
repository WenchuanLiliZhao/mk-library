# Review files

This rule states what a file in `review/` is, how it is ordered, and how the human records a verdict.

## What a review file is

A review file is the table of contents of a book whose chapters are wiki-nodes. It does not restate the content of any node; it fixes the order in which the human reads the nodes and how they are grouped. To decide how a review file should look, consider how the table of contents of a monograph on the subject would look.

```markdown
## Fundamentals

### Classes and Membership

1. Opening: [[../classes-and-sets|Classes and Sets]]
	- [x] Drafted
	- [x] Ready
	- [x] Reviewed
	- [x] Published
2. Axiom: [[../wiki-nodes/set-theory/axiom-schema-of-class-comprehension|Axiom Schema of Class-Comprehension]]
	- [x] Drafted
	- [x] Ready
	- [x] Reviewed
	- [x] Published
3. Theorem: [[../wiki-nodes/set-theory/russells-paradox|Russell’s Paradox]]
	- [x] Drafted
	- [x] Ready
	- [ ] Reviewed
	- [ ] Published
```

## Rules

1. There is one review file for each subject, named with the subject directory’s slug, such as `review/set-theory.md`. An h2 heading is a chapter, an h3 heading is a section, and under a section stands one numbered list. A review file has no table.
2. Each item has the form `N. Type: [[path|text]]`. The items of a section are numbered from 1. The type word is the node’s `type` with its first letter capitalized, so `axiom` is written `Axiom`, `definition` is written `Definition`, `theorem` is written `Theorem`, and `opening` is written `Opening`. The link is exactly one wikilink, `[[path|text]]` in the form of `prose.md` § Link form, whose text is the first alias of the node, and the bar is written `|`. Under the item, indented by one tab, stand four task boxes, in this order: Drafted, Ready, Reviewed, Published. A box reads `[x]` when that flag is `true`, and `[ ]` when it is `false`.
3. The order follows the Lean dependencies: if a module of node B imports a module of node A, then A stands before B. The reading order is the order of h2 headings, h3 headings, and numbered items from top to bottom.
4. A wiki-node whose `ready` is `false` appears in no review file. Every wiki-node whose `ready` is `true` appears in exactly one review file, exactly once. The opening node, when its `ready` is `true`, is the first item of `review/set-theory.md`. An agent that sets `ready` to `true`, leaving `drafted` true, inserts the item in the right place of its review file in the same change.
5. The human sets `reviewed` to `true` when the review begins, leaving `drafted` and `ready` true, and sets `published` to `true` to make the article visible. `published` is set by the human only, as `wiki-node.md` states. The four boxes repeat those flags, and the type word repeats `type`. A change of either updates the item in the same change. A small change, as `wiki-node.md` states, leaves the flags and these boxes as they are. A large change sets `reviewed` and `published` to `false` and clears those two boxes in the same change. The review file holds no verdict apart from that repetition and the line of rule 6.
6. A theorem that other results once used, and that nothing uses any longer, carries a fifth line `- Unused` under its four boxes, indented by one tab. A theorem is used when a module of another node imports one of its modules, or when another wiki-node links to it. An agent whose change removes the last use of a theorem writes the line in the same change, and an agent whose change adds a use removes it. A final result that no other node was meant to use carries no such line.

## Checking

The library check verifies that every item resolves to a wiki-node, that its type word equals that node’s `type` and its four boxes equal `drafted`, `ready`, `reviewed`, and `published`, that every node whose `ready` is `true` appears exactly once, that the opening node is the first item of `review/set-theory.md` when its `ready` is `true`, that the order within a file does not contradict the imports, and that a line `- Unused` stands only under a theorem that nothing uses:

```bash
python3 .agents/skills/library-check/scripts/check.py
```
