# Discussions

This rule states what is fixed about `discussions/`. The directory holds the record of important discussions between the author and an AI, or between the author and other people. The path, the front matter, the question that awaits confirmation, the chat, and the decision of a discussion are fixed in `discussions/AGENTS.md`. The skill `discuss-in-doc` writes the question in English and asks the human to confirm it, and the discussion begins only then.

1. A note in `discussions/` is prose. An axiom, a definition, or a theorem written in it is not a wiki-node: the note has no `lean` field, no Lean is written for it, and copying a statement from it into `wiki-nodes/` does not make that statement a wiki-node.
2. The library check does not check the structure of a discussion; it checks only that its links have the form of `prose.md` § Links and resolve, and that its formulas use the macros of the vault. `discussions/AGENTS.md` is not a discussion and is not read by that check.
3. An objection of the human to a wiki-node is written here, and the discussion links to the node. The node itself is not changed, as `review.md` states.
4. A discussion is opened only by the human, directly or through `discuss-in-doc`. A change that a discussion proposes is made only when the human asks for it, outside the discussion.
