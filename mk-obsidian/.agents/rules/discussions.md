# Discussions

This rule states the little that is fixed about `discussions/`. The front matter and the structure of a discussion are not yet decided.

1. A note in `discussions/` is prose. An axiom, a definition, or a theorem written in it is not a wiki-node: the note has no `lean` field, no Lean is written for it, and copying a statement from it into `wiki-nodes/` does not make that statement a wiki-node.
2. The library check does not check the structure of a discussion; it checks only that its links have the form of `prose.md` § Links and resolve.
3. An objection of the human to a wiki-node is written here, and the discussion links to the node. The node itself is not changed, as `review.md` states.
4. Until the human fixes a structure, an agent does not impose one on a discussion.
