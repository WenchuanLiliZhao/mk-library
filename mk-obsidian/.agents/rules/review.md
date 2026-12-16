# Review

This rule states what the review base is, how it orders the wiki-nodes, and how that order is kept.

## What the review base is

The review base is the file `review/node-review.base`, a base of Obsidian. It is the table of contents of a book whose chapters are wiki-nodes. It does not restate the content of any node; it fixes the order in which the human reads the nodes and how they are grouped. To decide that order, consider how the table of contents of a monograph on the subject would look. The verdict of the human is `status` on each node, as `wiki-node.md` § Status states. The base displays that field and records nothing of its own about it.

## Views

Every view of the base has the layout `bases-manual-order`. A view groups its rows by the property named under `groupBy`. `groupOrder` lists the values of that property, and `manualOrder` lists wiki-nodes by their paths from the vault root. The reading order of a view is its groups in the order of `groupOrder`, and, within each group, the nodes in the order of `manualOrder`.

1. Each subject has one view, named by the `category` of its nodes, as `Set Theory`. It groups by `sub-category`. Its `manualOrder` lists the opening node and every node of that subject, each once. Its `groupOrder` lists each `sub-category` of those nodes once, and `Opening` first, so that the opening node is the first node of the reading order.
2. The view `Overview` groups by `category`. Its `groupOrder` lists `Opening` first and then each subject once. Its `manualOrder` lists every wiki-node once: the opening node, and then, for each subject in the order of `groupOrder`, the nodes of that subject in the reading order of its view.
3. The reading order follows the Lean dependencies: if a module of node B imports a module of node A, then A stands before B in the reading order of every view that lists both.
4. A sub-category is a section of the book. A new sub-category takes the place in `groupOrder` where the table of contents of a monograph would put that section.

## Keeping the order

An agent that adds a wiki-node, deletes one, moves one into another subject, or changes its `sub-category` updates the base in the same change: the `manualOrder` and the `groupOrder` of the subject's view, and the `manualOrder` of `Overview`. A new node takes the place in its group that the dependencies and the table of contents of a monograph give it. The human may reorder rows and groups by dragging them in Obsidian. An agent that then finds `Overview` out of agreement with a subject's view rewrites the `manualOrder` of `Overview` to agree, and leaves the subject's view as the human arranged it.

## Checking

The library check reads the views of the base. It verifies that every entry of `manualOrder` is the path of a wiki-node and stands once, that each view lists the nodes and the groups that § Views requires, that the opening node is the first node of every subject's reading order, that the `manualOrder` of `Overview` agrees with the subjects' views, and that no reading order contradicts the imports. The filters of a view are not read.

```bash
python3 .agents/skills/library-check/scripts/check.py
```
