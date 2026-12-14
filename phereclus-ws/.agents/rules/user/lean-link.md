# Lean links

This rule states the comments that record a pairing between a page and a Lean module, the marker by which a workspace module names the whole workspace instead, and how they are kept true while pages and modules change. What may be paired is stated in `theory-node.md`.

## Anchors

| Side | Anchor |
| --- | --- |
| A theory-node | `<notebook-id>/<statement-id>` |
| The whole workspace | The word `workspace` |
| A Lean module | Its path from the workspace root, `assets/lean/MkLib/…/Foo.lean` |

An anchor holds ids and paths only. Titles, numbers, and names change, and are not anchors.

## The page side

A link is one string in the `comments` of the block that carries it. The string is exactly the form below, with one space after the colon-word and nothing after the path.

```text
mklib:link lean=assets/lean/MkLib/SetTheory/Axioms/Extensionality.lean
```

A theory-node carries one such comment per module it covers, in the order of the modules' imports. No other block carries `mklib:link`, and no comment names a workspace module. The comments of a statement may also hold notes of the human; a note never begins with `mklib:`.

An example that a verification module checks carries one comment in the form below; an example that cannot yet be checked carries the second form instead.

```text
mklib:example-verification status=verified lean=assets/lean/MkLib/SetTheory/Verifications/Foo.lean
mklib:example-verification status=out-of-scope reason=Needs the representation of well-ordered sets, which is not enacted.
```

`example-verification.md` states when each applies.

## The Lean side

The first block comment of a module, before its imports, is its header. The header holds exactly one marker line, indented by two spaces, and may hold further lines of prose after it.

```lean
/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/r6EE4cfKP7k44hdw8BAdY
-/
```

| Marker | Used by |
| --- | --- |
| `mklib:link node=<notebook-id>/<statement-id>` | A module paired with a theory-node |
| `mklib:link workspace` | A workspace module of the closed list of `theory-node.md`; it concerns the whole workspace and is paired with no theory-node |
| `mklib:companion of=<module>` | A companion API file, which `lean-workflow.md` states; it is not paired |
| `mklib:example-verification status=verified node=<notebook-id>/<statement-id>` | A verification module; the id is that of the example statement |

The barrel `assets/lean/MkLib.lean` only imports, and it has no marker. While the temporary migration skill exists, a module brought over ahead of its section may carry `mklib:link pending=<old TeX label>`; the library check refuses that marker once the migration skill is removed.

## Agreement

A link holds when both sides name each other: the module named by a comment exists and its header names that statement, and the statement named by a header exists and carries a comment naming that module. The library check verifies this in both directions:

```bash
python3 .agents/skills/user/library-check/scripts/check.py
```

Run it after any change to a page that holds a theory-node, to a Lean header, or to the location of a module, and before reporting work as done.

## Keeping links true

The pages are edited by hand, by the human, as well as by agents. The comments on both sides are the record of a pairing; no other list is authoritative.

1. A theory-node that disappears leaves its module orphaned, and the check fails. Ask the human whether the module is to be deleted, kept for a node that will be written, or linked to another node. Do not write the node again on your own.
2. A theory-node that the human adds without a link is reported as unpaired. Leave it unpaired unless the human asks for its formalization.
3. A module that is renamed or moved has its path changed in every comment that names it, in the same change.
4. A node that moves within its notebook needs no change. A node that moves to another notebook changes its anchor, and every header that names it is updated.
5. A link is added only when the theory-node is complete in the sense of `theory-node.md`.
