# Lean links

This rule states how a wiki-node and a Lean module record their pairing on both sides, the markers of modules that are not paired, and how the links are kept true while notes and modules change. What may be paired is stated in `wiki-node.md`.

## Anchors

| Side | Anchor |
| --- | --- |
| A wiki-node | Its path from the vault root, `wiki-nodes/<subject>/<slug>.md`, or `wiki-nodes/opening.md` for the opening node |
| A Lean module | Its path from the vault root, `lean/MkLib/…/Foo.lean` |

An anchor holds paths only. Numbers and printed names are not anchors.

## The note side

A wiki-node records its modules in the `lean` field of its front matter, one path per module, in the order of their imports:

```yaml
lean:
  - lean/MkLib/SetTheory/Axioms/SchemaOfClassComprehension.lean
```

No other note lists a module. Which node lists the vault modules is stated in `wiki-node.md` § Pairing.

## The Lean side

The first block comment of a module, before its imports, is its header. The header holds exactly one marker line, indented by two spaces, and may hold further lines of prose after it.

```lean
/-
  mklib:link node=wiki-nodes/set-theory/russells-paradox.md
-/
```

The path after `node=` runs to the end of the line. A wiki-node filename is a slug, so the path contains no spaces.

| Marker | Used by |
| --- | --- |
| `mklib:link node=<wiki-node path>` | A module paired with a wiki-node, including each vault module of the closed list of `wiki-node.md`, which names the opening node |
| `mklib:companion of=<module path>` | A companion API file, as `lean-workflow.md` § Companion API files states |
| `mklib:example-verification status=verified node=<wiki-node path>` | A verification module, which `example-verification.md` states |

The barrel `lean/MkLib.lean` only imports, and it has no marker.

## Comments on revisions by the human

When the human revises the proof or the verification of a wiki-node so that it leaves out, merges, or reorders a part of the Lean proof, the note records the correspondence as `prose.md` § Correspondence comments states. Readability, which that section states once, needs no further record.

When the human asks that the correspondence stand in the module instead, or gives a reason other than readability, it is recorded in the paired module by one line comment directly above the `have`, the helper lemma, or the case concerned:

```lean
    -- mklib:note human 2026-12-10: what the note leaves out, or the reason the human gave
```

The comment gives the date of the revision and, in a short English clause, the correspondence or the reason, in the human's words as far as they go. An agent writes such a comment only at the human's request or when the human gives the reason, and never on its own judgment. A comment changes no declaration, proof, or import, and it names none of the types that the target `checkNoMetaLanguage` rejects, since that target reads comments too. The library check verifies the form.

## Agreement

A link holds when both sides name each other: every module in a node's `lean` exists and its header names that node, and the node named by a header exists and lists that module. The library check verifies this in both directions:

```bash
python3 .agents/skills/library-check/scripts/check.py
```

Run it after any change to a wiki-node, to a Lean header, or to the location of a module, and before reporting work as done.

## Keeping links true

Notes are edited by hand, by the human, as well as by agents. The `lean` fields and the headers are the record of a pairing; no other list is authoritative.

1. A wiki-node that disappears leaves its modules orphaned, and the check fails. Ask the human whether each module is to be deleted, kept for a node that will be written, or linked to another node. Do not write the node again on your own.
2. A wiki-node that the human adds with `status` `drafted` and an empty `lean` is left so unless the human asks for its formalization.
3. A module that is renamed or moved has its path changed in every `lean` field that lists it, in the same change.
4. A wiki-node that is renamed or moved has its path changed in every header that names it, in the same change, and links to it in other notes are updated.
5. A module is listed in `lean` only when it passes the trust audit and the node is complete in the sense of `wiki-node.md`.
