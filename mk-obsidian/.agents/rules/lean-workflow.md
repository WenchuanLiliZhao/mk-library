# Lean workflow

This rule states how a wiki-node and its modules are enrolled, how one Lean module is drafted, and the style of its statements. It binds every new file under `lean/`. What a placeholder may be, and what may never be used, is stated in `lean-trusted-base.md`.

## Enrollment

1. One pair at a time. Write one wiki-node and its new module or modules, then stop. Do not batch unrelated pairs.
2. A missing prerequisite is its own earlier pair. If the node depends on a concept that has no wiki-node and no module, enroll that concept first, and place it before the dependent node.
3. Validate before continuing. After each pair, run the library check and the trust audit, and fix every failure before the next pair.
4. The human commits each validated pair on its own, so that review and rollback concern one node.
5. Existing Lean is not edited. New work adds new `.lean` files only; the proofs, declarations, and imports of committed modules are left as they are, whether for refactoring, style, or cleanup. The one exception restores the semantic parity of `wiki-node.md` § Coverage between a node and its module: it is its own change, it is flagged to the human, and its description says which side was wrong and why. Helper lemmas for a new node belong in that node's new file.

The copies that the temporary migration skill states are not edits in the sense of item 5. Bringing a module over includes its header, the imports that the skill's configuration names, and the reformulation of its declarations and proofs that the skill requires so the module meets the rules of this vault. Once the unit is recorded in the ledger, the module is existing Lean.

## Drafting a module

1. Skeleton first. The first pass of a new file writes only the statements of its declarations, each proved by `sorry`, and definitions in full. Then build:
   ```bash
   cd lean && lake build MkLib.<Path>.<Module>
   ```
   No proof body is written until every statement type-checks.
2. One proof per build. Replace exactly one `sorry`, then build. Do not change more than one declaration between two builds.
3. Definitions before use. A declaration uses only what stands above it and has compiled.
4. Three-strike fuse. If the same declaration still fails after three consecutive attempts, revert its body to `sorry`, write `-- TODO(review): <one-line summary of the error>` directly above it, and move on. The list of `TODO(review)` lines is the handoff to the human.
5. No wholesale rewrites. Fixing an error changes only the failing declaration; declarations that compile are not reordered, renamed, or rewritten.

Proof design, meaning the list of lemmas, the case splits, and the shape of an induction, is settled in the plan before drafting begins. A drafting session executes the plan. If the plan turns out to be wrong, mark `TODO(review)` and stop rather than invent a new architecture.

## Statement style

1. No `let` in a definition of a proposition or in a statement type. Write the subterm in full, for example `initialSegment prec X a`.
2. Every class built with `schemaOfClassComprehension` has, in the same file and immediately after its `mem_…_iff`, a lemma `mem_…_iff'` whose membership condition is fully unfolded, with no `Fin.cases` and no dependent proof argument. Later proofs use only the `iff'` form.
3. A theorem statement longer than fifteen lines is split, usually into existence, uniqueness, and equation theorems. One wiki-node may then cover the group, as `wiki-node.md` § Bundling allows.
4. When `▸`, `subst`, or an application fails on a mismatch of proof arguments, for instance two `memRelPair …` terms that differ only in an embedded proof, do not keep trying casts. Convert the hypotheses through the relevant `_iff'` lemma into a form free of proof arguments, such as `orderedPair … ∈ R`, rewrite there, and convert back.
5. Before a new module mirrors the structure of an existing one, its header maps each piece of the source to its counterpart, for instance base and successor cases to minimal and non-minimal elements, and each branch is checked to be valid in the new setting.
6. A defining module chooses its own witness, as `wiki-node.md` § What licenses a definition states. A class given by the class-builder is `Classical.choose` of one instance of `schemaOfClassComprehension`, followed by its `mem_…_iff` and `mem_…_iff'`. A license that needs a proof of its own is a theorem in its own module, which the defining module imports.

These rules bind new files. Modules committed before them are not retrofitted.

## Companion API files

When new work needs a lemma that an old module keeps `private`, or an `iff'` form that it never exposed, do not edit the old module. Either copy a small helper into the new node's own file, or create a companion file `<OldModule>Api.lean` beside the old module. A companion file imports the old module and states public lemmas derived from it. It does not restate or alter the old declarations, it is not paired with a node, and its header carries `mklib:companion of=<old module>`. It follows the drafting rules above.

## Verification

While drafting, after each build:

```bash
bash .agents/skills/trust-audit/scripts/trust-audit.sh --draft
```

At the end of a pair:

```bash
python3 .agents/skills/library-check/scripts/check.py
bash .agents/skills/trust-audit/scripts/trust-audit.sh
```

Both must exit 0. Report the audit's review list to the human.
