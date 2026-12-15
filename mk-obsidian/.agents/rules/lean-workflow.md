# Lean workflow

This rule states how a wiki-node and its modules are enrolled, how one Lean module is drafted, and the style of its statements. It binds every new file under `lean/`. What a placeholder may be, and what may never be used, is stated in `lean-trusted-base.md`.

## Enrollment

1. One pair at a time. Write one wiki-node and its new module or modules, then stop. Do not batch unrelated pairs.
2. A missing prerequisite is its own earlier pair. If the node depends on a concept that has no wiki-node and no module, enroll that concept first, and place it before the dependent node.
3. Validate before continuing. After each pair, run the library check and the trust audit, and fix every failure before the next pair.
4. The human commits each validated pair on its own, so that review and rollback concern one node.
5. Existing Lean is not edited. New work adds new `.lean` files only; the proofs, declarations, and imports of committed modules are left as they are, whether for refactoring, style, or cleanup. The one exception restores the semantic parity of `wiki-node.md` § Coverage between a node and its module: it is its own change, it is flagged to the human, and its description says which side was wrong and why. A comment of `lean-link.md` § Comments on revisions by the human may be added to a committed module, changed, or removed; the module is then built and audited as after any change. Helper lemmas for a new node belong in that node's new file.

A unit of the temporary migration skill is new work in the sense of item 5: its note and its modules are written as a new pair under this rule, with the sources as references. Once the unit is recorded in the ledger, its modules are existing Lean.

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
5. Before a new module mirrors the structure of an existing one, its header maps each piece of the source to its counterpart, and each branch is checked to be valid in the new setting.
6. A definition is licensed as `wiki-node.md` § What licenses a definition states. A class given by the class-builder is `Classical.choose` of one instance of `schemaOfClassComprehension`, followed by its `mem_…_iff` and `mem_…_iff'`.
7. Lean supplies the background logic of the opening node and nothing else; every other object is built inside MK. A definition, a statement, or a proof therefore quantifies over `Class` only. The types of Lean's own metalanguage, such as `Nat`, `Int`, `List`, `Finset`, or `Array`, a function from such a type into `Class`, and recursion or induction on such a type do not occur in it. The one exception is the encoding of the schema itself: the arity `n` of `schemaOfClassComprehension`, its parameters `Fin n → Class`, and the `Fin.cases` and `Fin.elim0` that supply them. What a parameter of type `Class → Prop` or `Class → Class` stands for is read in `wiki-nodes/opening.md` § Remark, On the Lean modules; every instance of it is of that kind. `Classical.choose` is applied only to an instance of `schemaOfClassComprehension` or to the existence that `wiki-nodes/set-theory/function.md` § Statement gives for a value, and to nothing else. Why the class-builder names one class is read in `wiki-nodes/set-theory/axiom-schema-of-class-comprehension.md` § Remark. It never picks one of several candidates, since a class built from such a pick takes a global choice from Lean. Existential elimination by `obtain` or `rcases` is logic and remains free. The reason is the one `wiki-nodes/opening.md` § Remark, On the Lean modules, gives; a proof through a Lean type or a choice may prove what the theory as written does not, although the build and the trust audit both pass. Where a proof needs natural numbers, it uses the natural numbers defined in the theory, after the node that defines them; until then, the proof is rewritten without them, for instance with the construction of `wiki-nodes/set-theory/schröder–bernstein-theorem.md` in place of an iteration. Where a proof seems to need a choice, it is rewritten to use the whole class of candidates, as `wiki-nodes/set-theory/replacement-theorem.md` § Proof does. The default target `checkNoMetaLanguage` of `lean/lakefile.lean` searches every source under `MkLib` for these names, comments included, in every build: it rejects the types of the metalanguage, except the sort `Class : Type` in `Primitives.lean` and the arity of the schema, and every use of the choice operator other than the two above. The trust audit then reads the elaborated terms and decides, as `lean-trusted-base.md` § The logic only states; it also rejects what no name reveals, such as a quantifier over `Class → Prop` inside a statement or an `∃` over functions. A `Fin` that indexes a family of classes outside the schema's encoding is still left to the reading.
8. A shorthand of `wiki-node.md` § Shorthands in a convention has no declaration: no `def`, no `abbrev`, and no `notation`. The header comment of the module paired with its host node says how the note reads it and gives its expansion in Lean. The expansion is the one the host node's convention states. The instance is `wiki-nodes/set-theory/injective.md` § Convention. A statement that uses the shorthand writes that expansion in full, and the name of the Lean theorem describes the expansion rather than the shorthand. A notation for a shorthand is written only when the human decides so, and it is then a review item of the trust audit.

These rules bind new files. Modules committed before them are not retrofitted, except that a committed module which declares a shorthand is brought under item 8 when the human asks, in a change of its own that renames its declarations and updates every module that uses them.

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
