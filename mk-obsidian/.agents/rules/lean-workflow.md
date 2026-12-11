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
5. Before a new module mirrors the structure of an existing one, its header maps each piece of the source to its counterpart, for instance base and successor cases to minimal and non-minimal elements, and each branch is checked to be valid in the new setting.
6. A defining module chooses its own witness, as `wiki-node.md` § What licenses a definition states. A class given by the class-builder is `Classical.choose` of one instance of `schemaOfClassComprehension`, followed by its `mem_…_iff` and `mem_…_iff'`. A license that needs a proof of its own is a theorem in its own module, which the defining module imports.
7. Lean supplies the background logic of the opening node and nothing else; every other object is built inside MK. A definition, a statement, or a proof therefore quantifies over `Class` only. The types of Lean's own metalanguage, such as `Nat`, `Int`, `List`, `Finset`, or `Array`, a function from such a type into `Class`, and recursion or induction on such a type do not occur in it. The one exception is the encoding of the schema itself: the arity `n` of `schemaOfClassComprehension`, its parameters `Fin n → Class`, and the `Fin.cases` and `Fin.elim0` that supply them. A parameter of type `Class → Prop` or `Class → Class` stands for a formula or a term of the language, and every instance of it is one. Lean's choice operator names only a class that exists uniquely: `Classical.choose` is applied to an instance of `schemaOfClassComprehension`, whose witness extensionality makes unique, or to the existence of the value of a function, and to nothing else. It never picks one of several candidates: a class built from such a pick takes a global choice from Lean, and even where MK proves the same choice, as limitation of size eventually does, the proof is to derive it inside MK. Existential elimination by `obtain` or `rcases` is logic and remains free. The reason for all of this is one: the Lean schema accepts any `Prop`, while the schema of its wiki-node accepts only a formula of the language of set theory. A formula that names a Lean type or a choice has no counterpart there, and a proof through it establishes a statement the theory as written may not prove, although the build and the trust audit both pass. Where a proof needs natural numbers, it uses the natural numbers defined in the theory, after the node that defines them; until then, the proof is rewritten without them, for instance with the least class closed under an operation in place of an iteration. Where a proof seems to need a choice, it is rewritten to use the whole class of candidates, as the replacement theorem uses fibres. The default target `checkNoMetaLanguage` of `lean/lakefile.lean` searches every source under `MkLib` for these names, comments included, in every build: it rejects the types of the metalanguage, except the sort `Class : Type` in `Primitives.lean` and the arity of the schema, and every use of the choice operator other than the two above. The trust audit then reads the elaborated terms and decides, as `lean-trusted-base.md` § The logic only states; it also rejects what no name reveals, such as a quantifier over `Class → Prop` inside a statement or an `∃` over functions. A `Fin` that indexes a family of classes outside the schema's encoding is still left to the reading.
8. A shorthand of `wiki-node.md` § Shorthands in a convention has no declaration: no `def`, no `abbrev`, and no `notation`. The header comment of the module paired with its host node says how the note reads it and gives its expansion in Lean, as `∃ f, IsFunctionFrom f X Y ∧ IsInjective f` for “$X$ embeds into $Y$”. A statement that uses the shorthand writes that expansion in full, and the name of a theorem describes the expansion rather than the shorthand, as `exists_injection_trans` does. A notation for a shorthand is written only when the human decides so, and it is then a review item of the trust audit.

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
