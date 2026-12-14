# Lean trusted base

This rule states what a passing build of `lean/` is allowed to trust, the one placeholder that drafting may use, and the files that define the checks. It is a guarded file.

A passing build certifies only that the elaborated Lean statements follow, according to the kernel of Lean, from the axioms that Lean reports. A text search for `sorry` does not establish that: a new `axiom`, `native_decide`, `implemented_by`, `set_option debug.skipKernelTC`, a metaprogram, or redefined notation can each pass both the build and the search while proving nothing. The threat is not malice. It is a drafting agent that takes a shortcut the build does not reject.

## Closed dependencies

The package depends on no external Lake package. `lakefile.lean` has no `require`, and `lake-manifest.json` keeps `"packages": []`. Every `import` names a module under `MkLib`. The prelude and the tactics of Lean core may be used; Mathlib, Batteries, Aesop, and every other library may not, and the set theory is defined in this tree rather than borrowed. If new work seems to need an external package, stop and redesign inside `MkLib`, or ask the human.

## The logic only

Lean supplies the background logic of the opening node: classical first-order logic with identity, and the reading of an axiom schema. Every other object is built inside MK. Since the Lean schema of class comprehension accepts any `Prop`, a proposition that names a type of Lean's metalanguage, such as `Nat`, or that uses the choice operator to pick one of several candidates, can pass every check below while proving a statement in a theory larger than MK. `lean-workflow.md`, statement style 7, states what is excluded and what is exempt. Two checks enforce it. The default target `checkNoMetaLanguage` of `lakefile.lean` searches the text in every build, which gives early notice. The check `LogicOnly` of `TrustAudit.lean` reads the elaborated terms, so a renaming or a notation does not hide a use, and it is the one that decides. It scans every declaration of the library and rejects:

- a parameter whose type is not `Class`, a proposition, `Prop`, a type of the schema's encoding (`Fin k` or `Fin k → Class`), a formula or a term (`Class → … → Prop` or `… → Class`), or a predicate on proofs;
- a quantifier `∀` inside a statement, a hypothesis, or a proof that ranges over anything but classes, propositions, and the schema's encoding, so that no proposition quantifies over predicates of classes;
- an `∃` over anything but classes and propositions, which closes `Classical.axiomOfChoice` and `Classical.skolem`;
- a value type other than `Class`, `Prop`, a proposition, or an instance of a notation class;
- a definition, a type, or a constructor of Lean outside the short list of `LogicOnly.allowedData`, which holds the term formers of the logic, the schema's encoding, and the notation classes; theorems of Lean and propositional inductives remain free, since they carry no data;
- a direct use of the axiom `Classical.choice`, and `Classical.choose` or `Classical.choose_spec` on a witness other than an instance of comprehension or the existence of a function's value;
- a reference to the notation machinery of the library from a mathematical declaration.

A check that rejects nothing would also report no violation. Section 8 of the audit therefore runs `LogicOnly` on the test module `.agents/skills/trust-audit/tests/LogicOnlySelfTest.lean`, which writes out each leak and evasion above together with the patterns the library uses, and fails unless the check rejects exactly the declarations the module marks for rejection. A new evasion, once found, is added to that module before the check is changed.

## The axiom whitelist

Every declaration may depend only on the axioms listed in `lean/trusted-axioms.txt`: the three axioms of Lean core (`propext`, `Classical.choice`, `Quot.sound`), and the primitives and axioms of MK, each of which is stated by an `axiom` wiki-node or, for a primitive or a convention of the logical setup, by a vault module of `wiki-node.md`. Any other axiom reported by `collectAxioms` is a violation: `sorryAx` comes from `sorry` or `admit`, and `Lean.ofReduceBool` or `Lean.trustCompiler` from trusting compiled code. Adding a name to the whitelist changes the theory; it requires an `axiom` wiki-node and the approval of the human. An entry marked `derivable` is provable from the others and is kept only until the human decides; it is not to be imitated.

## The only placeholder

`sorry` is the only placeholder, because Lean always reports it. It may stand only in the working tree during a drafting session, and only as the proof of a proposition. It never stands for data or for a statement: no `def … := sorry`, no `sorry` inside a definition body or a statement type, and no instance valued in `sorry`. A file that contains `sorry` or `TODO(review)` is not committed, is listed in no `lean` field, and receives no `mklib:link` marker. Instead of committing a gap, finish the proof, or leave the declaration out of the file until it is proved; a hard step is split into helper lemmas in the same file.

## Banned constructs

The following are forbidden in `lean/` at every stage, drafting included: a new `axiom` that is not whitelisted; `native_decide`, `Lean.ofReduceBool`, `Lean.trustCompiler`; `@[implemented_by]` and `@[extern]`; `unsafe` and `partial def`; every `debug.*` option; `#eval`, `run_cmd`, `run_elab`, `run_meta`, `elab`, `elab_rules`, `macro`, `macro_rules`, and `syntax`; and `import Lean`. If a proof seems to need one of them, stop and tell the human. Do not route around it.

## Kernel replay and statement integrity

Final verification replays every `MkLib` declaration through the kernel in a fresh environment, which catches a declaration that entered the environment unchecked. No check, however, decides that a formal statement means what its wiki-node says. The following changes can alter the meaning of reviewed statements without touching a proof, so the audit lists them and the human reads them: any `notation`, `infix`, `infixl`, `infixr`, `prefix`, or `postfix`; any `instance`, above all on `Membership`, `HasSubset`, `SDiff`, and other notation classes; any `attribute […]`, `set_option`, or `open … in`; and any edit to `MkLib/Primitives.lean`, `MkLib/IsElement.lean`, or `MkLib/SetTheory/Axioms/`.

## Guarded files

The checks are only as trustworthy as the files that define them. An agent may propose a change to the paths below but does not make it in ordinary work; every change is reviewed by the human. Loosening a check to make a build pass is never a fix.

- `lean/lakefile.lean`, `lean/lean-toolchain`, `lean/lake-manifest.json`
- `lean/trusted-axioms.txt`
- `.agents/skills/trust-audit/`
- `.agents/rules/lean-trusted-base.md`

## Verification and commit

The trust-audit skill runs every machine check of this rule:

```bash
bash .agents/skills/trust-audit/scripts/trust-audit.sh --draft   # while drafting
bash .agents/skills/trust-audit/scripts/trust-audit.sh           # before a commit; must exit 0
```

In draft mode a `sorry` in the proof of a theorem is listed and allowed, and a guarded path that differs from `HEAD` is a warning. In final mode both are failures; after reviewing a guarded change, the human, not an agent, reruns with `--allow-guard-diff`. Agents prepare the work, run the audit, and report its review list. The human commits.
