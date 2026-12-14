# MK library vault

This vault states Morse–Kelley set theory (MK) as a book of notes and checks every axiom, definition, and theorem of that book in Lean. The notes are written to be read; the Lean project is written to be checked. This file explains why the vault is arranged as it is, and above all why a green build of `lean/` is allowed to count as evidence. The working rules themselves stand in `AGENTS.md` and in `.agents/rules/`.

## Notes and modules

Each wiki-node in `wiki-nodes/` states one axiom, definition, or theorem in prose, and its front matter names the Lean modules that formalize it. The opening node `classes-and-sets.md` fixes the logic, the primitives, and the abbreviations before any subject is read, and the review files in `review/` fix the order in which the nodes are read, as the table of contents of a monograph does.

The two sides are kept in step for one reason. A proof in prose can be read but not mechanically checked, and a proof in Lean can be checked but is hard to read. A node whose proof follows the argument of its module gives the reader both at once, provided that the module proves what the node states. Whether it does is decided by reading; the remaining sections concern what a machine can decide.

## What a green build certifies

A successful build shows only that the elaborated Lean statements follow, according to the kernel of Lean, from the axioms that Lean reports. It does not show that the statements follow from MK. A drafting agent can make the build succeed by a shortcut that proves nothing, and the vault therefore surrounds the build with checks that reject such shortcuts.

Some checks run inside `lake build` itself, as default targets of `lean/lakefile.lean`, so that every build performs them and nobody can forget to run them:

| Target | Rejects |
| --- | --- |
| `checkNoSorry` | `sorry` and `admit` anywhere in a source under `MkLib` |
| `checkVerificationImports` | an import of the verification examples by a formal node |
| `checkNoMetaLanguage` | the types and tactics of Lean's own metalanguage, such as `Nat`, `List`, or `omega`, and any use of Lean's choice operator that picks one of several candidates |

The remaining checks need the compiled environment or the history of the repository, and the trust audit runs them before a commit: it confirms that every declaration depends only on the axioms listed in `lean/trusted-axioms.txt`, that no banned construct occurs, that every module replays through the kernel in a fresh environment, that every declaration uses the logic and nothing else, that the check of the logic rejects a set of known leaks, and that no guarded file has changed without the human's review.

## Running the checks

The checks need `git`, `bash`, Python 3.7 or later with its standard library only, and [elan](https://github.com/leanprover/elan), which installs the Lean toolchain named in `lean/lean-toolchain` on the first build. The Lean project has no external package, so the first build fetches nothing else. The vault sits inside a larger repository; clone it with `git clone --recursive`, or run `git submodule update --init` afterwards, to obtain the source of the LaTeX macro plugin as well, although the checks themselves do not need it. From the vault directory:

```bash
cd lean && lake build && cd ..
bash .agents/skills/trust-audit/scripts/trust-audit.sh
python3 .agents/skills/library-check/scripts/check.py
```

The first command builds the library together with the three targets above. The second runs the trust audit; on a clean checkout every section passes, while a working tree in which a guarded file has changed fails section 7 until the human has read the change. The third checks the notes, the review files, and the links between notes and modules in both directions.

## Why the metalanguage is excluded

The principle is that Lean supplies the background logic of the opening node, classical first-order logic with identity and the reading of an axiom schema, and nothing else. Every other object is built inside MK. Two leaks of Lean's own mathematics have been found and closed, and both pass through the same gap.

The axiom schema of class comprehension, as its wiki-node states it, provides a class for every formula of the language of set theory, and a formula is a finite string whose variables range over classes. Lean cannot quantify over the formulas of an object language without building that language first, so the Lean axiom takes the formula as a function `(Fin (n + 1) → Class) → Prop`. That type admits every Lean proposition about classes, not only those that a formula of MK expresses.

The difference matters as soon as a proposition speaks of an object that MK does not have. The earlier proof of the Schröder–Bernstein theorem built classes \(A_0, A_1, \ldots\) as a function `Nat → Class` and applied comprehension to the proposition `∃ n : Nat, x ∈ A n`. The natural numbers in that proposition are those of Lean, and the sequence is a function of Lean; neither is a class, and no formula of MK quantifies over them. The build and the trust audit both passed, yet the module proved its theorem in a theory larger than the one the notes describe. The theorem happens to be provable in MK, but the build gave no evidence of that.

The rule in `.agents/rules/lean-workflow.md`, statement style 7, therefore requires every definition, statement, and proof to quantify over `Class` only. The proof of the Schröder–Bernstein theorem now takes the least class that contains \(X \setminus \Ran(g)\) and is closed under \(C \mapsto g[f[C]]\), which comprehension provides through a quantifier over classes. A proof that genuinely needs natural numbers will use those defined in the theory, after the node that defines them.

The second leak is Lean's choice operator. `Classical.choose` is harmless when it names a class that exists uniquely, because such a definite description can be eliminated from any formula; the library uses it in that way for the witness of class comprehension, which extensionality makes unique, and for the value of a function. The earlier proof of the replacement theorem used it otherwise. For each set \(v\) it picked one preimage of a value \(I(v)\) under \(F\), and it then applied comprehension to the picks, which is a global choice taken from Lean. Limitation of size does yield global choice inside MK, but only by way of the ordinals, which the library has not yet reached, so the build again gave no evidence that the proof stays inside MK. The proof now takes the whole fibre of each value in place of one member of it. The fibres give an injection of the universal class into the power class of the domain, and limitation of size and the axiom of power set exclude such an injection. The subset theorem, which the old proof derived from replacement, now follows from limitation of size directly and precedes it.

The target `checkNoMetaLanguage` enforces both rules by reading the text, comments included, as `checkNoSorry` does. It accepts `Classical.choose` only when its argument is the schema of class comprehension or the existence of a value of a function. Two lines are exempt from the search for types, because the theory cannot be stated without them: `axiom Class : Type` in `MkLib/Primitives.lean`, which introduces the sort of classes, and the arity `{n : Nat}` of the schema of class comprehension, which stands for the metalinguistic "for each \(n\)" of a schema. The type `Fin` is not searched, since the encoding of the schema uses it in every definition by comprehension; a `Fin` that indexes a family of classes outside that encoding is left to the reading of the module.

A search of the text gives early notice but cannot decide. A name it does not list passes it: `Classical.axiomOfChoice` and `Classical.skolem` turn \(\forall x\, \exists y\, R(x, y)\) into a Lean function \(f\) with \(R(x, f(x))\) for every \(x\), and a class formed from \(f\) by comprehension is again a global choice taken from Lean. A proposition that quantifies over `Class → Prop` quantifies over predicates of classes, which no formula of MK does, and no name reveals it. The trust audit therefore reads the elaborated terms of every declaration, through the check `LogicOnly` of `TrustAudit.lean`, which `.agents/rules/lean-trusted-base.md` § The logic only describes. It admits a parameter, a quantifier, or a value type only when it ranges over classes, propositions, or the encoding of the schema; a parameter may in addition be a formula or a term, in which case the declaration is a schema. It admits an `∃` only over classes and propositions, a data constant of Lean only from a short list, and `Classical.choose` only on the two witnesses above. Since it reads terms, a renaming or a notation does not hide a use from it. Each of the leaks described in this section, and each of the evasions just named, is written out in the test module `.agents/skills/trust-audit/tests/LogicOnlySelfTest.lean`, beside the patterns the library legitimately uses. Section 8 of the audit fails unless the check rejects exactly the former and accepts the latter, so a check weakened by a later edit, or one that rejects nothing, does not pass unnoticed. The library as it stands passes.

## Why some files are guarded

A check is only as trustworthy as the file that defines it. If the agent that drafts a proof could also edit the lakefile, the axiom whitelist, or the audit, a failing check could be loosened instead of satisfied, and the build would again say nothing. For that reason `lean/lakefile.lean`, `lean/lean-toolchain`, `lean/lake-manifest.json`, `lean/trusted-axioms.txt`, `.agents/skills/trust-audit/`, and `.agents/rules/lean-trusted-base.md` are guarded. An agent may prepare a change to them only at the human's request. The trust audit then fails until the human has read the change, and only the human reruns it with `--allow-guard-diff` or commits the change.

## What no check establishes

No machine check decides that a Lean statement means what its wiki-node says. The audit lists the changes that can alter the meaning of a statement without touching a proof, such as new notation, instances, and edits to the primitives and the axioms, and the human reads them. The review files record the human's progress through the book, and a node is published only after that reading.
