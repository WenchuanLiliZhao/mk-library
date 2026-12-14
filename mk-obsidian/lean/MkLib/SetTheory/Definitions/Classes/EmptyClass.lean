/-
  mklib:link node=wiki-nodes/set-theory/empty-class.md
-/

import MkLib.SetTheory.Axioms.Extensionality
import MkLib.SetTheory.Axioms.SchemaOfClassComprehension

namespace MkLib

abbrev ClassHasNoMembers (X : Class) : Prop :=
  ∀ x, x ∉ X

def emptyClassFormula (v : Fin 1 → Class) : Prop :=
  v 0 ≠ v 0

theorem emptyClassFormula_iff (x : Class) :
    emptyClassFormula (Fin.cases x Fin.elim0) ↔ x ≠ x := by
  simp [emptyClassFormula]

/--
  The empty class: the comprehension class for $\phi(x) := x \ne x$ with $n = 0$.

  Matches $\emptyset := \class{x : x \ne x}$ in its theory-node.
-/
noncomputable def emptyClass : Class :=
  Classical.choose (schemaOfClassComprehension (n := 0) emptyClassFormula Fin.elim0)

theorem mem_emptyClass_iff (x : Class) :
    x ∈ emptyClass ↔ emptyClassFormula (Fin.cases x Fin.elim0) ∧ IsElement x :=
  Classical.choose_spec (schemaOfClassComprehension (n := 0) emptyClassFormula Fin.elim0) x

theorem mem_emptyClass_iff_ne (x : Class) : x ∈ emptyClass ↔ x ≠ x ∧ IsElement x := by
  simpa [emptyClassFormula_iff] using mem_emptyClass_iff x

theorem classHasNoMembers_emptyClass : ClassHasNoMembers emptyClass := by
  intro x hx
  have ⟨hne, _⟩ := (mem_emptyClass_iff x).mp hx
  exact hne rfl

theorem not_mem_emptyClass (x : Class) : x ∉ emptyClass :=
  fun h => (classHasNoMembers_emptyClass x h).elim

theorem eq_emptyClass_iff_classHasNoMembers {X : Class} :
    X = emptyClass ↔ ClassHasNoMembers X :=
  Iff.intro
    (fun h => by rw [h]; exact classHasNoMembers_emptyClass)
    (fun h => extensionality fun x =>
      Iff.intro (fun hx => (h x hx).elim) (fun hx => (not_mem_emptyClass x hx).elim))

end MkLib

notation "∅" => MkLib.emptyClass
