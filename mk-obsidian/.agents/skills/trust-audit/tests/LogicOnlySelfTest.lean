/-
  Self-test of the check `LogicOnly` of `TrustAudit.lean`, run as section 8 of `trust-audit.sh`.

  The audit compiles this file outside the library as the module `AuditSelfTest` and scans it
  as a library module. The comment line before each declaration states the verdict the check must reach:
  `-- reject` requires at least one violation reported for the declaration, and `-- accept`
  requires none. The rejected declarations are the leaks and evasions of
  `.agents/rules/lean-trusted-base.md` § The logic only; the accepted ones are the patterns
  the library uses.
-/
import MkLib

namespace MkLib

-- reject
theorem selfTestAxiomOfChoice (R : Class → Class → Prop) (h : ∀ x, ∃ y, R x y) : True := by
  obtain ⟨_, _⟩ := Classical.axiomOfChoice h
  trivial

-- reject
theorem selfTestSkolem (R : Class → Class → Prop) (h : ∀ x, ∃ y, R x y) : True := by
  obtain ⟨_, _⟩ := Classical.skolem.mp h
  trivial

-- reject
noncomputable def selfTestStrongIndefinite : Class :=
  (Classical.strongIndefiniteDescription (fun x : Class => x = x) ⟨emptyClass⟩).1

-- reject
noncomputable def selfTestHigherOrderClass : Class :=
  Classical.choose
    (schemaOfClassComprehension (n := 0) (fun v => ∀ P : Class → Prop, P (v 0)) Fin.elim0)

-- reject
theorem selfTestHigherOrderHypothesis (X : Class) (_h : ∀ P : Class → Prop, P X) : X = X := rfl

-- reject
theorem selfTestProduct (p : Class × Class) : p.1 = p.1 := rfl

-- reject
noncomputable def selfTestNatParameter (_n : Nat) : Class := emptyClass

-- reject
def selfTestNatValue (_X : Class) : Nat := 3

-- reject
def selfTestNatRecursion (f : Class → Class) (x : Class) : Class := Nat.repeat f 3 x

-- reject
noncomputable def selfTestPick (X : Class) (h : ∃ x, x ∈ X) : Class := Classical.choose h

-- reject
noncomputable def selfTestChoice : Class := Classical.choice ⟨emptyClass⟩

-- reject
noncomputable def selfTestEpsilon (X : Class) : Class :=
  @Classical.epsilon Class ⟨emptyClass⟩ (· ∈ X)

-- reject
theorem Nat.selfTestDisguised (R : Class → Class → Prop) (h : ∀ x, ∃ y, R x y) : True := by
  obtain ⟨_, _⟩ := Classical.axiomOfChoice h
  trivial

-- accept
theorem selfTestSchemaParameter (φ : Class → Prop) (X : Class) (h : φ X) : φ X := h

-- accept
noncomputable def selfTestComprehension (X : Class) : Class :=
  Classical.choose
    (schemaOfClassComprehension (n := 1) (fun v => v 0 ∈ v 1) (Fin.cases X Fin.elim0))

-- accept
theorem selfTestExistsProof (x : Class) (h : IsElement x) : ∃ _ : IsElement x, True :=
  ⟨h, trivial⟩

-- accept
theorem selfTestObtain (X : Class) (h : ∃ x, x ∈ X) : ∃ x, x ∈ X := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, hx⟩

-- accept
theorem selfTestByCases (p : Prop) (X : Class) : X = X ∨ p := by
  by_cases h : p
  · exact Or.inr h
  · exact Or.inl rfl

end MkLib
