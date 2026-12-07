/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/eWE74BMbofEEk7FqRjjI8

  The coverage review is stale: the statement, the linked module changed since the review.
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.CartesianProduct
import MkLib.SetTheory.Definitions.Classes.ClassUnion
import MkLib.SetTheory.Definitions.Functions.Function
import MkLib.SetTheory.Definitions.Functions.FunctionFrom
import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Definitions.PairsAndProducts.PairClass
import MkLib.SetTheory.Axioms.Extensionality
import MkLib.SetTheory.Definitions.Relations.RelationDomain
import MkLib.SetTheory.Definitions.Classes.UniversalClass
import MkLib.SetTheory.Axioms.Pairing
import MkLib.SetTheory.Axioms.SchemaOfClassComprehension
import MkLib.SetTheory.Axioms.Union
import MkLib.SetTheory.Theorems.OrderedPairIsElement

namespace MkLib

/-- $\successor(x) = x \cup \class{x}$; the value of the successor function at $x$. -/
noncomputable def succMk (x : Class) (_hx : IsElement x) : Class :=
  binaryUnion x (pairClass x x)

theorem isElement_succMk (x : Class) (hx : IsElement x) : IsElement (succMk x hx) := by
  simpa [succMk, binaryUnion] using
    isElement_classUnion (pairClass x (pairClass x x))
      (isElement_pairClass x (pairClass x x) hx (isElement_pairClass x x hx hx))

theorem mem_succMk_iff (x w : Class) (hx : IsElement x) :
    w ∈ succMk x hx ↔ w ∈ x ∨ w = x := by
  have hpx := isElement_pairClass x x hx hx
  rw [succMk, mem_binaryUnion_iff x (pairClass x x) w hx hpx]
  constructor
  · rintro (hw | hw)
    · exact Or.inl hw
    · rw [mem_pairClass_iff'] at hw
      cases hw.1 with
      | inl e => exact Or.inr e
      | inr e => exact Or.inr e
  · intro h
    cases h with
    | inl hw => exact Or.inl hw
    | inr heq =>
      right
      rw [heq]
      exact mem_pairClass_left x x hx

def successorFunctionFormula (v : Fin 1 → Class) : Prop :=
  ∃ x, ∃ (hx : IsElement x),
    ∃ (hs : IsElement (succMk x hx)), v 0 = orderedPair x (succMk x hx) hx hs

theorem successorFunctionFormula_iff (p : Class) :
    successorFunctionFormula (Fin.cases p Fin.elim0) ↔
      ∃ x, ∃ (hx : IsElement x),
        ∃ (hs : IsElement (succMk x hx)), p = orderedPair x (succMk x hx) hx hs := by
  simp [successorFunctionFormula, Fin.cases]

/--
  Graph of the successor function $\successor : \universe \to \universe$.

  Matches Definition ``successor function'' in `the theory-node`.
-/
noncomputable def successorFunction : Class :=
  Classical.choose (schemaOfClassComprehension (n := 0) successorFunctionFormula Fin.elim0)

theorem mem_successorFunction_iff (p : Class) :
    p ∈ successorFunction ↔ successorFunctionFormula (Fin.cases p Fin.elim0) ∧ IsElement p :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0) successorFunctionFormula Fin.elim0) p

theorem isFunctionFrom_successorFunction :
    IsFunctionFrom successorFunction universeClass universeClass := by
  constructor
  · intro p hp
    rcases (mem_successorFunction_iff p).mp hp with ⟨hform, _⟩
    rcases successorFunctionFormula_iff p |>.mp hform with ⟨x, hx, hs, heq⟩
    subst heq
    rw [mem_cartesianProduct_iff']
    refine ⟨x, succMk x hx, hx, hs, rfl, ?_, ?_⟩
    · exact (mem_universeClass_iff_isElement x).2 hx
    · exact (mem_universeClass_iff_isElement (succMk x hx)).2 hs
  · intro x y y' hx hy hy' hxy hxy'
    rcases (mem_successorFunction_iff (orderedPair x y hx hy)).mp hxy with ⟨hformy, _⟩
    rcases (mem_successorFunction_iff (orderedPair x y' hx hy')).mp hxy' with ⟨hformy', _⟩
    rcases successorFunctionFormula_iff (orderedPair x y hx hy) |>.mp hformy with
      ⟨x₁, hx₁, hs₁, heqy⟩
    rcases successorFunctionFormula_iff (orderedPair x y' hx hy') |>.mp hformy' with
      ⟨x₂, hx₂, hs₂, heqy'⟩
    have ⟨hxeq₁, ey⟩ := orderedPair_eq_components hx hy hx₁ hs₁ heqy
    have ⟨hxeq₂, ey'⟩ := orderedPair_eq_components hx hy' hx₂ hs₂ heqy'
    rw [ey, ey']
    have hx₁₂ : x₁ = x₂ := hxeq₁.symm.trans hxeq₂
    subst hx₁₂
    rfl
  · apply extensionality
    intro x
    rw [mem_relationDomain_iff']
    constructor
    · rintro ⟨y, hx, hy, hxy⟩
      rcases (mem_successorFunction_iff (orderedPair x y hx hy)).mp hxy with ⟨hform, _⟩
      rcases successorFunctionFormula_iff _ |>.mp hform with ⟨x', hx', _, heq⟩
      obtain ⟨rfl, _⟩ := orderedPair_eq_components hx hy hx' _ heq
      exact (mem_universeClass_iff_isElement x).2 hx
    · intro hxU
      let hx := (mem_universeClass_iff_isElement x).1 hxU
      let hs := isElement_succMk x hx
      refine ⟨succMk x hx, hx, hs, ?_⟩
      exact (mem_successorFunction_iff (orderedPair x (succMk x hx) hx hs)).mpr
        ⟨⟨x, hx, hs, rfl⟩, isElement_orderedPair x (succMk x hx) hx hs⟩

end MkLib
