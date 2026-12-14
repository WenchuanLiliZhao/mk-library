/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/w28Iu8juruOSb2kFzWsPe

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Classes.EmptyClass
import MkLib.SetTheory.Axioms.SchemaOfClassComprehension
import MkLib.SetTheory.Definitions.Ordinals.OrdinalNumber
import MkLib.SetTheory.Definitions.Ordinals.SuccessorAndLimitOrdinal
import MkLib.SetTheory.Definitions.Recursion.SuccessorFunction
import MkLib.SetTheory.Theorems.ClassOfOrdinalsIsTransitive
import MkLib.SetTheory.Theorems.NoOrdinalContainsItself
import MkLib.SetTheory.Theorems.OrdinalMembershipHelpers
import MkLib.SetTheory.Theorems.OrdinalsClassWellFounded

namespace MkLib

def counterExampleOrdinalFormula (P : Class → Prop) (v : Fin 1 → Class) : Prop :=
  v 0 ∈ ordinals ∧ ¬P (v 0)

theorem counterExampleOrdinalFormula_iff (P : Class → Prop) (α : Class) :
    counterExampleOrdinalFormula P (Fin.cases α Fin.elim0) ↔ α ∈ ordinals ∧ ¬P α := by
  simp [counterExampleOrdinalFormula]

noncomputable def counterExampleOrdinals (P : Class → Prop) : Class :=
  Classical.choose
    (schemaOfClassComprehension (n := 0) (counterExampleOrdinalFormula P) Fin.elim0)

theorem mem_counterExampleOrdinals_iff (P : Class → Prop) (α : Class) :
    α ∈ counterExampleOrdinals P ↔
      counterExampleOrdinalFormula P (Fin.cases α Fin.elim0) ∧ IsElement α :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0) (counterExampleOrdinalFormula P) Fin.elim0) α

theorem mem_counterExampleOrdinals_iff' (P : Class → Prop) (α : Class) :
    α ∈ counterExampleOrdinals P ↔ α ∈ ordinals ∧ ¬P α := by
  rw [mem_counterExampleOrdinals_iff, counterExampleOrdinalFormula_iff]
  refine Iff.intro (fun ⟨⟨hOrd, hP⟩, _⟩ => ⟨hOrd, hP⟩) (fun ⟨hOrd, hP⟩ => ?_)
  exact ⟨⟨hOrd, hP⟩, (mem_ordinals_iff' α).mp hOrd |>.1⟩

theorem counterExampleOrdinals_subset_ordinals (P : Class → Prop) :
    counterExampleOrdinals P ⊆ ordinals := fun α hα =>
  (mem_counterExampleOrdinals_iff' P α).mp hα |>.1

private theorem ordinal_succ_or_limit {α : Class} (hα : α ∈ ordinals) (hne : α ≠ ∅) :
    IsSuccessorOrdinal α ∨ IsLimitOrdinal α := by
  by_cases h : IsSuccessorOrdinal α
  · exact Or.inl h
  · exact Or.inr ⟨hα, hne, h⟩

private theorem mem_of_isSuccessorOrdinal {α : Class} (h : IsSuccessorOrdinal α) :
    ∃ β, β ∈ α ∧ ∃ (hβ : IsElement β), succMk β hβ = α := by
  rcases h with ⟨β, _, hβ, hsuccEq⟩
  have hβα : β ∈ α := by
    rw [← hsuccEq]
    exact (mem_succMk_iff β β hβ).mpr (Or.inr rfl)
  exact ⟨β, hβα, hβ, hsuccEq⟩

theorem transfinite_induction {P : Class → Prop}
    (hempty : P ∅)
    (hsucc : ∀ β (hβ : β ∈ ordinals), P β → P (succMk β (mem_implies_isElement β ordinals hβ)))
    (hlimit : ∀ α, IsLimitOrdinal α → (∀ β (_ : β ∈ α), P β) → P α) :
    ∀ α, α ∈ ordinals → P α := by
  intro α hα
  refine Classical.byContradiction fun hnot => ?_
  have hne : ∃ x, x ∈ counterExampleOrdinals P :=
    ⟨α, (mem_counterExampleOrdinals_iff' P α).mpr ⟨hα, hnot⟩⟩
  obtain ⟨γ, hγCE, hmin⟩ :=
    ordinals_class_wellFounded (counterExampleOrdinals_subset_ordinals P) hne
  have hγOrd : IsOrdinal γ :=
    (mem_ordinals_iff' γ).mp ((mem_counterExampleOrdinals_iff' P γ).mp hγCE |>.1)
  have hγnot : ¬P γ := (mem_counterExampleOrdinals_iff' P γ).mp hγCE |>.2
  have hγne : γ ≠ ∅ := fun heq => hγnot (heq ▸ hempty)
  rcases ordinal_succ_or_limit ((mem_counterExampleOrdinals_iff' P γ).mp hγCE |>.1) hγne with
    hSucc | hLimit
  · rcases mem_of_isSuccessorOrdinal hSucc with ⟨β, hβγ, hβ, hsuccEq⟩
    have hβOrd : IsOrdinal β :=
      (mem_ordinals_iff' β).mp (ordinals_isTransitiveClass γ ((mem_ordinals_iff' γ).mpr hγOrd) β hβγ)
    have hPβ : P β := by
      refine Classical.byContradiction fun hnotβ => ?_
      rcases hmin ((mem_counterExampleOrdinals_iff' P β).mpr
        ⟨(mem_ordinals_iff' β).mpr hβOrd, hnotβ⟩) with hγβ | heq
      · exact not_mem_of_mem_isOrdinal hγOrd hβγ hγβ
      · exact not_mem_self_of_isOrdinal hγOrd (heq ▸ hβγ)
    have hPγ : P γ := by
      rw [← hsuccEq]
      exact hsucc β ((mem_ordinals_iff' β).mpr hβOrd) hPβ
    exact hγnot hPγ
  · have hPβ : ∀ β (hβ : β ∈ γ), P β := by
      intro β hβ
      refine Classical.byContradiction fun hnotβ => ?_
      have hβOrd : IsOrdinal β :=
        (mem_ordinals_iff' β).mp (ordinals_isTransitiveClass γ ((mem_ordinals_iff' γ).mpr hγOrd) β hβ)
      rcases hmin ((mem_counterExampleOrdinals_iff' P β).mpr
        ⟨(mem_ordinals_iff' β).mpr hβOrd, hnotβ⟩) with hγβ | heq
      · exact not_mem_of_mem_isOrdinal hγOrd hβ hγβ
      · exact not_mem_self_of_isOrdinal hγOrd (heq ▸ hβ)
    exact hγnot (hlimit γ hLimit hPβ)

end MkLib
