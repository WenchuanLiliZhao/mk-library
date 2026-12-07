/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/y6II74Kzya1S2XJnF10f6

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.MemImpliesIsElement
import MkLib.SetTheory.Axioms.Foundation
import MkLib.SetTheory.Axioms.SchemaOfClassComprehension
import MkLib.SetTheory.Definitions.Ordinals.OrdinalNumber
import MkLib.SetTheory.Theorems.ClassOfOrdinalsIsTransitive
import MkLib.SetTheory.Theorems.CorollaryProperRestrictionOrderIsomorphism
import MkLib.SetTheory.Theorems.OrdinalMembershipHelpers
import MkLib.SetTheory.Theorems.OrdinalsAreComparable
import MkLib.SetTheory.Theorems.SubsetOfElement

namespace MkLib

private def ordinalMembersFormula (S α : Class) (v : Fin 1 → Class) : Prop :=
  v 0 ∈ α ∧ v 0 ∈ S

private theorem ordinalMembersFormula_iff (S α x : Class) :
    ordinalMembersFormula S α (Fin.cases x Fin.elim0) ↔ x ∈ α ∧ x ∈ S := by
  simp [ordinalMembersFormula]

private noncomputable def ordinalMembers (S α : Class) : Class :=
  Classical.choose (schemaOfClassComprehension (n := 0) (ordinalMembersFormula S α) Fin.elim0)

private theorem mem_ordinalMembers_iff (S α x : Class) :
    x ∈ ordinalMembers S α ↔ ordinalMembersFormula S α (Fin.cases x Fin.elim0) ∧ IsElement x :=
  Classical.choose_spec (schemaOfClassComprehension (n := 0) (ordinalMembersFormula S α) Fin.elim0) x

private theorem mem_ordinalMembers_iff' (S α : Class) {x : Class} (hxα : x ∈ α) :
    x ∈ ordinalMembers S α ↔ x ∈ S := by
  rw [mem_ordinalMembers_iff, ordinalMembersFormula_iff]
  refine Iff.intro (fun h => ?_) (fun hxS => ?_)
  · exact h.1.2
  · exact ⟨⟨hxα, hxS⟩, mem_implies_isElement x α hxα⟩

private theorem ordinalMembers_subset (S α : Class) : ordinalMembers S α ⊆ α :=
  fun x hx => (mem_ordinalMembers_iff S α x).mp hx |>.1.1

private theorem mem_of_not_minimal {α β : Class} (hα : IsOrdinal α) (hβ : IsOrdinal β)
    (hnot : ¬(α ∈ β ∨ α = β)) : β ∈ α := by
  rcases ordinals_are_comparable α hα β hβ with h | h | h
  · exact absurd (Or.inl h) hnot
  · exact absurd (Or.inr h) hnot
  · exact h

theorem ordinals_class_wellFounded {S : Class} (hS : S ⊆ ordinals) (hne : ∃ α, α ∈ S) :
    ∃ α, α ∈ S ∧ ∀ ⦃β⦄ (_ : β ∈ S), α ∈ β ∨ α = β := by
  obtain ⟨α, hαS⟩ := hne
  have hαOrd : IsOrdinal α := (mem_ordinals_iff' α).mp (hS α hαS)
  by_cases hMin : ∀ β ∈ S, α ∈ β ∨ α = β
  · exact ⟨α, hαS, hMin⟩
  · rcases Classical.not_forall.mp hMin with ⟨β, hβneg⟩
    rcases Classical.not_imp.mp hβneg with ⟨hβS, hnot⟩
    have hβOrd : IsOrdinal β := (mem_ordinals_iff' β).mp (hS β hβS)
    have hβα : β ∈ α := mem_of_not_minimal hαOrd hβOrd hnot
    have hSαsub : ordinalMembers S α ⊆ α := ordinalMembers_subset S α
    have hneSα : ∃ x, x ∈ ordinalMembers S α :=
      ⟨β, (mem_ordinalMembers_iff' S α (hxα := hβα)).mpr hβS⟩
    rcases hαOrd.2.2.2.2 with ⟨_, hminα⟩
    obtain ⟨γ, hγ_mem, hminγ⟩ := hminα hSαsub hneSα
    have hγS : γ ∈ S := (mem_ordinalMembers_iff' S α (hxα := hSαsub γ hγ_mem)).mp hγ_mem
    have hγOrd : IsOrdinal γ := (mem_ordinals_iff' γ).mp (hS γ hγS)
    refine ⟨γ, hγS, fun β hβ => ?_⟩
    have hβOrd : IsOrdinal β := (mem_ordinals_iff' β).mp (hS β hβ)
    rcases ordinals_are_comparable γ hγOrd β hβOrd with hγβ | heq | hβγ
    · exact Or.inl hγβ
    · exact Or.inr heq
    · have hβα : β ∈ α := hαOrd.2.1 γ (hSαsub γ hγ_mem) β hβγ
      have hβ_mem : β ∈ ordinalMembers S α := (mem_ordinalMembers_iff' S α hβα).mpr hβ
      rcases hminγ (y := β) hβ_mem with hγβ' | heq'
      · exact Or.inl ((mem_membershipRelationOn_iff' α (hSαsub γ hγ_mem) hβα).mp hγβ')
      · exact Or.inr heq'

end MkLib
