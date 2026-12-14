/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/7GxHC8tAURR4wbE7RCY_S

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.MemImpliesIsElement
import MkLib.SetTheory.Axioms.Foundation
import MkLib.SetTheory.Definitions.Ordinals.OrdinalNumber
import MkLib.SetTheory.Theorems.ClassOfOrdinalsIsTransitive
import MkLib.SetTheory.Theorems.CorollaryProperRestrictionOrderIsomorphism
import MkLib.SetTheory.Theorems.NoOrdinalContainsItself
import MkLib.SetTheory.Theorems.OrdinalMembershipHelpers

namespace MkLib

theorem mem_of_proper_subset_isOrdinal {α β : Class} (hα : IsOrdinal α) (hβ : IsOrdinal β)
    (hβsub : β ⊆ α) (hproper : ∃ x, x ∈ α ∧ x ∉ β) : β ∈ α := by
  have h := @epsilon_induction
    (fun z =>
      IsOrdinal z → ∀ β, IsOrdinal β → β ⊆ z → (∃ x, x ∈ z ∧ x ∉ β) → β ∈ z)
    (by
      intro z hz ih zOrd β hβOrd hβsub hproper
      rcases hproper with ⟨x₀, hx₀z, hx₀β⟩
      have hYsub : z \ β ⊆ z := fun x hx => (mem_sdiff_iff' z β x).mp hx |>.1
      have hneY : ∃ x, x ∈ z \ β := ⟨x₀, (mem_sdiff_iff' z β x₀).mpr ⟨hx₀z, hx₀β⟩⟩
      rcases zOrd.2.2.2.2 with ⟨_, hminz⟩
      obtain ⟨m, hmY, hmin⟩ := hminz hYsub hneY
      have hmz : m ∈ z := (mem_sdiff_iff' z β m).mp hmY |>.1
      have hmβ : m ∉ β := (mem_sdiff_iff' z β m).mp hmY |>.2
      have hβm : β ⊆ m := by
        intro y hyβ
        have hyz := hβsub y hyβ
        rcases mem_or_eq_or_mem_of_isStrictTotalOrderingOn zOrd.2.2.2.1 hyz hmz with hYm | hYeq | hMY
        · exact hYm
        · subst hYeq
          exact absurd hyβ hmβ
        · exact absurd (hβOrd.2.1 y hyβ m hMY) hmβ
      by_cases heq : β = m
      · exact heq ▸ hmz
      · have hproper_m : ∃ x, x ∈ m ∧ x ∉ β :=
          exists_mem_sdiff_of_ssubset ⟨hβm, heq⟩
        have hmOrd : IsOrdinal m :=
          (mem_ordinals_iff' m).mp (ordinals_isTransitiveClass z ((mem_ordinals_iff' z).mpr zOrd) m hmz)
        have hβm' := ih m hmz hmOrd β hβOrd hβm hproper_m
        exact zOrd.2.1 m hmz β hβm')
    α hα.1
  exact h hα β hβ hβsub hproper

theorem ordinals_are_comparable (α : Class) (hα : IsOrdinal α) (β : Class) (hβ : IsOrdinal β) :
    α ∈ β ∨ α = β ∨ β ∈ α := by
  have h := @epsilon_induction
    (fun z => IsOrdinal z → ∀ β, IsOrdinal β → z ∈ β ∨ z = β ∨ β ∈ z)
    (by
      intro z hz ih zOrd β hβOrd
      by_cases hzβ : z ⊆ β
      · rcases Classical.em (z = β) with heq | hne
        · exact Or.inr (Or.inl heq)
        · exact Or.inl (@mem_of_proper_subset_isOrdinal β z hβOrd zOrd hzβ
            (exists_mem_sdiff_of_ssubset ⟨hzβ, hne⟩))
      · rcases Classical.not_forall.mp (show ¬∀ x, x ∈ z → x ∈ β from hzβ) with ⟨x, hx⟩
        rcases Classical.not_imp.mp hx with ⟨xz, xzβ⟩
        have hxOrd : IsOrdinal x :=
          (mem_ordinals_iff' x).mp
            (ordinals_isTransitiveClass z ((mem_ordinals_iff' z).mpr zOrd) x xz)
        rcases ih x xz hxOrd β hβOrd with h | h | h
        · exact absurd h xzβ
        · subst h
          exact Or.inr (Or.inr xz)
        · exact Or.inr (Or.inr (zOrd.2.1 x xz β h)))
    α hα.1
  exact h hα β hβ

theorem ordinals_totally_ordered_by_membership {α β : Class}
    (hα : IsOrdinal α) (hβ : IsOrdinal β) :
    (α ∈ β ∨ α = β ∨ β ∈ α) ∧
    (α ∈ β → α ≠ β) ∧
    (α ∈ β → β ∉ α) ∧
    (α = β → β ∉ α) := by
  have hex := ordinals_are_comparable α hα β hβ
  constructor
  · rcases hex with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  constructor
  · intro hαβ heq
    subst heq
    exact not_mem_self_of_isOrdinal hβ hαβ
  constructor
  · intro hαβ hβα
    exact absurd hαβ (not_mem_of_mem_isOrdinal hα hβα)
  · intro heq hβα
    subst heq
    exact not_mem_self_of_isOrdinal hα hβα

end MkLib
