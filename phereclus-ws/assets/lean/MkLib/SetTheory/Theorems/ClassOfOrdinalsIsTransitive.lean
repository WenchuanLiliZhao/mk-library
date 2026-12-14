/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/AlwlWhTQ-Db4vx-ogYUnx

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.MemImpliesIsElement
import MkLib.SetTheory.Definitions.Ordinals.OrdinalNumber
import MkLib.SetTheory.Theorems.OrdinalMembershipHelpers

namespace MkLib

private theorem asymmetry_contradiction {α ζ η : Class} (hα : IsOrdinal α) (hζα : ζ ∈ α) (hηα : η ∈ α)
    (hζη : ζ ∈ η) (hηζ : η ∈ ζ) : False :=
  absurd ((mem_membershipRelationOn_iff' α hηα hζα).mpr hηζ)
    (hα.2.2.1.2.1 hζα hηα ((mem_membershipRelationOn_iff' α hζα hηα).mpr hζη))

theorem ordinals_isTransitiveClass : IsTransitiveClass ordinals := by
  intro α hα β hβ
  rw [mem_ordinals_iff'] at hα
  have hβα : β ∈ α := hβ
  have hαTr : IsTransitiveClass α := hα.2.1
  have hβSubα : β ⊆ α := subset_of_mem_isTransitiveClass hβα hαTr
  have hβElem : IsElement β := mem_implies_isElement β α hβα
  rw [mem_ordinals_iff']
  refine ⟨hβElem, ?_, ?_⟩
  · intro η hη ζ hζ
    have hηα : η ∈ α := hβSubα η hη
    have hζα : ζ ∈ α := hαTr η hηα ζ hζ
    rcases mem_or_eq_or_mem_of_isStrictTotalOrderingOn hα.2.2.2.1 hζα hηα with
      hζη' | hζη_eq | hηζ
    · rcases mem_or_eq_or_mem_of_isStrictTotalOrderingOn hα.2.2.2.1 hζα hβα with
        hζβ | hζβ_eq | hβζ
      · exact hζβ
      · subst hζβ_eq
        exact False.elim (asymmetry_contradiction hα hβα hηα hζη' hη)
      · exact mem_trans_of_isOrdinal hα hζα hηα hβα hζη' hη
    · subst hζη_eq
      exact hη
    · exact False.elim (asymmetry_contradiction hα hζα hηα hζ hηζ)
  · exact isWellOrderedByMembershipOn_of_subset hβSubα hα.2.2

end MkLib
