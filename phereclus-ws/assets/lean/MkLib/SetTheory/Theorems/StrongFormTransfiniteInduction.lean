/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/3GRW8Fnk2DU5rBb-50zDn

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Ordinals.OrdinalNumber
import MkLib.SetTheory.Theorems.ClassOfOrdinalsIsTransitive
import MkLib.SetTheory.Theorems.NoOrdinalContainsItself
import MkLib.SetTheory.Theorems.OrdinalMembershipHelpers
import MkLib.SetTheory.Theorems.OrdinalsClassWellFounded
import MkLib.SetTheory.Theorems.TransfiniteInduction

namespace MkLib

theorem strong_form_transfinite_induction {P : Class → Prop}
    (h : ∀ α (_ : α ∈ ordinals), (∀ β (_ : β ∈ α), P β) → P α) :
    ∀ α, α ∈ ordinals → P α := by
  intro α hα
  refine Classical.byContradiction fun hnot => ?_
  have hne : ∃ x, x ∈ counterExampleOrdinals P :=
    ⟨α, (mem_counterExampleOrdinals_iff' P α).mpr ⟨hα, hnot⟩⟩
  obtain ⟨γ, hγCE, hmin⟩ :=
    ordinals_class_wellFounded (counterExampleOrdinals_subset_ordinals P) hne
  have hγOrd : IsOrdinal γ :=
    (mem_ordinals_iff' γ).mp ((mem_counterExampleOrdinals_iff' P γ).mp hγCE |>.1)
  have hPβ : ∀ β (hβ : β ∈ γ), P β := by
    intro β hβγ
    refine Classical.byContradiction fun hPβ => ?_
    rcases hmin ((mem_counterExampleOrdinals_iff' P β).mpr
      ⟨ordinals_isTransitiveClass γ ((mem_ordinals_iff' γ).mpr hγOrd) β hβγ, hPβ⟩) with hγβ | heq
    · exact not_mem_of_mem_isOrdinal hγOrd hβγ hγβ
    · exact not_mem_self_of_isOrdinal hγOrd (heq ▸ hβγ)
  exact (mem_counterExampleOrdinals_iff' P γ).mp hγCE |>.2
    (h γ ((mem_ordinals_iff' γ).mpr hγOrd) hPβ)

end MkLib
