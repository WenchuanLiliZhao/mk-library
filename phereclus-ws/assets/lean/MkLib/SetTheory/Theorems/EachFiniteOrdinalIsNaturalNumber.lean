/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/qcF_ZraF7kJ57rSP0QgeR

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Classes.EmptyClass
import MkLib.SetTheory.Definitions.Ordinals.FiniteOrdinal
import MkLib.SetTheory.Definitions.Numbers.NaturalNumber
import MkLib.SetTheory.Definitions.Ordinals.OrdinalNumber
import MkLib.SetTheory.Definitions.Ordinals.SuccessorAndLimitOrdinal
import MkLib.SetTheory.Definitions.Recursion.SuccessorFunction
import MkLib.SetTheory.Theorems.ClassOfOrdinalsIsTransitive
import MkLib.SetTheory.Theorems.StrongFormTransfiniteInduction
import MkLib.SetTheory.Theorems.ZeroIsNotASuccessor

namespace MkLib

theorem each_finiteOrdinal_is_naturalNumber {α : Class}
    (hfin : IsFiniteOrdinal α) : α ∈ naturalNumbers := by
  let P (β : Class) : Prop := IsFiniteOrdinal β → β ∈ naturalNumbers
  have hP : ∀ α (hα : α ∈ ordinals), P α :=
    strong_form_transfinite_induction fun α hα hIH hfin' => by
      by_cases hempty : α = ∅
      · subst hempty
        exact emptyClass_mem_naturalNumbers
      · by_cases hSucc : IsSuccessorOrdinal α
        · rcases hSucc with ⟨β, hβOrd, hβel, hsuccEq⟩
          have hβα : β ∈ α := hsuccEq ▸ x_mem_succMk β hβel
          have hαTr := (mem_ordinals_iff' α).mp hα |>.2.1
          have hβfin : IsFiniteOrdinal β := by
            refine ⟨hβOrd, hfin'.2.2 β hβα, ?_⟩
            intro γ hγβ
            have hγα := hαTr β hβα γ hγβ
            exact hfin'.2.2 γ hγα
          have hβN := hIH β hβα hβfin
          exact hsuccEq ▸ succMk_mem_naturalNumbers hβN
        · exact absurd ⟨hα, hempty, hSucc⟩ hfin'.2.1
  exact hP α hfin.1 hfin

end MkLib
