/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/Q18-r053hW2qa3lXSa-IW

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Axioms.SchemaOfClassComprehension
import MkLib.SetTheory.Definitions.Ordinals.OrdinalNumber
import MkLib.SetTheory.Definitions.Ordinals.SuccessorAndLimitOrdinal

namespace MkLib

/--
  An ordinal $\alpha$ is finite iff $\alpha$ and every element of $\alpha$ are not limit ordinals.
-/
def IsFiniteOrdinal (α : Class) : Prop :=
  α ∈ ordinals ∧ ¬IsLimitOrdinal α ∧ ∀ β, β ∈ α → ¬IsLimitOrdinal β

def finiteOrdinalClassFormula (v : Fin 1 → Class) : Prop :=
  let α := v 0
  α ∈ ordinals ∧ ¬IsLimitOrdinal α ∧ ∀ β, β ∈ α → ¬IsLimitOrdinal β

theorem finiteOrdinalClassFormula_iff (α : Class) :
    finiteOrdinalClassFormula (Fin.cases α Fin.elim0) ↔ IsFiniteOrdinal α := by
  simp [finiteOrdinalClassFormula, IsFiniteOrdinal]

/--
  $\omega := \class{\alpha \in \ordinals : \alpha \text{ is finite}}$.
-/
noncomputable def omega : Class :=
  Classical.choose
    (schemaOfClassComprehension (n := 0) finiteOrdinalClassFormula Fin.elim0)

theorem mem_omega_iff (α : Class) :
    α ∈ omega ↔ finiteOrdinalClassFormula (Fin.cases α Fin.elim0) ∧ IsElement α :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0) finiteOrdinalClassFormula Fin.elim0) α

theorem mem_omega_iff' (α : Class) :
    α ∈ omega ↔ IsFiniteOrdinal α := by
  rw [mem_omega_iff, finiteOrdinalClassFormula_iff]
  constructor
  · intro ⟨⟨hOrd, hnotLim, hnotLimMem⟩, hElem⟩
    exact ⟨hOrd, hnotLim, hnotLimMem⟩
  · intro ⟨hOrd, hnotLim, hnotLimMem⟩
    exact ⟨⟨hOrd, hnotLim, hnotLimMem⟩, (mem_ordinals_iff' α).mp hOrd |>.1⟩

theorem mem_omega_iff'' (α : Class) :
    α ∈ omega ↔
      α ∈ ordinals ∧ ¬IsLimitOrdinal α ∧ ∀ β, β ∈ α → ¬IsLimitOrdinal β := by
  rw [mem_omega_iff', IsFiniteOrdinal]

end MkLib

notation "ω" => MkLib.omega
