/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/w-lB1Vt2T_uTFqOaoRagO

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Classes.EmptyClass
import MkLib.SetTheory.Definitions.Ordinals.OrdinalNumber
import MkLib.SetTheory.Definitions.Recursion.SuccessorFunction

namespace MkLib

def IsSuccessorOrdinal (α : Class) : Prop :=
  ∃ β, β ∈ ordinals ∧ ∃ (hβ : IsElement β), succMk β hβ = α

def IsLimitOrdinal (α : Class) : Prop :=
  α ∈ ordinals ∧ α ≠ ∅ ∧ ¬IsSuccessorOrdinal α

end MkLib
