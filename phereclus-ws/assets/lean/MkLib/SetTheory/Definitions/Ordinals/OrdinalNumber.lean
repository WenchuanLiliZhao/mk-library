/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/vJp12brIF8fKhG_rqHmmS

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Orderings.TransitiveClass
import MkLib.SetTheory.Definitions.Orderings.WellOrderedByMembership
import MkLib.SetTheory.Axioms.SchemaOfClassComprehension

namespace MkLib

abbrev IsOrdinal (α : Class) : Prop :=
  IsElement α ∧ IsTransitiveClass α ∧ IsWellOrderedByMembershipOn α

def ordinalClassFormula (v : Fin 1 → Class) : Prop :=
  IsOrdinal (v 0)

noncomputable def ordinals : Class :=
  Classical.choose (schemaOfClassComprehension (n := 0) ordinalClassFormula Fin.elim0)

theorem mem_ordinals_iff (α : Class) :
    α ∈ ordinals ↔ IsOrdinal α ∧ IsElement α := by
  simpa [ordinals, ordinalClassFormula] using
    Classical.choose_spec (schemaOfClassComprehension (n := 0) ordinalClassFormula Fin.elim0) α

theorem mem_ordinals_iff' (α : Class) :
    α ∈ ordinals ↔ IsOrdinal α := by
  rw [mem_ordinals_iff]
  constructor
  · intro ⟨h, _⟩
    exact h
  · intro h
    exact ⟨h, h.1⟩

end MkLib

notation "Ord" => MkLib.ordinals
