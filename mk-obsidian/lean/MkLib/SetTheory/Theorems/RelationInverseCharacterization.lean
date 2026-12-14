/-
  mklib:link node=wiki-nodes/set-theory/inverse-relation-characterization.md
-/

import MkLib.SetTheory.Definitions.Relations.RelationInverse
import MkLib.SetTheory.Theorems.OrderedPairCharacterization

namespace MkLib

/-- Membership in an inverse relation, stated directly on ordered pairs: `⟨a,b⟩ ∈ R⁻¹` iff
    `⟨b,a⟩ ∈ R`. This is the form used when reasoning about `IsFunction (relationInverse R X Y hR)`. -/
theorem mem_relationInverse_iff'' (R X Y : Class) (hR : IsRelationFrom R X Y)
    {a b : Class} (ha : IsElement a) (hb : IsElement b) :
    orderedPair a b ha hb ∈ relationInverse R X Y hR ↔ orderedPair b a hb ha ∈ R := by
  rw [mem_relationInverse_iff']
  constructor
  · rintro ⟨x, y, hx, hy, heq, hxy⟩
    obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff ha hb hy hx).mp heq
    exact hxy
  · intro hba
    exact ⟨b, a, hb, ha, rfl, hba⟩

end MkLib
