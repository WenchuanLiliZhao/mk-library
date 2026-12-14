/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/4IzmunnRKkv8dZDIsfPEu

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.MemImpliesIsElement
import MkLib.SetTheory.Definitions.Ordinals.OrdinalNumber
import MkLib.SetTheory.Theorems.StrictOrderingAntireflexive

namespace MkLib

theorem not_mem_self_of_isOrdinal {α : Class} (hα : IsOrdinal α) : α ∉ α := by
  intro hmem
  have hstrict := hα.2.2.1
  have hanti :=
    (strictOrdering_iff_antireflexive_transitive (R := membershipRelationOn α) (X := α)).mp
      ⟨hstrict.1, hstrict.2.1, hstrict.2.2⟩
  have hxα : α ∈ α := hmem
  let hx := mem_implies_isElement α α hxα
  have hpair : orderedPair α α hx hx ∉ membershipRelationOn α := hanti.2.1 hxα
  exact hpair ((mem_membershipRelationOn_iff' α hxα hxα).mpr hmem)

end MkLib
