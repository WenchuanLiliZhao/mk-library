/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/CiKvFE3-8NKr3stMe9IMS

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Axioms.Pairing
import MkLib.SetTheory.Definitions.Ordinals.OrdinalNumber
import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Theorems.ClassOfOrdinalsIsTransitive
import MkLib.SetTheory.Theorems.NoOrdinalContainsItself

namespace MkLib

/-- No ordinal equals a Kuratowski ordered pair of elements. -/
theorem not_orderedPair_of_isOrdinal {α x y : Class} (hα : IsOrdinal α)
    (hx : IsElement x) (hy : IsElement y) :
    α ≠ orderedPair x y hx hy := by
  intro heq
  have hxPair : IsElement (pairClass x x) := isElement_pairClass x x hx hx
  have hsingleton : pairClass x x ∈ α := by
    rw [heq]
    exact mem_pairClass_left (pairClass x x) (pairClass x y) hxPair
  have hxα : x ∈ α := hα.2.1 (pairClass x x) hsingleton x (mem_pairClass_left x x hx)
  have hx_in_pair : x ∈ orderedPair x y hx hy := by
    rw [← heq]
    exact hxα
  unfold orderedPair at hx_in_pair
  rw [mem_pairClass_iff'] at hx_in_pair
  have hx_self : x ∈ x := by
    rcases hx_in_pair.1 with hxx | hxy
    · have hmem : x ∈ pairClass x x := mem_pairClass_left x x hx
      rw [← hxx] at hmem
      exact hmem
    · have hmem : x ∈ pairClass x y := mem_pairClass_left x y hx
      rw [← hxy] at hmem
      exact hmem
  have hαOrd : α ∈ ordinals := (mem_ordinals_iff' α).mpr hα
  have hxOrd : x ∈ ordinals := ordinals_isTransitiveClass α hαOrd x hxα
  exact not_mem_self_of_isOrdinal ((mem_ordinals_iff' x).mp hxOrd) hx_self

end MkLib
