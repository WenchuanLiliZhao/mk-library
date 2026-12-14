/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/68vA78Tb0WIjow5OWP3Ju

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Orderings.Minimum
import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Definitions.Orderings.TotalOrdering
import MkLib.MemImpliesIsElement

namespace MkLib

theorem totalOrdering_minimum_unique {R X Y : Class} (hY : Y ⊆ X) (_hne : ∃ y, y ∈ Y)
    (htot : IsTotalOrderingOn R X) {x y : Class} (hx : x ∈ minimumClass R Y) (hy : y ∈ minimumClass R Y) :
    x = y := by
  rcases (mem_minimumClass_iff' R Y x).mp hx with ⟨hxY, hxmin⟩
  rcases (mem_minimumClass_iff' R Y y).mp hy with ⟨hyY, hymin⟩
  by_cases heq : x = y
  · exact heq
  · rcases htot.2 (hY x hxY) (hY y hyY) heq with hxy | hyx
    · exact hymin x hxY (mem_implies_isElement y Y hyY) (mem_implies_isElement x Y hxY) hxy
    · exact (hxmin y hyY (mem_implies_isElement x Y hxY) (mem_implies_isElement y Y hyY) hyx).symm

end MkLib
