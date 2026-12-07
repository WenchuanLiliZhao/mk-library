/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/c7FnQ2wL9sP4mR8tK1aHd

  The coverage review is stale: the statement, the linked module changed since the review.
-/

import MkLib.SetTheory.Definitions.Functions.FunctionFrom
import MkLib.SetTheory.Definitions.PairsAndProducts.CartesianProduct
import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Definitions.Relations.RelationDomain
import MkLib.SetTheory.Definitions.Relations.RelationRange
import MkLib.SetTheory.Theorems.CartesianProductIsElement
import MkLib.SetTheory.Theorems.Replacement
import MkLib.SetTheory.Theorems.SubsetOfElement

namespace MkLib

theorem subset_cartesianProduct_relationRange {f X Y : Class} (hf : IsFunctionFrom f X Y) :
    f ⊆ cartesianProduct X (relationRange f) := by
  intro p hp
  obtain ⟨x, y, hx, hy, heq, hxX, _⟩ := (mem_cartesianProduct_iff' X Y p).mp (hf.toRelationFrom hp)
  have hpair : orderedPair x y hx hy ∈ f := heq ▸ hp
  have hyRan : y ∈ relationRange f := (mem_relationRange_iff' f y).mpr ⟨x, hx, hy, hpair⟩
  exact (mem_cartesianProduct_iff' X (relationRange f) p).mpr ⟨x, y, hx, hy, heq, hxX, hyRan⟩

/--
  If `f : X → Y` and `X` is a set, then `f` is a set.
-/
theorem isElement_of_isFunctionFrom {f X Y : Class}
    (hf : IsFunctionFrom f X Y) (hX : IsElement X) : IsElement f := by
  have hDom : IsElement (relationDomain f) := by
    rw [hf.domain_eq]
    exact hX
  have hRan : IsElement (relationRange f) := replacement hf.isFunction hDom
  exact subset_of_element (isElement_cartesianProduct X (relationRange f) hX hRan)
    (subset_cartesianProduct_relationRange hf)

end MkLib
