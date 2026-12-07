/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/bEcQRW8aWHJsY3K5SN755

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.RelationProperties.Asymmetric
import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Definitions.Orderings.StrictOrdering
import MkLib.SetTheory.Definitions.Orderings.TotalOrdering
import MkLib.SetTheory.Definitions.RelationProperties.Transitive
import MkLib.SetTheory.Definitions.Classes.UniversalClass
import MkLib.SetTheory.Definitions.Orderings.WellFounded
import MkLib.MemImpliesIsElement
import MkLib.SetTheory.Definitions.Relations.RelationRestrictionToSubclass
import MkLib.SetTheory.Theorems.UniverseIsWellOrderable

namespace MkLib

theorem set_subset_universe {X : Class} (_hX : IsElement X) : X ⊆ universeClass := by
  intro x hx
  exact (mem_universeClass_iff_isElement x).mpr (mem_implies_isElement x X hx)

/-- Restriction of `universeWellOrder` to a set is a strict well-ordering. -/
theorem every_set_is_well_orderable (X : Class) (hX : IsElement X) :
    IsStrictOrderingOn (relCapSquare universeWellOrder X) X ∧
      IsConnectedOn (relCapSquare universeWellOrder X) X ∧
      IsWellFoundedOn (relCapSquare universeWellOrder X) X := by
  have hXsub := set_subset_universe hX
  refine ⟨⟨isRelationFrom_relCapSquare, ?asym, ?trans⟩, ?conn, ?wf⟩
  case asym =>
    intro x y hxX hyX hx hy hxy hyx
    have ⟨hxyU, _, _⟩ := (mem_relCapSquare_iff' universeWellOrder X hx hy).mp hxy
    have ⟨hyxU, _, _⟩ := (mem_relCapSquare_iff' universeWellOrder X hy hx).mp hyx
    have hxU := hXsub x hxX
    have hyU := hXsub y hyX
    exact isAsymmetricOn_universeWellOrder hxU hyU hxyU hyxU
  case trans =>
    intro x y z hx hy hz hxy hyz
    have ⟨hxyU, hxX, hyX⟩ := (mem_relCapSquare_iff' universeWellOrder X hx hy).mp hxy
    have ⟨hyzU, _, hzX⟩ := (mem_relCapSquare_iff' universeWellOrder X hy hz).mp hyz
    have hxzU := isTransitive_universeWellOrder hx hy hz hxyU hyzU
    exact (mem_relCapSquare_iff' universeWellOrder X hx hz).mpr ⟨hxzU, hxX, hzX⟩
  case conn =>
    intro x y hxX hyX hne hx hy
    have hxU := hXsub x hxX
    have hyU := hXsub y hyX
    have hconn :
        orderedPair x y hx hy ∈ universeWellOrder ∨
          orderedPair y x hy hx ∈ universeWellOrder :=
      isConnectedOn_universeWellOrder hxU hyU hne
    rcases hconn with h | h
    · left
      exact (mem_relCapSquare_iff' universeWellOrder X hx hy).mpr ⟨h, hxX, hyX⟩
    · right
      exact (mem_relCapSquare_iff' universeWellOrder X hy hx).mpr ⟨h, hyX, hxX⟩
  case wf =>
    refine ⟨isRelationFrom_relCapSquare, ?_⟩
    intro Y hYX hne
    have hYsub : Y ⊆ universeClass := fun z hz => hXsub z (hYX z hz)
    rcases isWellFoundedOn_universeWellOrder.2 hYsub hne with ⟨x, hxY, hmin⟩
    refine ⟨x, hxY, ?_⟩
    intro y hyY
    have hxX := hYX x hxY
    have hyX := hYX y hyY
    have hxE := mem_implies_isElement x X hxX
    have hyE := mem_implies_isElement y X hyX
    rcases hmin hyY with h | heq
    · left
      exact (mem_relCapSquare_iff' universeWellOrder X hxE hyE).mpr ⟨h, hxX, hyX⟩
    · right
      exact heq

end MkLib
