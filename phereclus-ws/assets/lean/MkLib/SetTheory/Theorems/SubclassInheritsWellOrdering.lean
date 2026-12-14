/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/Wi9N2hJm7giLdVYbDViAR

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.RelationProperties.Antisymmetric
import MkLib.SetTheory.Definitions.PairsAndProducts.CartesianProduct
import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Definitions.Orderings.Preorder
import MkLib.SetTheory.Definitions.Relations.RelationFrom
import MkLib.SetTheory.Definitions.Orderings.TotalOrdering
import MkLib.SetTheory.Definitions.RelationProperties.Transitive
import MkLib.SetTheory.Definitions.Orderings.WellFounded
import MkLib.SetTheory.Definitions.Orderings.WellOrdering
import MkLib.MemImpliesIsElement
import MkLib.SetTheory.Definitions.Relations.RelationRestrictionToSubclass

namespace MkLib

private theorem isTransitive_relCapSquare {R Y : Class} (htrans : IsTransitive R) :
    IsTransitive (relCapSquare R Y) := by
  intro x y z hx hy hz hxy hyz
  rcases (mem_relCapSquare_iff' R Y hx hy).mp hxy with ⟨hxyR, hxY, hyY⟩
  rcases (mem_relCapSquare_iff' R Y hy hz).mp hyz with ⟨hyzR, _, hzY⟩
  exact (mem_relCapSquare_iff' R Y hx hz).mpr
    ⟨htrans (hx := hx) (hy := hy) (hz := hz) hxyR hyzR, hxY, hzY⟩

private theorem isPreorderOn_relCapSquare {R X Y : Class} (hY : Y ⊆ X) (hpre : IsPreorderOn R X) :
    IsPreorderOn (relCapSquare R Y) Y := by
  rcases hpre with ⟨_, hrefl, htrans⟩
  refine ⟨isRelationFrom_relCapSquare, ?_, isTransitive_relCapSquare htrans⟩
  intro x hxY
  let hx := mem_implies_isElement x Y hxY
  exact (mem_relCapSquare_iff' R Y hx hx).mpr ⟨hrefl (hY x hxY), hxY, hxY⟩

private theorem isAntisymmetricOn_relCapSquare {R X Y : Class} (hY : Y ⊆ X)
    (hanti : IsAntisymmetricOn R X) :
    IsAntisymmetricOn (relCapSquare R Y) Y :=
  fun x y hxY hyY hxy hyx => by
    rcases (mem_relCapSquare_iff' R Y
        (mem_implies_isElement x Y hxY) (mem_implies_isElement y Y hyY)).mp hxy with ⟨hxyR, _, _⟩
    rcases (mem_relCapSquare_iff' R Y
        (mem_implies_isElement y Y hyY) (mem_implies_isElement x Y hxY)).mp hyx with ⟨hyxR, _, _⟩
    exact hanti (hY x hxY) (hY y hyY) hxyR hyxR

private theorem isConnectedOn_relCapSquare {R X Y : Class} (hY : Y ⊆ X)
    (hconn : IsConnectedOn R X) :
    IsConnectedOn (relCapSquare R Y) Y := by
  intro x y hxY hyY hne
  rcases hconn (hY x hxY) (hY y hyY) hne with hxy | hyx
  · exact Or.inl ((mem_relCapSquare_iff' R Y
      (mem_implies_isElement x Y hxY) (mem_implies_isElement y Y hyY)).mpr
      ⟨hxy, hxY, hyY⟩)
  · exact Or.inr ((mem_relCapSquare_iff' R Y
      (mem_implies_isElement y Y hyY) (mem_implies_isElement x Y hxY)).mpr
      ⟨hyx, hyY, hxY⟩)

theorem isTotalOrderingOn_relCapSquare {R X Y : Class} (hY : Y ⊆ X)
    (htot : IsTotalOrderingOn R X) :
    IsTotalOrderingOn (relCapSquare R Y) Y := by
  rcases htot with ⟨hord, hconn⟩
  exact ⟨⟨isPreorderOn_relCapSquare hY hord.1,
    isAntisymmetricOn_relCapSquare hY hord.2⟩, isConnectedOn_relCapSquare hY hconn⟩

theorem isWellFoundedOn_relCapSquare {R X Y : Class} (hY : Y ⊆ X)
    (hWF : IsWellFoundedOn R X) :
    IsWellFoundedOn (relCapSquare R Y) Y := by
  refine ⟨isRelationFrom_relCapSquare, ?_⟩
  intro Z hZY hne
  rcases hWF.2 (fun z hz => hY z (hZY z hz)) hne with ⟨m, hmZ, hmin⟩
  refine ⟨m, hmZ, fun z hzZ => ?_⟩
  rcases hmin hzZ with hRz | rfl
  let hzY := hZY z hzZ
  · exact Or.inl ((mem_relCapSquare_iff' R Y
      (mem_implies_isElement m Y (hZY m hmZ)) (mem_implies_isElement z Y hzY)).mpr
      ⟨hRz, hZY m hmZ, hzY⟩)
  · exact Or.inr rfl

theorem isWellOrderingOn_relCapSquare {R X Y : Class} (hY : Y ⊆ X)
    (hWO : IsWellOrderingOn R X) :
    IsWellOrderingOn (relCapSquare R Y) Y :=
  ⟨isTotalOrderingOn_relCapSquare hY hWO.1,
    isWellFoundedOn_relCapSquare hY hWO.2⟩

end MkLib
