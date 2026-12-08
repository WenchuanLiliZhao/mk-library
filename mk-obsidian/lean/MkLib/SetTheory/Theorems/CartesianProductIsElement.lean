/-
  mklib:link node=wiki-nodes/set-theory/cartesian-product-is-a-set.md
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.CartesianProduct
import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Axioms.Pairing
import MkLib.SetTheory.Axioms.PowerSet
import MkLib.SetTheory.Axioms.Union
import MkLib.SetTheory.Theorems.OrderedPairIsElement
import MkLib.SetTheory.Theorems.SubsetOfElement

namespace MkLib

/-- A set lies in the union of the members of `{X, Y}` exactly when it lies in `X` or in `Y`. -/
theorem mem_unionOfPairMembers_iff (X Y x : Class) (hX : IsElement X) (hY : IsElement Y) :
    x ∈ arbitraryUnion (fun Z => Z ∈ pairClass X Y) id ↔ x ∈ X ∨ x ∈ Y := by
  rw [mem_arbitraryUnion_iff']
  constructor
  · rintro ⟨Z, hZ, hxZ⟩
    rcases (mem_pairClass_iff' X Y Z).mp hZ with ⟨hOr, _⟩
    rcases hOr with hZX | hZY
    · exact Or.inl (hZX ▸ hxZ)
    · exact Or.inr (hZY ▸ hxZ)
  · rintro (hxX | hxY)
    · exact ⟨X, (mem_pairClass_iff' X Y X).mpr ⟨Or.inl rfl, hX⟩, hxX⟩
    · exact ⟨Y, (mem_pairClass_iff' X Y Y).mpr ⟨Or.inr rfl, hY⟩, hxY⟩

theorem mem_orderedPair_iff {x y w : Class} (hx : IsElement x) (hy : IsElement y) :
    w ∈ orderedPair x y hx hy ↔ w = pairClass x x ∨ w = pairClass x y := by
  rw [orderedPair, mem_pairClass_iff']
  constructor
  · intro h
    exact h.1
  · intro h
    refine ⟨h, ?_⟩
    rcases h with rfl | rfl
    · exact isElement_pairClass x x hx hx
    · exact isElement_pairClass x y hx hy

theorem singleton_subset_unionOfPairMembers {x X Y : Class} (_hx : IsElement x)
    (hX : IsElement X) (hY : IsElement Y) (hxX : x ∈ X) :
    pairClass x x ⊆ arbitraryUnion (fun Z => Z ∈ pairClass X Y) id := by
  intro z hz
  rw [mem_pairClass_iff'] at hz
  have hzx : z = x := hz.1.elim id id
  rw [hzx, mem_unionOfPairMembers_iff X Y x hX hY]
  exact Or.inl hxX

theorem doubleton_subset_unionOfPairMembers {x y X Y : Class} (_hx : IsElement x) (_hy : IsElement y)
    (hX : IsElement X) (hY : IsElement Y) (hxX : x ∈ X) (hyY : y ∈ Y) :
    pairClass x y ⊆ arbitraryUnion (fun Z => Z ∈ pairClass X Y) id := by
  intro z hz
  rw [mem_pairClass_iff'] at hz
  rw [mem_unionOfPairMembers_iff X Y z hX hY]
  rcases hz.1 with hzx | hzy
  · exact Or.inl (by rw [hzx]; exact hxX)
  · exact Or.inr (by rw [hzy]; exact hyY)

theorem orderedPair_subset_power_unionOfPairMembers {x y X Y : Class} (hx : IsElement x) (hy : IsElement y)
    (hX : IsElement X) (hY : IsElement Y) (hxX : x ∈ X) (hyY : y ∈ Y) :
    orderedPair x y hx hy ⊆ powerClass (arbitraryUnion (fun Z => Z ∈ pairClass X Y) id) := by
  intro w hw
  rw [mem_powerClass_iff']
  rw [mem_orderedPair_iff hx hy] at hw
  rcases hw with rfl | rfl
  · exact ⟨isElement_pairClass x x hx hx, singleton_subset_unionOfPairMembers hx hX hY hxX⟩
  · exact ⟨isElement_pairClass x y hx hy, doubleton_subset_unionOfPairMembers hx hy hX hY hxX hyY⟩

/-- If `X` and `Y` are sets, then `X × Y` is a set. -/
theorem isElement_cartesianProduct (X Y : Class) (hX : IsElement X) (hY : IsElement Y) :
    IsElement (cartesianProduct X Y) := by
  have hUnion : IsElement (arbitraryUnion (fun Z => Z ∈ pairClass X Y) id) :=
    isElement_arbitraryUnionOfMembers (pairClass X Y) (isElement_pairClass X Y hX hY)
  have hPower1 : IsElement (powerClass (arbitraryUnion (fun Z => Z ∈ pairClass X Y) id)) :=
    isElement_powerClass (arbitraryUnion (fun Z => Z ∈ pairClass X Y) id) hUnion
  have hPower2 :
      IsElement (powerClass (powerClass (arbitraryUnion (fun Z => Z ∈ pairClass X Y) id))) :=
    isElement_powerClass (powerClass (arbitraryUnion (fun Z => Z ∈ pairClass X Y) id)) hPower1
  apply subset_of_element hPower2
  intro p hp
  rw [mem_powerClass_iff']
  rw [mem_cartesianProduct_iff'] at hp
  obtain ⟨x, y, hx, hy, rfl, hxX, hyY⟩ := hp
  constructor
  · exact isElement_orderedPair x y hx hy
  · exact orderedPair_subset_power_unionOfPairMembers hx hy hX hY hxX hyY

end MkLib
