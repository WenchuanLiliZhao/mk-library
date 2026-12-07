/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/2NADqM7eJvcA0J9eAZh12

  The coverage review is stale: the statement, the linked module changed since the review.
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.CartesianProduct
import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Axioms.Pairing
import MkLib.SetTheory.Axioms.PowerSet
import MkLib.SetTheory.Axioms.Union
import MkLib.SetTheory.Theorems.OrderedPairIsElement
import MkLib.SetTheory.Theorems.SubsetOfElement

namespace MkLib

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

theorem singleton_subset_binaryUnion {x X Y : Class} (_hx : IsElement x)
    (hX : IsElement X) (hY : IsElement Y) (hxX : x ∈ X) :
    pairClass x x ⊆ binaryUnion X Y := by
  intro z hz
  rw [mem_pairClass_iff'] at hz
  have hzx : z = x := hz.1.elim id id
  rw [hzx, mem_binaryUnion_iff X Y x hX hY]
  exact Or.inl hxX

theorem doubleton_subset_binaryUnion {x y X Y : Class} (_hx : IsElement x) (_hy : IsElement y)
    (hX : IsElement X) (hY : IsElement Y) (hxX : x ∈ X) (hyY : y ∈ Y) :
    pairClass x y ⊆ binaryUnion X Y := by
  intro z hz
  rw [mem_pairClass_iff'] at hz
  rw [mem_binaryUnion_iff X Y z hX hY]
  rcases hz.1 with hzx | hzy
  · exact Or.inl (by rw [hzx]; exact hxX)
  · exact Or.inr (by rw [hzy]; exact hyY)

theorem orderedPair_subset_power_binaryUnion {x y X Y : Class} (hx : IsElement x) (hy : IsElement y)
    (hX : IsElement X) (hY : IsElement Y) (hxX : x ∈ X) (hyY : y ∈ Y) :
    orderedPair x y hx hy ⊆ powerClass (binaryUnion X Y) := by
  intro w hw
  rw [mem_powerClass_iff']
  rw [mem_orderedPair_iff hx hy] at hw
  rcases hw with rfl | rfl
  · exact ⟨isElement_pairClass x x hx hx, singleton_subset_binaryUnion hx hX hY hxX⟩
  · exact ⟨isElement_pairClass x y hx hy, doubleton_subset_binaryUnion hx hy hX hY hxX hyY⟩

/-- If $X$ and $Y$ are elements, then $X \times Y$ is an element.

  Proof: $X \times Y \subseteq \mathcal{P}(\mathcal{P}(X \cup Y))$, and the latter is an element
  by two applications of the power set axiom; the subset theorem finishes. -/
theorem isElement_cartesianProduct (X Y : Class) (hX : IsElement X) (hY : IsElement Y) :
    IsElement (cartesianProduct X Y) := by
  have hUnion : IsElement (binaryUnion X Y) := by
    simpa [binaryUnion] using
      isElement_classUnion (pairClass X Y) (isElement_pairClass X Y hX hY)
  have hPower1 : IsElement (powerClass (binaryUnion X Y)) :=
    isElement_powerClass (binaryUnion X Y) hUnion
  have hPower2 : IsElement (powerClass (powerClass (binaryUnion X Y))) :=
    isElement_powerClass (powerClass (binaryUnion X Y)) hPower1
  apply subset_of_element hPower2
  intro p hp
  rw [mem_powerClass_iff']
  rw [mem_cartesianProduct_iff'] at hp
  obtain ⟨x, y, hx, hy, rfl, hxX, hyY⟩ := hp
  constructor
  · exact isElement_orderedPair x y hx hy
  · exact orderedPair_subset_power_binaryUnion hx hy hX hY hxX hyY

end MkLib
