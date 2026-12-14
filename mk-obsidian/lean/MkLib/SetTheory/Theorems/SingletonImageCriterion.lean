/-
  mklib:link node=wiki-nodes/set-theory/singleton-image-criterion-theorem.md

  For a relation `R` on `X`, `R` is an equivalence relation on `X` iff,
  for all `x, y ∈ X`, the image of `{x}` equals the image of `{y}` iff `x` is `R`-related to `y`.
-/

import MkLib.SetTheory.Axioms.Extensionality
import MkLib.SetTheory.Definitions.PairsAndProducts.CartesianProduct
import MkLib.SetTheory.Definitions.RelationProperties.EquivalenceRelation
import MkLib.SetTheory.Definitions.Relations.RelationImage
import MkLib.SetTheory.Theorems.OrderedPairCharacterization

namespace MkLib

theorem mem_singletonImage_iff' (R X a u : Class) (hR : IsRelationFrom R X X) :
    u ∈ relationImage R X X hR (pairClass a a) ↔
      ∃ (ha : IsElement a) (hu : IsElement u), orderedPair a u ha hu ∈ R := by
  rw [mem_relationImage_iff']
  constructor
  · rintro ⟨b, hb, hu, hmem, hbu⟩
    obtain ⟨hor, _⟩ := (mem_pairClass_iff' a a b).mp hmem
    have hba : b = a := hor.elim id id
    subst hba
    exact ⟨hb, hu, hbu⟩
  · rintro ⟨ha, hu, hau⟩
    exact ⟨a, ha, hu, mem_pairClass_left a a ha, hau⟩

private theorem orderedPair_mem_of_proofs {R x y : Class} {hx hx' : IsElement x} {hy hy' : IsElement y}
    (h : orderedPair x y hx hy ∈ R) : orderedPair x y hx' hy' ∈ R := by
  unfold orderedPair at h ⊢
  exact h

private theorem mem_relation_left {R X x y : Class} (hx : IsElement x) (hy : IsElement y)
    (hR : IsRelationFrom R X X) (hxy : orderedPair x y hx hy ∈ R) : x ∈ X := by
  rcases (mem_cartesianProduct_iff' X X (orderedPair x y hx hy)).mp (hR hxy) with
    ⟨x', y', hx', hy', heq, hxX, _⟩
  obtain ⟨rfl, _⟩ := (orderedPair_eq_iff hx' hy' hx hy).mp heq.symm
  exact hxX

private theorem mem_relation_right {R X x y : Class} (hx : IsElement x) (hy : IsElement y)
    (hR : IsRelationFrom R X X) (hxy : orderedPair x y hx hy ∈ R) : y ∈ X := by
  rcases (mem_cartesianProduct_iff' X X (orderedPair x y hx hy)).mp (hR hxy) with
    ⟨x', y', hx', hy', heq, _, hyX⟩
  obtain ⟨_, rfl⟩ := (orderedPair_eq_iff hx' hy' hx hy).mp heq.symm
  exact hyX

theorem equivalence_iff_singletonImage {R X : Class} (hR : IsRelationFrom R X X) :
    IsEquivalenceOn R X ↔
      ∀ ⦃x y⦄ (hxX : x ∈ X) (hyX : y ∈ X),
        relationImage R X X hR (pairClass x x) = relationImage R X X hR (pairClass y y) ↔
          orderedPair x y (mem_implies_isElement x X hxX) (mem_implies_isElement y X hyX) ∈ R := by
  constructor
  · intro hEq
    have hrefl : IsReflexiveOn R X := hEq.2.1
    have hsymm : IsSymmetric R X := hEq.2.2.1
    have htrans : IsTransitive R X := hEq.2.2.2
    intro x y hxX hyX
    have hx : IsElement x := mem_implies_isElement x X hxX
    have hy : IsElement y := mem_implies_isElement y X hyX
    constructor
    · intro heq
      have hxx : orderedPair x x hx hx ∈ R := hrefl.2 hxX
      have hxmem : x ∈ relationImage R X X hR (pairClass x x) :=
        (mem_singletonImage_iff' R X x x hR).mpr ⟨hx, hx, hxx⟩
      rw [heq] at hxmem
      obtain ⟨hy', hx', hyx⟩ := (mem_singletonImage_iff' R X y x hR).mp hxmem
      exact hsymm.2 hy' hx' hyx
    · intro hxy
      apply extensionality
      intro z
      constructor
      · intro hz
        obtain ⟨hx', hz', hxz⟩ := (mem_singletonImage_iff' R X x z hR).mp hz
        have hyx : orderedPair y x hy hx ∈ R := hsymm.2 hx hy hxy
        have hyz : orderedPair y z hy hz' ∈ R := htrans.2 hy hx hz' hyx hxz
        exact (mem_singletonImage_iff' R X y z hR).mpr ⟨hy, hz', hyz⟩
      · intro hz
        obtain ⟨hy', hz', hyz⟩ := (mem_singletonImage_iff' R X y z hR).mp hz
        have hxz : orderedPair x z hx hz' ∈ R := htrans.2 hx hy hz' hxy hyz
        exact (mem_singletonImage_iff' R X x z hR).mpr ⟨hx, hz', hxz⟩
  · intro hcrit
    refine ⟨hR, ⟨hR, ?_⟩, ⟨hR, ?_⟩, ⟨hR, ?_⟩⟩
    · intro x hxX
      exact (hcrit hxX hxX).mp rfl
    · intro x y hx hy hxy
      have hxX : x ∈ X := mem_relation_left hx hy hR hxy
      have hyX : y ∈ X := mem_relation_right hx hy hR hxy
      have hxy' :
          orderedPair x y (mem_implies_isElement x X hxX) (mem_implies_isElement y X hyX) ∈ R :=
        orderedPair_mem_of_proofs hxy
      have heq := (hcrit hxX hyX).mpr hxy'
      have hx0 : IsElement x := mem_implies_isElement x X hxX
      have hxx : orderedPair x x hx0 hx0 ∈ R := (hcrit hxX hxX).mp rfl
      have hxmem : x ∈ relationImage R X X hR (pairClass x x) :=
        (mem_singletonImage_iff' R X x x hR).mpr ⟨hx0, hx0, hxx⟩
      rw [heq] at hxmem
      obtain ⟨_, _, hyx⟩ := (mem_singletonImage_iff' R X y x hR).mp hxmem
      exact orderedPair_mem_of_proofs hyx
    · intro x y z hx hy hz hxy hyz
      have hxX : x ∈ X := mem_relation_left hx hy hR hxy
      have hyX : y ∈ X := mem_relation_right hx hy hR hxy
      have hzX : z ∈ X := mem_relation_right hy hz hR hyz
      have hxy' :
          orderedPair x y (mem_implies_isElement x X hxX) (mem_implies_isElement y X hyX) ∈ R :=
        orderedPair_mem_of_proofs hxy
      have hyz' :
          orderedPair y z (mem_implies_isElement y X hyX) (mem_implies_isElement z X hzX) ∈ R :=
        orderedPair_mem_of_proofs hyz
      have hxyImg := (hcrit hxX hyX).mpr hxy'
      have hyzImg := (hcrit hyX hzX).mpr hyz'
      have hxzImg :
          relationImage R X X hR (pairClass x x) = relationImage R X X hR (pairClass z z) :=
        hxyImg.trans hyzImg
      exact orderedPair_mem_of_proofs ((hcrit hxX hzX).mp hxzImg)

end MkLib
