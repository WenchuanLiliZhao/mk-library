/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/TcfTr_mHzRtbcgSCUOBIF

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Axioms.Extensionality
import MkLib.SetTheory.Axioms.Pairing
import MkLib.SetTheory.Definitions.PairsAndProducts.PairClass

namespace MkLib

theorem pairClass_unique {x y X : Class} (hX : ∀ w, w ∈ X ↔ w ∈ pairClass x y) : X = pairClass x y :=
  extensionality hX

theorem mem_pairClass_left (x y : Class) (hx : IsElement x) :
    x ∈ pairClass x y := by
  rw [mem_pairClass_iff']
  exact ⟨Or.inl rfl, hx⟩

theorem mem_pairClass_right (x y : Class) (hy : IsElement y) :
    y ∈ pairClass x y := by
  rw [mem_pairClass_iff']
  exact ⟨Or.inr rfl, hy⟩

/--
  Kuratowski ordered pair `⟨x, y⟩ := {{x}, {x, y}}` for elements `x`, `y`.

  Matches $\tuple{x,y} := \class{\class{x}, \class{x,y}}$ in its theory-node.
-/
noncomputable def orderedPair (x y : Class) (_hx : IsElement x) (_hy : IsElement y) : Class :=
  pairClass (pairClass x x) (pairClass x y)

theorem eq_of_pairClass_singleton {x y : Class} (hx : IsElement x) (_hy : IsElement y)
    (h : pairClass x x = pairClass y y) : x = y := by
  have hxmem := mem_pairClass_left x x hx
  rw [h] at hxmem
  rw [mem_pairClass_iff'] at hxmem
  cases hxmem.1 with
  | inl h => exact h
  | inr h => exact h

theorem ne_pairClass_singleton_doubleton {x y : Class} (_hx : IsElement x) (hy : IsElement y)
    (hne : x ≠ y) : pairClass x x ≠ pairClass x y := by
  intro heq
  have hyin := mem_pairClass_right x y hy
  rw [← heq] at hyin
  rw [mem_pairClass_iff'] at hyin
  cases hyin.1 with
  | inl h => exact hne h.symm
  | inr h => exact hne h.symm

theorem pairClass_eq_iff_swap {a b c d : Class} (ha : IsElement a) (hb : IsElement b)
    (hc : IsElement c) (hd : IsElement d) (h : pairClass a b = pairClass c d) :
    a = c ∧ b = d ∨ a = d ∧ b = c := by
  have ha_mem : a = c ∨ a = d := by
    have : a ∈ pairClass c d := by rw [← h]; exact mem_pairClass_left a b ha
    rw [mem_pairClass_iff'] at this
    exact this.1
  have hb_mem : b = c ∨ b = d := by
    have : b ∈ pairClass c d := by rw [← h]; exact mem_pairClass_right a b hb
    rw [mem_pairClass_iff'] at this
    exact this.1
  cases ha_mem with
  | inl hac =>
    cases hb_mem with
    | inl hbc =>
      have hab : a = b := hac.trans hbc.symm
      have hd_mem := mem_pairClass_right c d hd
      rw [← h] at hd_mem
      rw [mem_pairClass_iff'] at hd_mem
      cases hd_mem.1 with
      | inl hda => left; exact ⟨hac, hab.symm.trans hda.symm⟩
      | inr hdb => left; exact ⟨hac, hdb.symm⟩
    | inr hbd => left; exact ⟨hac, hbd⟩
  | inr had =>
    cases hb_mem with
    | inl hbc => right; exact ⟨had, hbc⟩
    | inr hbd =>
      have hab : a = b := had.trans hbd.symm
      have hc_mem := mem_pairClass_left c d hc
      rw [← h] at hc_mem
      rw [mem_pairClass_iff'] at hc_mem
      cases hc_mem.1 with
      | inl hca => left; exact ⟨hca.symm, hbd⟩
      | inr hcb => right; exact ⟨had, hcb.symm⟩

theorem orderedPair_eq_components {x y x' y' : Class} (hx : IsElement x) (hy : IsElement y)
    (hx' : IsElement x') (hy' : IsElement y')
    (h : orderedPair x y hx hy = orderedPair x' y' hx' hy') : x = x' ∧ y = y' := by
  let A := pairClass x x
  let B := pairClass x y
  let A' := pairClass x' x'
  let B' := pairClass x' y'
  let hA : IsElement A := isElement_pairClass x x hx hx
  let hB : IsElement B := isElement_pairClass x y hx hy
  let hA' : IsElement A' := isElement_pairClass x' x' hx' hx'
  let hB' : IsElement B' := isElement_pairClass x' y' hx' hy'
  have houter : pairClass A B = pairClass A' B' := h
  have cases_outer := pairClass_eq_iff_swap hA hB hA' hB' houter
  cases cases_outer with
  | inl hcase =>
    obtain ⟨hAA', hBB'⟩ := hcase
    have hx_x' : x = x' := eq_of_pairClass_singleton hx hx' hAA'
    have hpair_xy : pairClass x y = pairClass x' y' := hBB'
    have cases_inner := pairClass_eq_iff_swap hx hy hx' hy' hpair_xy
    cases cases_inner with
    | inl h2 => exact ⟨h2.1, h2.2⟩
    | inr h2 =>
      obtain ⟨hx_y', hy_x'⟩ := h2
      exact ⟨hx_x', (hy_x'.trans hx_x'.symm).trans hx_y'⟩
  | inr hcase =>
    obtain ⟨hAB', hBA'⟩ := hcase
    have hinner := pairClass_eq_iff_swap hx hy hx' hx' hBA'
    have hxx' : x = x' := by
      cases hinner with
      | inl h => exact h.1
      | inr h => exact h.1
    have hyx' : y = x' := by
      cases hinner with
      | inl h => exact h.2
      | inr h => exact h.2
    have key : pairClass x x = pairClass x' x' := by subst hxx'; rfl
    have hdup : pairClass x' x' = pairClass x' y' := key.symm.trans hAB'
    have hx'y' : x' = y' := by
      have hsw := pairClass_eq_iff_swap hx' hx' hx' hy' hdup
      cases hsw with
      | inl h => exact h.2
      | inr h => exact h.1
    exact ⟨hxx', hyx'.trans hx'y'⟩

end MkLib
