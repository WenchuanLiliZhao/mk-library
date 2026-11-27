/-
  mklib:companion of=assets/lean/MkLib/SetTheory/Definitions/PairsAndProducts/CartesianProduct.lean
  Kuratowski encodings for `ℕ × X` and `ℕ × X × Y` used in primitive recursion (helper; no TeX node).
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.CartesianProduct
import MkLib.SetTheory.Definitions.PairsAndProducts.MemRelPair
import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Definitions.Numbers.NaturalNumber
import MkLib.SetTheory.Theorems.OrderedPairIsElement

namespace MkLib

/-- Ordered pair `⟨n,x⟩` with `n ∈ ℕ`, `x ∈ X`. -/
noncomputable def nxPair (X : Class) (n x : Class) (hn : n ∈ naturalNumbers) (hx : x ∈ X) : Class :=
  orderedPair n x (isElement_of_mem_naturalNumbers hn) (mem_implies_isElement x X hx)

theorem isElement_nxPair (X : Class) (n x : Class) (hn : n ∈ naturalNumbers) (hx : x ∈ X) :
    IsElement (nxPair X n x hn hx) :=
  isElement_orderedPair n x (isElement_of_mem_naturalNumbers hn) (mem_implies_isElement x X hx)

/-- `⟨n, ⟨x,y⟩⟩` with `n ∈ ℕ`, `x ∈ X`, `y ∈ Y` (domain for `g : ℕ×X×Y → Y`). -/
noncomputable def nxyTriple (X Y : Class) (n x y : Class)
    (hn : n ∈ naturalNumbers) (hx : x ∈ X) (hy : y ∈ Y) : Class :=
  orderedPair n
    (orderedPair x y (mem_implies_isElement x X hx) (mem_implies_isElement y Y hy))
    (isElement_of_mem_naturalNumbers hn)
    (isElement_orderedPair x y (mem_implies_isElement x X hx) (mem_implies_isElement y Y hy))

theorem isElement_nxyTriple (X Y : Class) (n x y : Class)
    (hn : n ∈ naturalNumbers) (hx : x ∈ X) (hy : y ∈ Y) :
    IsElement (nxyTriple X Y n x y hn hx hy) :=
  isElement_orderedPair n (orderedPair x y (mem_implies_isElement x X hx) (mem_implies_isElement y Y hy))
    (isElement_of_mem_naturalNumbers hn)
    (isElement_orderedPair x y (mem_implies_isElement x X hx) (mem_implies_isElement y Y hy))

/-- Product type `ℕ × X`. -/
noncomputable abbrev nXProduct (X : Class) : Class :=
  naturalNumbers × X

/-- Product `ℕ × X × Y` as `ℕ × (X × Y)`. -/
noncomputable abbrev nXYProduct (X Y : Class) : Class :=
  naturalNumbers × (X × Y)

/-- Graphs `H ⊆ (ℕ×X) × Y`. -/
noncomputable abbrev nXYGraph (X Y : Class) : Class :=
  nXProduct X × Y

/-- A primitive-recursion graph pair `⟨⟨n,x⟩, y⟩`. -/
noncomputable def primRecGraphPair (X Y : Class) (n x y : Class)
    (hn : n ∈ naturalNumbers) (hx : x ∈ X) (hy : y ∈ Y) : Class :=
  orderedPair (nxPair X n x hn hx) y (isElement_nxPair X n x hn hx) (mem_implies_isElement y Y hy)

theorem isElement_primRecGraphPair (X Y : Class) (n x y : Class)
    (hn : n ∈ naturalNumbers) (hx : x ∈ X) (hy : y ∈ Y) :
    IsElement (primRecGraphPair X Y n x y hn hx hy) :=
  isElement_orderedPair (nxPair X n x hn hx) y (isElement_nxPair X n x hn hx) (mem_implies_isElement y Y hy)

theorem mem_primRecGraphPair_iff (X Y : Class) (p : Class) :
    p ∈ nXYGraph X Y ↔
      ∃ n x y, ∃ hn : n ∈ naturalNumbers, ∃ hx : x ∈ X, ∃ hy : y ∈ Y,
        p = primRecGraphPair X Y n x y hn hx hy := by
  rw [mem_cartesianProduct_iff']
  constructor
  · intro ⟨a, y, ha, hy, hp_eq, haNX, hyY⟩
    rw [mem_cartesianProduct_iff'] at haNX
    obtain ⟨n, x, hn, hx, ha_eq, hnN, hxX⟩ := haNX
    refine ⟨n, x, y, hnN, hxX, hyY, ?_⟩
    subst hp_eq ha_eq
    rfl
  · intro ⟨n, x, y, hn, hx, hy, hp_eq⟩
    subst hp_eq
    refine ⟨nxPair X n x hn hx, y, isElement_nxPair X n x hn hx, mem_implies_isElement y Y hy, rfl, ?_, hy⟩
    rw [mem_cartesianProduct_iff']
    exact ⟨n, x, isElement_of_mem_naturalNumbers hn, mem_implies_isElement x X hx, rfl, hn, hx⟩

/-- Membership in a primitive-recursion graph. -/
abbrev memPrimRecGraph (H X Y : Class) (n x y : Class)
    (hn : n ∈ naturalNumbers) (hx : x ∈ X) (hy : y ∈ Y) : Prop :=
  memRelPair H (nxPair X n x hn hx) y (isElement_nxPair X n x hn hx) (mem_implies_isElement y Y hy)

theorem memPrimRecGraph_iff (H X Y : Class) (n x y : Class)
    (hn : n ∈ naturalNumbers) (hx : x ∈ X) (hy : y ∈ Y) :
    memPrimRecGraph H X Y n x y hn hx hy ↔ primRecGraphPair X Y n x y hn hx hy ∈ H := by
  rfl

theorem nxPair_eq_iff (X : Class) (n n' : Class) (x x' : Class)
    (hn : n ∈ naturalNumbers) (hn' : n' ∈ naturalNumbers) (hx : x ∈ X) (hx' : x' ∈ X) :
    nxPair X n x hn hx = nxPair X n' x' hn' hx' ↔ n = n' ∧ x = x' := by
  constructor
  · intro heq
    exact orderedPair_eq_components (isElement_of_mem_naturalNumbers hn) (mem_implies_isElement x X hx)
      (isElement_of_mem_naturalNumbers hn') (mem_implies_isElement x' X hx') heq
  · intro ⟨en, ex⟩
    subst en ex
    rfl

theorem nxyTriple_eq_iff (X Y : Class) (n n' : Class) (x x' : Class) (y y' : Class)
    (hn : n ∈ naturalNumbers) (hn' : n' ∈ naturalNumbers) (hx : x ∈ X) (hx' : x' ∈ X)
    (hy : y ∈ Y) (hy' : y' ∈ Y) :
    nxyTriple X Y n x y hn hx hy = nxyTriple X Y n' x' y' hn' hx' hy' ↔
      n = n' ∧ x = x' ∧ y = y' := by
  constructor
  · intro heq
    let hxy := orderedPair x y (mem_implies_isElement x X hx) (mem_implies_isElement y Y hy)
    let hxy' := orderedPair x' y' (mem_implies_isElement x' X hx') (mem_implies_isElement y' Y hy')
    have ⟨hn1, hinner⟩ :=
      orderedPair_eq_components (isElement_of_mem_naturalNumbers hn)
        (isElement_orderedPair x y (mem_implies_isElement x X hx) (mem_implies_isElement y Y hy))
        (isElement_of_mem_naturalNumbers hn')
        (isElement_orderedPair x' y' (mem_implies_isElement x' X hx') (mem_implies_isElement y' Y hy'))
        heq
    have ⟨hx2, hy2⟩ :=
      orderedPair_eq_components (mem_implies_isElement x X hx) (mem_implies_isElement y Y hy)
        (mem_implies_isElement x' X hx') (mem_implies_isElement y' Y hy') hinner
    exact ⟨hn1, hx2, hy2⟩
  · intro ⟨e1, e2, e3⟩
    subst e1 e2 e3
    rfl

theorem mem_nxyTriple_in_nXY (X Y : Class) (n x y : Class)
    (hn : n ∈ naturalNumbers) (hx : x ∈ X) (hy : y ∈ Y) :
    nxyTriple X Y n x y hn hx hy ∈ nXYProduct X Y := by
  rw [mem_cartesianProduct_iff']
  refine ⟨n, orderedPair x y (mem_implies_isElement x X hx) (mem_implies_isElement y Y hy),
    isElement_of_mem_naturalNumbers hn,
    isElement_orderedPair x y (mem_implies_isElement x X hx) (mem_implies_isElement y Y hy),
    rfl, hn, ?_⟩
  rw [mem_cartesianProduct_iff']
  refine ⟨x, y, mem_implies_isElement x X hx, mem_implies_isElement y Y hy, rfl, hx, hy⟩

theorem primRecGraphPair_eq_iff (X Y : Class) (n n' : Class) (x x' : Class) (y y' : Class)
    (hn : n ∈ naturalNumbers) (hn' : n' ∈ naturalNumbers) (hx : x ∈ X) (hx' : x' ∈ X)
    (hy : y ∈ Y) (hy' : y' ∈ Y) :
    primRecGraphPair X Y n x y hn hx hy = primRecGraphPair X Y n' x' y' hn' hx' hy' ↔
      n = n' ∧ x = x' ∧ y = y' := by
  constructor
  · intro heq
    have ⟨hdom, hcod⟩ :=
      orderedPair_eq_components (isElement_nxPair X n x hn hx) (mem_implies_isElement y Y hy)
        (isElement_nxPair X n' x' hn' hx') (mem_implies_isElement y' Y hy') heq
    have hnxx := (nxPair_eq_iff X n n' x x' hn hn' hx hx').mp hdom
    exact ⟨hnxx.1, hnxx.2, hcod⟩
  · intro ⟨e1, e2, e3⟩
    subst e1 e2 e3
    rfl

end MkLib
