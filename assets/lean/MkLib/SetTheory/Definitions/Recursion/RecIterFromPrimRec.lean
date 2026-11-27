/-
  mklib:companion of=assets/lean/MkLib/SetTheory/Definitions/Recursion/PrimRecEncoding.lean
  Iterate an endofunction `f : A → A` along `ℕ` from a seed `c ∈ A`, via `primRecIntersect`.
  Helper for iterated successor / arithmetic; no TeX node.
-/

import MkLib.SetTheory.Definitions.Recursion.PrimRecEncoding
import MkLib.SetTheory.Theorems.PrimitiveRecursion

namespace MkLib

/-! ### Constant base graph `a ↦ c` on `A` -/

def natConstCAFormula (A c : Class) (v : Fin 1 → Class) : Prop :=
  ∃ a, ∃ (ha : a ∈ A) (hc : c ∈ A),
    v 0 = orderedPair a c (mem_implies_isElement a A ha) (mem_implies_isElement c A hc)

theorem natConstCAFormula_iff (A c p : Class) :
    natConstCAFormula A c (Fin.cases p Fin.elim0) ↔
      ∃ a, ∃ (ha : a ∈ A) (hc : c ∈ A),
        p = orderedPair a c (mem_implies_isElement a A ha) (mem_implies_isElement c A hc) := by
  simp [natConstCAFormula, Fin.cases]

noncomputable def natConstCAGraph (A c : Class) (_hA : IsElement A) (_hc : c ∈ A) : Class :=
  Classical.choose (schemaOfClassComprehension (n := 0) (natConstCAFormula A c) Fin.elim0)

theorem mem_natConstCAGraph_iff (A c : Class) (hA : IsElement A) (hc : c ∈ A) (p : Class) :
    p ∈ natConstCAGraph A c hA hc ↔
      natConstCAFormula A c (Fin.cases p Fin.elim0) ∧ IsElement p :=
  Classical.choose_spec (schemaOfClassComprehension (n := 0) (natConstCAFormula A c) Fin.elim0) p

theorem mem_natConstCAGraph_iff' (A c : Class) (hA : IsElement A) (hc : c ∈ A) (p : Class) :
    p ∈ natConstCAGraph A c hA hc ↔
      ∃ a, ∃ (ha : a ∈ A),
        p = orderedPair a c (mem_implies_isElement a A ha) (mem_implies_isElement c A hc) := by
  rw [mem_natConstCAGraph_iff, natConstCAFormula_iff]
  refine Iff.intro (fun ⟨⟨a, ha, _, heq⟩, _⟩ => ⟨a, ha, heq⟩) (fun ⟨a, ha, heq⟩ =>
    ⟨⟨a, ha, hc, heq⟩, heq ▸ isElement_orderedPair a c (mem_implies_isElement a A ha) (mem_implies_isElement c A hc)⟩)

theorem isFunctionFromInto_natConstCAGraph (A c : Class) (hA : IsElement A) (hc : c ∈ A) :
    IsFunctionFromInto (natConstCAGraph A c hA hc) A A := by
  constructor
  · intro p hp
    rw [mem_natConstCAGraph_iff'] at hp
    obtain ⟨a, ha, rfl⟩ := hp
    refine ⟨a, c, mem_implies_isElement a A ha, mem_implies_isElement c A hc, rfl, ha, hc⟩
  · intro a ha
    refine ⟨c, hc, ?_, ?_⟩
    · rw [memRelPair]
      exact (mem_natConstCAGraph_iff' A c hA hc _).mpr ⟨a, ha, rfl⟩
    · intro y' hY' hmem
      rw [memRelPair] at hmem
      rw [mem_natConstCAGraph_iff'] at hmem
      obtain ⟨a', ha', heq⟩ := hmem
      have ⟨ea, ec⟩ :=
        orderedPair_eq_components (mem_implies_isElement a A ha) (mem_implies_isElement y' A hY')
          (mem_implies_isElement a' A ha') (mem_implies_isElement c A hc) heq
      subst ea ec
      rfl

/-! ### Apply `f` to the third coordinate of `ℕ×A×A` -/

def natFApplyThirdFormula (A f : Class) (v : Fin 1 → Class) : Prop :=
  ∃ t z, ∃ (ht : IsElement t) (hz : IsElement z),
    v 0 = orderedPair t z ht hz ∧
      t ∈ nXYProduct A A ∧
        ∃ n x y,
          ∃ (hn : n ∈ naturalNumbers) (hx : x ∈ A) (hy : y ∈ A) (hzA : z ∈ A),
            t = nxyTriple A A n x y hn hx hy ∧
              memRelPair f y z (mem_implies_isElement y A hy) (mem_implies_isElement z A hzA)

theorem natFApplyThirdFormula_iff (A f p : Class) :
    natFApplyThirdFormula A f (Fin.cases p Fin.elim0) ↔
      ∃ t z, ∃ (ht : IsElement t) (hz : IsElement z),
        p = orderedPair t z ht hz ∧
          t ∈ nXYProduct A A ∧
            ∃ n x y,
              ∃ (hn : n ∈ naturalNumbers) (hx : x ∈ A) (hy : y ∈ A) (hzA : z ∈ A),
                t = nxyTriple A A n x y hn hx hy ∧
                  memRelPair f y z (mem_implies_isElement y A hy) (mem_implies_isElement z A hzA) := by
  simp [natFApplyThirdFormula, Fin.cases]

noncomputable def natFApplyThirdGraph (A f : Class) (_hA : IsElement A) (_hf : IsFunctionFromInto f A A) : Class :=
  Classical.choose (schemaOfClassComprehension (n := 0) (natFApplyThirdFormula A f) Fin.elim0)

theorem mem_natFApplyThirdGraph_iff (A f : Class) (hA : IsElement A) (hf : IsFunctionFromInto f A A) (p : Class) :
    p ∈ natFApplyThirdGraph A f hA hf ↔
      natFApplyThirdFormula A f (Fin.cases p Fin.elim0) ∧ IsElement p :=
  Classical.choose_spec (schemaOfClassComprehension (n := 0) (natFApplyThirdFormula A f) Fin.elim0) p

theorem mem_natFApplyThirdGraph_iff' (A f : Class) (hA : IsElement A) (hf : IsFunctionFromInto f A A) (p : Class) :
    p ∈ natFApplyThirdGraph A f hA hf ↔
      ∃ t z, ∃ (ht : IsElement t) (hz : IsElement z),
        p = orderedPair t z ht hz ∧
          t ∈ nXYProduct A A ∧
            ∃ n x y,
              ∃ (hn : n ∈ naturalNumbers) (hx : x ∈ A) (hy : y ∈ A) (hzA : z ∈ A),
                t = nxyTriple A A n x y hn hx hy ∧
                  memRelPair f y z (mem_implies_isElement y A hy) (mem_implies_isElement z A hzA) := by
  rw [mem_natFApplyThirdGraph_iff, natFApplyThirdFormula_iff]
  refine Iff.intro (fun h => h.1) (fun h => ⟨h, ?_⟩)
  obtain ⟨t, z, ht, hz, rfl, _, _, _, _, _, _, _, _, _⟩ := h
  exact isElement_orderedPair t z ht hz

theorem exists_nxyTriple_of_mem_nXY_AA (t : Class) (ht : t ∈ nXYProduct A A) :
    ∃ n x y,
      ∃ (hn : n ∈ naturalNumbers) (hx : x ∈ A) (hy : y ∈ A),
        t = nxyTriple A A n x y hn hx hy := by
  rw [mem_cartesianProduct_iff'] at ht
  obtain ⟨n, inner, _hn, _hin, ht_eq, hnN, hinner⟩ := ht
  rw [mem_cartesianProduct_iff'] at hinner
  obtain ⟨x, y, _hx, _hy, hinner_eq, hxA, hyA⟩ := hinner
  subst ht_eq hinner_eq
  exact ⟨n, x, y, hnN, hxA, hyA, rfl⟩

theorem isFunctionFromInto_natFApplyThirdGraph (A f : Class) (hA : IsElement A) (hf : IsFunctionFromInto f A A) :
    IsFunctionFromInto (natFApplyThirdGraph A f hA hf) (nXYProduct A A) A := by
  constructor
  · intro p hp
    rcases (mem_natFApplyThirdGraph_iff' A f hA hf p).mp hp with
      ⟨t, z, ht, hz, rfl, hNXY, n, x, y, hn, hx, hy, hzA, _, _⟩
    refine ⟨t, z, ht, hz, rfl, hNXY, hzA⟩
  · intro t ht
    obtain ⟨n, x, y, hn, hx, hy, ht_eq⟩ := exists_nxyTriple_of_mem_nXY_AA t ht
    subst ht_eq
    obtain ⟨z, hzA, hzmem⟩ := IsFunctionFromInto.obtain_pair_mem hf hy
    refine ⟨z, hzA, ?_, ?_⟩
    · rw [memRelPair]
      exact (mem_natFApplyThirdGraph_iff' A f hA hf _).mpr
        ⟨nxyTriple A A n x y hn hx hy, z,
          isElement_nxyTriple A A n x y hn hx hy, mem_implies_isElement z A hzA, rfl,
          mem_nxyTriple_in_nXY A A n x y hn hx hy,
          ⟨n, x, y, hn, hx, hy, hzA, rfl, hzmem⟩⟩
    · intro z' hZ' hmem
      rw [memRelPair] at hmem
      rcases (mem_natFApplyThirdGraph_iff' A f hA hf _).mp hmem with
        ⟨t₂, z₂, ht₂, hz₂, heq, _, n₂, x₂, y₂, hn₂, hx₂, hy₂, hzA₂, ht₂_eq, hz₂_mem⟩
      have ⟨et, ezz⟩ := orderedPair_eq_components
        (isElement_nxyTriple A A n x y hn hx hy)
        (mem_implies_isElement z' A hZ') ht₂ hz₂ heq
      subst et
      have htr := (nxyTriple_eq_iff A A n n₂ x x₂ y y₂ hn hn₂ hx hx₂ hy hy₂).mp ht₂_eq
      rcases htr with ⟨rfl, rfl, rfl⟩
      exact ezz.trans (IsFunctionFromInto.unique_output (y := z) (y' := z₂) hf hy hzA hzA₂ hzmem hz₂_mem).symm

noncomputable abbrev recIterPrimIntersect (A c f : Class) (hA : IsElement A) (hc : c ∈ A)
    (hf : IsFunctionFromInto f A A) : Class :=
  primRecIntersect A A (natConstCAGraph A c hA hc) (natFApplyThirdGraph A f hA hf)

theorem isFunctionFromInto_recIterPrimIntersect (A c f : Class) (hA : IsElement A) (hc : c ∈ A)
    (hf : IsFunctionFromInto f A A) :
    IsFunctionFromInto (recIterPrimIntersect A c f hA hc hf) (nXProduct A) A :=
  primRecIntersect_isFunctionFromInto A A (natConstCAGraph A c hA hc) (natFApplyThirdGraph A f hA hf) hA hA
    (isFunctionFromInto_natConstCAGraph A c hA hc) (isFunctionFromInto_natFApplyThirdGraph A f hA hf)

noncomputable def recIterAt (A c f : Class) (hA : IsElement A) (hc : c ∈ A) (hf : IsFunctionFromInto f A A)
    (n : Class) (hn : n ∈ naturalNumbers) : Class :=
  Classical.choose
    (primRec_exists_output A A (natConstCAGraph A c hA hc) (natFApplyThirdGraph A f hA hf) hA hA
      (isFunctionFromInto_natConstCAGraph A c hA hc) (isFunctionFromInto_natFApplyThirdGraph A f hA hf)
      n hn c hc)

theorem recIterAt_mem (A c f : Class) (hA : IsElement A) (hc : c ∈ A) (hf : IsFunctionFromInto f A A)
    (n : Class) (hn : n ∈ naturalNumbers) :
    recIterAt A c f hA hc hf n hn ∈ A := by
  exact (Classical.choose_spec
    (primRec_exists_output A A (natConstCAGraph A c hA hc) (natFApplyThirdGraph A f hA hf) hA hA
      (isFunctionFromInto_natConstCAGraph A c hA hc) (isFunctionFromInto_natFApplyThirdGraph A f hA hf)
      n hn c hc)).1

theorem memPrimRecGraph_recIterAt (A c f : Class) (hA : IsElement A) (hc : c ∈ A) (hf : IsFunctionFromInto f A A)
    (n : Class) (hn : n ∈ naturalNumbers) :
    memPrimRecGraph (recIterPrimIntersect A c f hA hc hf) A A n c (recIterAt A c f hA hc hf n hn) hn hc
      (recIterAt_mem A c f hA hc hf n hn) := by
  exact (Classical.choose_spec
    (primRec_exists_output A A (natConstCAGraph A c hA hc) (natFApplyThirdGraph A f hA hf) hA hA
      (isFunctionFromInto_natConstCAGraph A c hA hc) (isFunctionFromInto_natFApplyThirdGraph A f hA hf)
      n hn c hc)).2

theorem recIterAt_eq_of_nat_eq (A c f : Class) (hA : IsElement A) (hc : c ∈ A) (hf : IsFunctionFromInto f A A)
    {n n' : Class} (hn : n ∈ naturalNumbers) (hn' : n' ∈ naturalNumbers) (h : n = n') :
    recIterAt A c f hA hc hf n hn = recIterAt A c f hA hc hf n' hn' := by
  cases h; rfl

theorem memRelPair_natConstCA (A c : Class) (hA : IsElement A) (hc : c ∈ A) (a : Class) (ha : a ∈ A) :
    memRelPair (natConstCAGraph A c hA hc) a c (mem_implies_isElement a A ha) (mem_implies_isElement c A hc) := by
  rw [memRelPair]
  exact (mem_natConstCAGraph_iff' A c hA hc _).mpr ⟨a, ha, rfl⟩

theorem memRelPair_natFApplyThird (A f : Class) (hA : IsElement A) (hf : IsFunctionFromInto f A A)
    (n : Class) (hn : n ∈ naturalNumbers) (c : Class) (hc : c ∈ A) (y : Class) (hy : y ∈ A)
    (z : Class) (hzA : z ∈ A)
    (hzmem : memRelPair f y z (mem_implies_isElement y A hy) (mem_implies_isElement z A hzA)) :
    memRelPair (natFApplyThirdGraph A f hA hf) (nxyTriple A A n c y hn hc hy) z
      (isElement_nxyTriple A A n c y hn hc hy) (mem_implies_isElement z A hzA) := by
  rw [memRelPair]
  exact (mem_natFApplyThirdGraph_iff' A f hA hf _).mpr
    ⟨nxyTriple A A n c y hn hc hy, z,
      isElement_nxyTriple A A n c y hn hc hy, mem_implies_isElement z A hzA, rfl,
      mem_nxyTriple_in_nXY A A n c y hn hc hy, ⟨n, c, y, hn, hc, hy, hzA, rfl, hzmem⟩⟩

theorem recIterAt_zero (A c f : Class) (hA : IsElement A) (hc : c ∈ A) (hf : IsFunctionFromInto f A A) :
    recIterAt A c f hA hc hf emptyClass emptyClass_mem_naturalNumbers = c := by
  have hmem := memPrimRecGraph_recIterAt A c f hA hc hf emptyClass emptyClass_mem_naturalNumbers
  have hcc := memRelPair_natConstCA A c hA hc c hc
  have hmem_c :=
    (memPrimRecGraph_iff (recIterPrimIntersect A c f hA hc hf) A A emptyClass c c emptyClass_mem_naturalNumbers
        hc hc).mpr
      ((primRecIntersect_recursionClosed A A (natConstCAGraph A c hA hc) (natFApplyThirdGraph A f hA hf) hA hA
          (isFunctionFromInto_natConstCAGraph A c hA hc) (isFunctionFromInto_natFApplyThirdGraph A f hA hf)).2.1
        c hc c hc hcc)
  exact primRec_unique_at_zero A A (natConstCAGraph A c hA hc) (natFApplyThirdGraph A f hA hf) hA hA
    (isFunctionFromInto_natConstCAGraph A c hA hc) (isFunctionFromInto_natFApplyThirdGraph A f hA hf)
    c hc (recIterAt A c f hA hc hf emptyClass emptyClass_mem_naturalNumbers) c
    (recIterAt_mem A c f hA hc hf emptyClass emptyClass_mem_naturalNumbers) hc hmem hmem_c

theorem recIterAt_succ (A c f : Class) (hA : IsElement A) (hc : c ∈ A) (hf : IsFunctionFromInto f A A)
    (n : Class) (hn : n ∈ naturalNumbers) (z : Class) (hzA : z ∈ A)
    (hzmem : memRelPair f (recIterAt A c f hA hc hf n hn) z
      (mem_implies_isElement (recIterAt A c f hA hc hf n hn) A (recIterAt_mem A c f hA hc hf n hn))
      (mem_implies_isElement z A hzA)) :
    recIterAt A c f hA hc hf (succMk n (isElement_of_mem_naturalNumbers hn)) (succMk_mem_naturalNumbers hn) = z := by
  have hbase := memPrimRecGraph_recIterAt A c f hA hc hf n hn
  have hg := memRelPair_natFApplyThird A f hA hf n hn c hc (recIterAt A c f hA hc hf n hn)
      (recIterAt_mem A c f hA hc hf n hn) z hzA hzmem
  have hsucc :=
    (primRecIntersect_recursionClosed A A (natConstCAGraph A c hA hc) (natFApplyThirdGraph A f hA hf) hA hA
        (isFunctionFromInto_natConstCAGraph A c hA hc) (isFunctionFromInto_natFApplyThirdGraph A f hA hf)).2.2
      n hn c hc (recIterAt A c f hA hc hf n hn) (recIterAt_mem A c f hA hc hf n hn) hbase z hzA hg
  have hmem_succ :=
    (memPrimRecGraph_iff (recIterPrimIntersect A c f hA hc hf) A A
        (succMk n (isElement_of_mem_naturalNumbers hn)) c z (succMk_mem_naturalNumbers hn) hc hzA).mp hsucc
  have hmem_choose :=
    (memPrimRecGraph_iff (recIterPrimIntersect A c f hA hc hf) A A
        (succMk n (isElement_of_mem_naturalNumbers hn)) c
        (recIterAt A c f hA hc hf (succMk n (isElement_of_mem_naturalNumbers hn)) (succMk_mem_naturalNumbers hn))
        (succMk_mem_naturalNumbers hn) hc
        (recIterAt_mem A c f hA hc hf (succMk n (isElement_of_mem_naturalNumbers hn)) (succMk_mem_naturalNumbers hn))).mp
      (memPrimRecGraph_recIterAt A c f hA hc hf (succMk n (isElement_of_mem_naturalNumbers hn)) (succMk_mem_naturalNumbers hn))
  exact primRec_unique_output A A (natConstCAGraph A c hA hc) (natFApplyThirdGraph A f hA hf) hA hA
    (isFunctionFromInto_natConstCAGraph A c hA hc) (isFunctionFromInto_natFApplyThirdGraph A f hA hf)
    (succMk n (isElement_of_mem_naturalNumbers hn)) (succMk_mem_naturalNumbers hn) c hc
    (recIterAt A c f hA hc hf (succMk n (isElement_of_mem_naturalNumbers hn)) (succMk_mem_naturalNumbers hn)) z
    (recIterAt_mem A c f hA hc hf (succMk n (isElement_of_mem_naturalNumbers hn)) (succMk_mem_naturalNumbers hn)) hzA
    hmem_choose hmem_succ

theorem memRelPair_f_recIter_succ (A c f : Class) (hA : IsElement A) (hc : c ∈ A) (hf : IsFunctionFromInto f A A)
    (n : Class) (hn : n ∈ naturalNumbers) :
    memRelPair f (recIterAt A c f hA hc hf n hn)
        (recIterAt A c f hA hc hf (succMk n (isElement_of_mem_naturalNumbers hn)) (succMk_mem_naturalNumbers hn))
      (mem_implies_isElement (recIterAt A c f hA hc hf n hn) A (recIterAt_mem A c f hA hc hf n hn))
      (mem_implies_isElement
        (recIterAt A c f hA hc hf (succMk n (isElement_of_mem_naturalNumbers hn)) (succMk_mem_naturalNumbers hn)) A
        (recIterAt_mem A c f hA hc hf (succMk n (isElement_of_mem_naturalNumbers hn)) (succMk_mem_naturalNumbers hn))) := by
  obtain ⟨z, hzA, hzmem⟩ := IsFunctionFromInto.obtain_pair_mem hf (recIterAt_mem A c f hA hc hf n hn)
  simpa [recIterAt_succ A c f hA hc hf n hn z hzA hzmem] using hzmem

/-! ### Graph of `n ↦ recIterAt n` (domain `ℕ`, codomain `A`) -/

def recIterNatEmbeddingFormula (A c f : Class) (hA : IsElement A) (hc : c ∈ A) (hf : IsFunctionFromInto f A A)
    (v : Fin 1 → Class) : Prop :=
  ∃ n, ∃ (hn : n ∈ naturalNumbers),
    v 0 = orderedPair n (recIterAt A c f hA hc hf n hn) (isElement_of_mem_naturalNumbers hn)
      (mem_implies_isElement (recIterAt A c f hA hc hf n hn) A (recIterAt_mem A c f hA hc hf n hn))

noncomputable def recIterNatEmbeddingGraph (A c f : Class) (hA : IsElement A) (hc : c ∈ A)
    (hf : IsFunctionFromInto f A A) : Class :=
  Classical.choose
    (schemaOfClassComprehension (n := 0) (recIterNatEmbeddingFormula A c f hA hc hf) Fin.elim0)

theorem mem_recIterNatEmbeddingGraph_iff (A c f : Class) (hA : IsElement A) (hc : c ∈ A)
    (hf : IsFunctionFromInto f A A) (p : Class) :
    p ∈ recIterNatEmbeddingGraph A c f hA hc hf ↔
      recIterNatEmbeddingFormula A c f hA hc hf (Fin.cases p Fin.elim0) ∧ IsElement p :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0) (recIterNatEmbeddingFormula A c f hA hc hf) Fin.elim0) p

theorem mem_recIterNatEmbeddingGraph_iff' (A c f : Class) (hA : IsElement A) (hc : c ∈ A)
    (hf : IsFunctionFromInto f A A) (p : Class) :
    p ∈ recIterNatEmbeddingGraph A c f hA hc hf ↔
      ∃ n, ∃ (hn : n ∈ naturalNumbers),
        p = orderedPair n (recIterAt A c f hA hc hf n hn) (isElement_of_mem_naturalNumbers hn)
          (mem_implies_isElement (recIterAt A c f hA hc hf n hn) A (recIterAt_mem A c f hA hc hf n hn)) := by
  rw [mem_recIterNatEmbeddingGraph_iff]
  simp only [recIterNatEmbeddingFormula, Fin.cases]
  refine Iff.intro (fun ⟨h, _⟩ => h) (fun ⟨n, hn, heq⟩ =>
    ⟨⟨n, hn, heq⟩, heq ▸ isElement_orderedPair n (recIterAt A c f hA hc hf n hn)
      (isElement_of_mem_naturalNumbers hn)
      (mem_implies_isElement (recIterAt A c f hA hc hf n hn) A (recIterAt_mem A c f hA hc hf n hn))⟩)

theorem mem_recIterNatEmbeddingGraph_pair (A c f : Class) (hA : IsElement A) (hc : c ∈ A)
    (hf : IsFunctionFromInto f A A) (n : Class) (hn : n ∈ naturalNumbers) :
    orderedPair n (recIterAt A c f hA hc hf n hn) (isElement_of_mem_naturalNumbers hn)
        (mem_implies_isElement (recIterAt A c f hA hc hf n hn) A (recIterAt_mem A c f hA hc hf n hn)) ∈
      recIterNatEmbeddingGraph A c f hA hc hf := by
  rw [mem_recIterNatEmbeddingGraph_iff']
  exact ⟨n, hn, rfl⟩

theorem isFunctionFromInto_recIterNatEmbeddingGraph (A c f : Class) (hA : IsElement A) (hc : c ∈ A)
    (hf : IsFunctionFromInto f A A) :
    IsFunctionFromInto (recIterNatEmbeddingGraph A c f hA hc hf) naturalNumbers A := by
  constructor
  · intro p hp
    rcases (mem_recIterNatEmbeddingGraph_iff' A c f hA hc hf p).mp hp with ⟨n, hn, rfl⟩
    refine ⟨n, recIterAt A c f hA hc hf n hn, isElement_of_mem_naturalNumbers hn,
      mem_implies_isElement (recIterAt A c f hA hc hf n hn) A (recIterAt_mem A c f hA hc hf n hn), rfl, hn,
      recIterAt_mem A c f hA hc hf n hn⟩
  · intro n hn
    refine ⟨recIterAt A c f hA hc hf n hn, recIterAt_mem A c f hA hc hf n hn, ?_, ?_⟩
    · rw [memRelPair]
      exact (mem_recIterNatEmbeddingGraph_iff' A c f hA hc hf _).mpr ⟨n, hn, rfl⟩
    · intro y' hY' hmem'
      rw [memRelPair] at hmem'
      rcases (mem_recIterNatEmbeddingGraph_iff' A c f hA hc hf _).mp hmem' with ⟨n₂, hn₂, heq⟩
      have ⟨en, ey⟩ :=
        orderedPair_eq_components (isElement_of_mem_naturalNumbers hn)
          (mem_implies_isElement y' A hY')
          (isElement_of_mem_naturalNumbers hn₂)
          (mem_implies_isElement (recIterAt A c f hA hc hf n₂ hn₂) A (recIterAt_mem A c f hA hc hf n₂ hn₂)) heq
      subst en
      exact ey.trans (recIterAt_eq_of_nat_eq A c f hA hc hf hn₂ hn rfl).symm

end MkLib
