/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/yv7b2chTSeraMeXN_Qo36

  Coverage failed. The node states the two recursion equations for h. The main declaration
  concludes only that the intersection is a function from N times X to Y. The node states that
  this function is unique. No declaration states that any two functions satisfying the equations
  are equal. The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Axioms.Extensionality
import MkLib.SetTheory.Axioms.SchemaOfClassComprehension
import MkLib.SetTheory.Definitions.Recursion.PrimRecEncoding
import MkLib.SetTheory.Definitions.Recursion.RecursionClosedClass
import MkLib.SetTheory.Definitions.Numbers.NaturalNumber
import MkLib.SetTheory.Theorems.SuccessorInjectiveOnNaturalNumbers
import MkLib.SetTheory.Theorems.ZeroIsNotASuccessor
import MkLib.SetTheory.Definitions.Functions.FunctionFromInto
import MkLib.SetTheory.Definitions.PairsAndProducts.MemRelPair
import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Definitions.Classes.Complement
import MkLib.SetTheory.Definitions.PairsAndProducts.PairClass
import MkLib.SetTheory.Definitions.PairsAndProducts.CartesianProduct
import MkLib.SetTheory.Definitions.Classes.ArbitraryIntersection
import MkLib.SetTheory.Definitions.Relations.RelationFrom

namespace MkLib

/-- Intersection of all recursion-closed graphs for `(f,g)`. -/
noncomputable def primRecIntersect (X Y f g : Class) : Class :=
  arbitraryInter (fun H => IsRecursionClosed X Y f g H) id

theorem isRelationFrom_nXYGraph (X Y : Class) : IsRelationFrom (nXYGraph X Y) (nXProduct X) Y := by
  intro p hp
  exact hp

theorem ambient_recursionClosed (X Y f g : Class) (_hX : IsElement X) (_hY : IsElement Y)
    (_hf : IsFunctionFromInto f X Y) (_hg : IsFunctionFromInto g (nXYProduct X Y) Y) :
    IsRecursionClosed X Y f g (nXYGraph X Y) := by
  refine ⟨isRelationFrom_nXYGraph X Y, ?_, ?_⟩
  · intro x hXx y hYy hfy
    rw [memPrimRecGraph_iff _ _ _ emptyClass x y emptyClass_mem_naturalNumbers hXx hYy]
    exact (mem_primRecGraphPair_iff X Y _).mpr
      ⟨emptyClass, x, y, emptyClass_mem_naturalNumbers, hXx, hYy, rfl⟩
  · intro n hn x hXx y hYy _ w hWw _hgw
    refine (memPrimRecGraph_iff _ _ _ (succMk n (isElement_of_mem_naturalNumbers hn)) x w (succMk_mem_naturalNumbers hn) hXx hWw).mpr
      ((mem_primRecGraphPair_iff X Y _).mpr
        ⟨succMk n (isElement_of_mem_naturalNumbers hn), x, w, succMk_mem_naturalNumbers hn, hXx, hWw, rfl⟩)

theorem mem_primRecIntersect_iff (X Y f g p : Class) :
    p ∈ primRecIntersect X Y f g ↔
      (∀ H, IsRecursionClosed X Y f g H → p ∈ H) ∧ IsElement p := by
  simpa [primRecIntersect] using mem_arbitraryInter_iff' (fun H => IsRecursionClosed X Y f g H) id p

theorem primRecIntersect_recursionClosed (X Y f g : Class) (hX : IsElement X) (hY : IsElement Y)
    (hf : IsFunctionFromInto f X Y) (hg : IsFunctionFromInto g (nXYProduct X Y) Y) :
    IsRecursionClosed X Y f g (primRecIntersect X Y f g) := by
  have hamb := ambient_recursionClosed X Y f g hX hY hf hg
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    have hp' := (mem_primRecIntersect_iff X Y f g p).mp hp
    exact hp'.1 (nXYGraph X Y) hamb
  · intro x hXx y hYy hfy
    refine (mem_primRecIntersect_iff X Y f g _).mpr ?_
    refine ⟨?_, isElement_primRecGraphPair X Y emptyClass x y emptyClass_mem_naturalNumbers hXx hYy⟩
    · intro H hH
      exact hH.2.1 x hXx y hYy hfy
  · intro n hn x hXx y hYy hmem w hWw hgw
    refine (mem_primRecIntersect_iff X Y f g _).mpr ?_
    refine ⟨?_, isElement_primRecGraphPair X Y (succMk n (isElement_of_mem_naturalNumbers hn)) x w
      (succMk_mem_naturalNumbers hn) hXx hWw⟩
    · intro H hH
      have hpair_in :
          primRecGraphPair X Y n x y hn hXx hYy ∈ primRecIntersect X Y f g :=
        (memPrimRecGraph_iff _ _ _ n x y hn hXx hYy).mp hmem
      have hall := (mem_primRecIntersect_iff X Y f g (primRecGraphPair X Y n x y hn hXx hYy)).mp hpair_in |>.1
      have hy_mem : memPrimRecGraph H X Y n x y hn hXx hYy := hall H hH
      exact hH.2.2 n hn x hXx y hYy hy_mem w hWw hgw

/-!
### `H''` (pairs in `h` that are either past zero, or agree with `f` at zero)
-/

def primRecHPrimePrimeFormula (v : Fin 5 → Class) : Prop :=
  v 0 ∈ v 4 ∧
    ∃ (n : Class) (x : Class) (y : Class) (hn : n ∈ naturalNumbers) (hx : x ∈ v 1) (hy : y ∈ v 2),
      v 0 = primRecGraphPair (v 1) (v 2) n x y hn hx hy ∧
        (n ≠ emptyClass ∨
          memRelPair (v 3) x y (mem_implies_isElement x (v 1) hx) (mem_implies_isElement y (v 2) hy))

def primRecHPrimePrimeParams (X Y f h : Class) : Fin 4 → Class :=
  fun i => match i with | 0 => X | 1 => Y | 2 => f | 3 => h

theorem primRecHPrimePrimeFormula_iff (X Y f h p : Class) :
    primRecHPrimePrimeFormula (Fin.cases p (primRecHPrimePrimeParams X Y f h)) ↔
      p ∈ h ∧
        ∃ (n : Class) (x : Class) (y : Class) (hn : n ∈ naturalNumbers) (hx : x ∈ X) (hy : y ∈ Y),
          p = primRecGraphPair X Y n x y hn hx hy ∧
            (n ≠ emptyClass ∨
              memRelPair f x y (mem_implies_isElement x X hx) (mem_implies_isElement y Y hy)) := by
  simp only [primRecHPrimePrimeFormula, primRecHPrimePrimeParams, Fin.cases]
  rfl

noncomputable def primRecHPrimePrime (X Y f h : Class) (_hX : IsElement X) (_hY : IsElement Y) : Class :=
  Classical.choose
    (schemaOfClassComprehension (n := 4) primRecHPrimePrimeFormula (primRecHPrimePrimeParams X Y f h))

theorem mem_primRecHPrimePrime_iff (X Y f h : Class) (_hX : IsElement X) (_hY : IsElement Y) (p : Class) :
    p ∈ primRecHPrimePrime X Y f h _hX _hY ↔
      primRecHPrimePrimeFormula (Fin.cases p (primRecHPrimePrimeParams X Y f h)) ∧ IsElement p :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 4) primRecHPrimePrimeFormula (primRecHPrimePrimeParams X Y f h)) p

theorem mem_primRecHPrimePrime_iff' (X Y f h : Class) (hX : IsElement X) (hY : IsElement Y) (p : Class) :
    p ∈ primRecHPrimePrime X Y f h hX hY ↔
      p ∈ h ∧
        ∃ (n : Class) (x : Class) (y : Class) (hn : n ∈ naturalNumbers) (hx : x ∈ X) (hy : y ∈ Y),
          p = primRecGraphPair X Y n x y hn hx hy ∧
            (n ≠ emptyClass ∨
              memRelPair f x y (mem_implies_isElement x X hx) (mem_implies_isElement y Y hy)) := by
  rw [mem_primRecHPrimePrime_iff, primRecHPrimePrimeFormula_iff]
  constructor
  · rintro ⟨hform, _⟩
    exact hform
  · intro hform
    refine ⟨hform, ?_⟩
    rcases hform with ⟨_hp_in, n, x, y, hn, hx, hy, heq, _hor⟩
    rw [heq]
    exact isElement_primRecGraphPair X Y n x y hn hx hy

theorem mem_primRecHPrimePrime_isElement (X Y f h : Class) (hX : IsElement X) (hY : IsElement Y) (p : Class)
    (hp : p ∈ primRecHPrimePrime X Y f h hX hY) : IsElement p := by
  exact (mem_primRecHPrimePrime_iff X Y f h hX hY p).mp hp |>.2

theorem primRecHPrimePrime_subset (X Y f h : Class) (hX : IsElement X) (hY : IsElement Y) :
    primRecHPrimePrime X Y f h hX hY ⊆ h := by
  intro p hp
  exact (mem_primRecHPrimePrime_iff' X Y f h hX hY p).mp hp |>.1

theorem primRecHPrimePrime_recursionClosed (X Y f g h : Class) (hX : IsElement X) (hY : IsElement Y)
    (_hf : IsFunctionFromInto f X Y) (_hg : IsFunctionFromInto g (nXYProduct X Y) Y)
    (hh : IsRecursionClosed X Y f g h) :
    IsRecursionClosed X Y f g (primRecHPrimePrime X Y f h hX hY) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    rcases (mem_primRecHPrimePrime_iff' X Y f h hX hY p).mp hp with ⟨hp_in_h, _⟩
    exact hh.1 hp_in_h
  · intro x hXx y hYy hfy
    refine (memPrimRecGraph_iff _ _ _ emptyClass x y emptyClass_mem_naturalNumbers hXx hYy).mpr
      ?_
    refine (mem_primRecHPrimePrime_iff' X Y f h hX hY _).mpr ?_
    refine ⟨hh.2.1 x hXx y hYy hfy, emptyClass, x, y, emptyClass_mem_naturalNumbers, hXx, hYy, rfl, Or.inr hfy⟩
  · intro n hn x hXx y hYy hmem w hWw hgw
    rw [memPrimRecGraph_iff _ _ _ n x y hn hXx hYy] at hmem
    rcases (mem_primRecHPrimePrime_iff' X Y f h hX hY (primRecGraphPair X Y n x y hn hXx hYy)).mp hmem with
      ⟨hp_in_h, n', x', y', hn', hx', hy', hp_eq, _hor⟩
    have ⟨en, ex, ey⟩ :=
      (primRecGraphPair_eq_iff X Y _ _ _ _ _ _ _ _ _ _ _ _).mp hp_eq
    subst en ex ey
    have hpair_in_h : primRecGraphPair X Y n x y hn hXx hYy ∈ h := by
      rw [← hp_eq]
      exact hp_in_h
    have hbase : memPrimRecGraph h X Y n x y hn hXx hYy :=
      (memPrimRecGraph_iff _ _ _ n x y hn hXx hYy).mpr hpair_in_h
    have hsucc := hh.2.2 n hn x hXx y hYy hbase w hWw hgw
    refine (memPrimRecGraph_iff _ _ _ (succMk n (isElement_of_mem_naturalNumbers hn)) x w (succMk_mem_naturalNumbers hn) hXx hWw).mpr ?_
    refine (mem_primRecHPrimePrime_iff' X Y f h hX hY _).mpr ?_
    refine
      ⟨(memPrimRecGraph_iff _ _ _ (succMk n (isElement_of_mem_naturalNumbers hn)) x w
          (succMk_mem_naturalNumbers hn) hXx hWw).mp hsucc,
        succMk n (isElement_of_mem_naturalNumbers hn), x, w, succMk_mem_naturalNumbers hn, hXx, hWw, rfl,
        Or.inl (emptyClass_ne_succMk n (isElement_of_mem_naturalNumbers hn))⟩

theorem subset_primRecIntersect_of_recursionClosed (X Y f g K : Class)
    (hK : IsRecursionClosed X Y f g K) :
    primRecIntersect X Y f g ⊆ K := by
  intro z hz
  exact (mem_primRecIntersect_iff X Y f g z).mp hz |>.1 K hK

theorem primRecHPrimePrime_subset_primRecIntersect (X Y f g : Class) (hX : IsElement X) (hY : IsElement Y) :
    primRecHPrimePrime X Y f (primRecIntersect X Y f g) hX hY ⊆ primRecIntersect X Y f g := by
  intro p hp
  exact (mem_primRecHPrimePrime_iff' X Y f (primRecIntersect X Y f g) hX hY p).mp hp |>.1

theorem primRecIntersect_eq_primRecHPrimePrime (X Y f g : Class) (hX : IsElement X) (hY : IsElement Y)
    (hf : IsFunctionFromInto f X Y) (hg : IsFunctionFromInto g (nXYProduct X Y) Y) :
    primRecIntersect X Y f g = primRecHPrimePrime X Y f (primRecIntersect X Y f g) hX hY := by
  apply extensionality
  intro z
  constructor
  · intro hz
    have hsub :=
      subset_primRecIntersect_of_recursionClosed X Y f g (primRecHPrimePrime X Y f (primRecIntersect X Y f g) hX hY)
        (primRecHPrimePrime_recursionClosed X Y f g (primRecIntersect X Y f g) hX hY hf hg
          (primRecIntersect_recursionClosed X Y f g hX hY hf hg))
    exact hsub z hz
  · intro hz
    exact primRecHPrimePrime_subset_primRecIntersect X Y f g hX hY z hz

theorem primRec_unique_at_zero (X Y f g : Class) (hX : IsElement X) (hY : IsElement Y)
    (hf : IsFunctionFromInto f X Y) (hg : IsFunctionFromInto g (nXYProduct X Y) Y)
    (x : Class) (hXx : x ∈ X) (y₁ y₂ : Class) (hY₁ : y₁ ∈ Y) (hY₂ : y₂ ∈ Y)
    (h₁ : memPrimRecGraph (primRecIntersect X Y f g) X Y emptyClass x y₁ emptyClass_mem_naturalNumbers hXx hY₁)
    (h₂ : memPrimRecGraph (primRecIntersect X Y f g) X Y emptyClass x y₂ emptyClass_mem_naturalNumbers hXx hY₂) :
    y₁ = y₂ := by
  have heq :=
    primRecIntersect_eq_primRecHPrimePrime X Y f g hX hY hf hg
  have hy₁ : memRelPair f x y₁ (mem_implies_isElement x X hXx) (mem_implies_isElement y₁ Y hY₁) := by
    have hmem : primRecGraphPair X Y emptyClass x y₁ emptyClass_mem_naturalNumbers hXx hY₁ ∈ primRecHPrimePrime X Y f (primRecIntersect X Y f g) hX hY := by
      rw [← heq]
      exact (memPrimRecGraph_iff _ _ _ emptyClass x y₁ emptyClass_mem_naturalNumbers hXx hY₁).mp h₁
    have hiff := (mem_primRecHPrimePrime_iff' X Y f (primRecIntersect X Y f g) hX hY _).mp hmem
    rcases hiff with ⟨_, n', x', y', hn', hx', hy', hp_eq, hor⟩
    have hcomps :=
      (primRecGraphPair_eq_iff X Y emptyClass n' x x' y₁ y' emptyClass_mem_naturalNumbers hn' hXx hx' hY₁ hy').mp
        hp_eq
    rcases hcomps with ⟨rfl, rfl, rfl⟩
    cases hor with
    | inl hne => exact absurd rfl hne
    | inr hfy => exact hfy
  have hy₂ : memRelPair f x y₂ (mem_implies_isElement x X hXx) (mem_implies_isElement y₂ Y hY₂) := by
    have hmem : primRecGraphPair X Y emptyClass x y₂ emptyClass_mem_naturalNumbers hXx hY₂ ∈ primRecHPrimePrime X Y f (primRecIntersect X Y f g) hX hY := by
      rw [← heq]
      exact (memPrimRecGraph_iff _ _ _ emptyClass x y₂ emptyClass_mem_naturalNumbers hXx hY₂).mp h₂
    have hiff := (mem_primRecHPrimePrime_iff' X Y f (primRecIntersect X Y f g) hX hY _).mp hmem
    rcases hiff with ⟨_, n', x', y', hn', hx', hy', hp_eq, hor⟩
    have hcomps :=
      (primRecGraphPair_eq_iff X Y emptyClass n' x x' y₂ y' emptyClass_mem_naturalNumbers hn' hXx hx' hY₂ hy').mp
        hp_eq
    rcases hcomps with ⟨rfl, rfl, rfl⟩
    cases hor with
    | inl hne => exact absurd rfl hne
    | inr hfy => exact hfy
  exact IsFunctionFromInto.unique_output hf hXx hY₁ hY₂ hy₁ hy₂

theorem primRec_exists_output (X Y f g : Class) (hX : IsElement X) (hY : IsElement Y)
    (hf : IsFunctionFromInto f X Y) (hg : IsFunctionFromInto g (nXYProduct X Y) Y)
    (n : Class) (hn : n ∈ naturalNumbers) (x : Class) (hXx : x ∈ X) :
    ∃ y, ∃ hY : y ∈ Y, memPrimRecGraph (primRecIntersect X Y f g) X Y n x y hn hXx hY := by
  have hind :=
    natural_induction
      (P := fun k =>
        ∀ (hk : k ∈ naturalNumbers) (x : Class) (hXx : x ∈ X),
          ∃ y, ∃ hY : y ∈ Y, memPrimRecGraph (primRecIntersect X Y f g) X Y k x y hk hXx hY)
      (by
        intro hk x hXx
        obtain ⟨y, hYy, hmemf⟩ := IsFunctionFromInto.obtain_pair_mem hf hXx
        refine ⟨y, hYy, ?_⟩
        rw [memPrimRecGraph_iff _ _ _ emptyClass x y emptyClass_mem_naturalNumbers hXx hYy]
        refine (mem_primRecIntersect_iff X Y f g _).mpr ?_
        refine ⟨?_, isElement_primRecGraphPair X Y emptyClass x y emptyClass_mem_naturalNumbers hXx hYy⟩
        · intro H hH
          exact hH.2.1 x hXx y hYy hmemf)
      (by
        intro n hn ih _hk_succ x hXx
        obtain ⟨y, hYy, hy_mem⟩ := ih hn x hXx
        obtain ⟨w, hWw, hgw⟩ :=
          IsFunctionFromInto.obtain_pair_mem hg
            (show nxyTriple X Y n x y hn hXx hYy ∈ nXYProduct X Y from
              mem_nxyTriple_in_nXY X Y n x y hn hXx hYy)
        refine ⟨w, hWw, ?_⟩
        have hbase : memPrimRecGraph (primRecIntersect X Y f g) X Y n x y hn hXx hYy := hy_mem
        exact (primRecIntersect_recursionClosed X Y f g hX hY hf hg).2.2 n hn x hXx y hYy hbase w hWw hgw)
  exact hind n hn hn x hXx

/-- Step from `succ k` to predecessor, assuming uniqueness of outputs at stage `k` on the same `x`. -/
theorem primRec_mem_succ_implies_pred_aux (X Y f g : Class) (hX : IsElement X) (hY : IsElement Y)
    (hf : IsFunctionFromInto f X Y) (hg : IsFunctionFromInto g (nXYProduct X Y) Y)
    (k : Class) (hk : k ∈ naturalNumbers) (x : Class) (hXx : x ∈ X)
    (huniqueness_at_k :
      ∀ (y₁ y₂ : Class) (hY₁ : y₁ ∈ Y) (hY₂ : y₂ ∈ Y),
        memPrimRecGraph (primRecIntersect X Y f g) X Y k x y₁ hk hXx hY₁ →
          memPrimRecGraph (primRecIntersect X Y f g) X Y k x y₂ hk hXx hY₂ → y₁ = y₂)
    (w : Class) (hW : w ∈ Y)
    (hsucc : memPrimRecGraph (primRecIntersect X Y f g) X Y (succMk k (isElement_of_mem_naturalNumbers hk)) x w
      (succMk_mem_naturalNumbers hk) hXx hW) :
    ∃ y, ∃ hY : y ∈ Y,
      memPrimRecGraph (primRecIntersect X Y f g) X Y k x y hk hXx hY ∧
        memRelPair g (nxyTriple X Y k x y hk hXx hY) w (isElement_nxyTriple X Y k x y hk hXx hY)
          (mem_implies_isElement w Y hW) := by
  obtain ⟨yp, hYp, hyp_mem⟩ := primRec_exists_output X Y f g hX hY hf hg k hk x hXx
  obtain ⟨w_can, hW_can, hwg⟩ :=
    IsFunctionFromInto.obtain_pair_mem hg
      (show nxyTriple X Y k x yp hk hXx hYp ∈ nXYProduct X Y from
        mem_nxyTriple_in_nXY X Y k x yp hk hXx hYp)
  by_cases hww : w = w_can
  · subst hww
    refine ⟨yp, hYp, hyp_mem, hwg⟩
  · let bad :=
      primRecGraphPair X Y (succMk k (isElement_of_mem_naturalNumbers hk)) x w (succMk_mem_naturalNumbers hk)
        hXx hW
    let hbad :=
      isElement_primRecGraphPair X Y (succMk k (isElement_of_mem_naturalNumbers hk)) x w
        (succMk_mem_naturalNumbers hk) hXx hW
    let exc := pairClass bad bad
    let S := primRecIntersect X Y f g \ exc
    have hsucc' :=
      (memPrimRecGraph_iff (primRecIntersect X Y f g) X Y
          (succMk k (isElement_of_mem_naturalNumbers hk)) x w (succMk_mem_naturalNumbers hk) hXx hW).mp
        hsucc
    have hS : IsRecursionClosed X Y f g S := by
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        exact (primRecIntersect_recursionClosed X Y f g hX hY hf hg).1 ((mem_sdiff_iff' _ _ _).mp hp |>.1)
      · intro x₀ hX₀ y₀ hY₀ hfy
        have hmem :=
          (primRecIntersect_recursionClosed X Y f g hX hY hf hg).2.1 x₀ hX₀ y₀ hY₀ hfy
        refine (memPrimRecGraph_iff S X Y emptyClass x₀ y₀ emptyClass_mem_naturalNumbers hX₀ hY₀).mpr
          ?_
        refine (mem_sdiff_iff' _ _ _).mpr
          ⟨(memPrimRecGraph_iff (primRecIntersect X Y f g) X Y emptyClass x₀ y₀
              emptyClass_mem_naturalNumbers hX₀ hY₀).mp hmem, ?_⟩
        intro habs
        rw [mem_pairClass_iff' bad bad] at habs
        rcases habs with heq | heq <;> (
          have hneq :=
            (primRecGraphPair_eq_iff X Y emptyClass (succMk k (isElement_of_mem_naturalNumbers hk)) x₀ x
                y₀ w emptyClass_mem_naturalNumbers (succMk_mem_naturalNumbers hk) hX₀ hXx hY₀ hW).mp heq
          exact absurd (Eq.symm hneq.1) (emptyClass_ne_succMk k (isElement_of_mem_naturalNumbers hk)))
      · intro n hn x₁ hXx₁ y₁ hYy₁ hmem_S w' hW' hgw'
        have hmem_prim : memPrimRecGraph (primRecIntersect X Y f g) X Y n x₁ y₁ hn hXx₁ hYy₁ := by
          refine (memPrimRecGraph_iff _ _ _ n x₁ y₁ hn hXx₁ hYy₁).mpr ?_
          exact (mem_sdiff_iff' _ _ _).mp
            ((memPrimRecGraph_iff _ _ _ n x₁ y₁ hn hXx₁ hYy₁).mp hmem_S) |>.1
        have hsucc_mem :=
          (primRecIntersect_recursionClosed X Y f g hX hY hf hg).2.2 n hn x₁ hXx₁ y₁ hYy₁ hmem_prim w'
            hW' hgw'
        refine (memPrimRecGraph_iff S X Y (succMk n (isElement_of_mem_naturalNumbers hn)) x₁ w'
            (succMk_mem_naturalNumbers hn) hXx₁ hW').mpr ?_
        refine (mem_sdiff_iff' _ _ _).mpr
          ⟨(memPrimRecGraph_iff (primRecIntersect X Y f g) X Y
                (succMk n (isElement_of_mem_naturalNumbers hn)) x₁ w' (succMk_mem_naturalNumbers hn) hXx₁ hW').mp
              hsucc_mem,
            ?_⟩
        intro habs
        rw [mem_pairClass_iff' bad bad] at habs
        rcases habs with heq | heq
        · have hcomp :=
            (primRecGraphPair_eq_iff X Y (succMk n (isElement_of_mem_naturalNumbers hn))
                (succMk k (isElement_of_mem_naturalNumbers hk)) x₁ x w' w (succMk_mem_naturalNumbers hn)
                (succMk_mem_naturalNumbers hk) hXx₁ hXx hW' hW).mp heq
          rcases hcomp with ⟨hsucc_eq, hxeq, hweq⟩
          have hn_eq : n = k := succMk_injective_on_naturalNumbers hn hk hsucc_eq
          have hmem_k_y₁ :
              memPrimRecGraph (primRecIntersect X Y f g) X Y k x y₁ hk hXx hYy₁ := by
            have hmem :=
              (memPrimRecGraph_iff (primRecIntersect X Y f g) X Y n x₁ y₁ hn hXx₁ hYy₁).mp
                ((mem_sdiff_iff' _ _ _).mp
                  ((memPrimRecGraph_iff S X Y n x₁ y₁ hn hXx₁ hYy₁).mp hmem_S) |>.1)
            simpa [hn_eq, hxeq] using hmem
          have hy_eq : y₁ = yp :=
            huniqueness_at_k y₁ yp hYy₁ hYp hmem_k_y₁ hyp_mem
          have htriple :
              nxyTriple X Y n x₁ y₁ hn hXx₁ hYy₁ = nxyTriple X Y k x yp hk hXx hYp := by
            simp [hn_eq, hxeq, hy_eq]
          have hgw'' : memRelPair g (nxyTriple X Y k x yp hk hXx hYp) w'
              (isElement_nxyTriple X Y k x yp hk hXx hYp) (mem_implies_isElement w' Y hW') := by
            simpa [htriple] using hgw'
          have hwu : w' = w_can :=
            IsFunctionFromInto.unique_output hg
              (show nxyTriple X Y k x yp hk hXx hYp ∈ nXYProduct X Y from
                mem_nxyTriple_in_nXY X Y k x yp hk hXx hYp)
              hW' hW_can hgw'' hwg
          rw [hwu] at hweq
          exact hww hweq.symm
        · have hcomp :=
            (primRecGraphPair_eq_iff X Y (succMk n (isElement_of_mem_naturalNumbers hn))
                (succMk k (isElement_of_mem_naturalNumbers hk)) x₁ x w' w (succMk_mem_naturalNumbers hn)
                (succMk_mem_naturalNumbers hk) hXx₁ hXx hW' hW).mp heq
          rcases hcomp with ⟨hsucc_eq, hxeq, hweq⟩
          have hn_eq : n = k := succMk_injective_on_naturalNumbers hn hk hsucc_eq
          have hmem_k_y₁ :
              memPrimRecGraph (primRecIntersect X Y f g) X Y k x y₁ hk hXx hYy₁ := by
            have hmem :=
              (memPrimRecGraph_iff (primRecIntersect X Y f g) X Y n x₁ y₁ hn hXx₁ hYy₁).mp
                ((mem_sdiff_iff' _ _ _).mp
                  ((memPrimRecGraph_iff S X Y n x₁ y₁ hn hXx₁ hYy₁).mp hmem_S) |>.1)
            simpa [hn_eq, hxeq] using hmem
          have hy_eq : y₁ = yp :=
            huniqueness_at_k y₁ yp hYy₁ hYp hmem_k_y₁ hyp_mem
          have htriple :
              nxyTriple X Y n x₁ y₁ hn hXx₁ hYy₁ = nxyTriple X Y k x yp hk hXx hYp := by
            simp [hn_eq, hxeq, hy_eq]
          have hgw'' : memRelPair g (nxyTriple X Y k x yp hk hXx hYp) w'
              (isElement_nxyTriple X Y k x yp hk hXx hYp) (mem_implies_isElement w' Y hW') := by
            simpa [htriple] using hgw'
          have hwu : w' = w_can :=
            IsFunctionFromInto.unique_output hg
              (show nxyTriple X Y k x yp hk hXx hYp ∈ nXYProduct X Y from
                mem_nxyTriple_in_nXY X Y k x yp hk hXx hYp)
              hW' hW_can hgw'' hwg
          rw [hwu] at hweq
          exact hww hweq.symm
    have hsub := subset_primRecIntersect_of_recursionClosed X Y f g S hS
    have hbad_notin : bad ∉ S := by
      rw [mem_sdiff_iff']
      refine fun ⟨h1, h2⟩ => h2 ?_
      exact (mem_pairClass_iff' bad bad bad).mpr ⟨Or.inl rfl, hbad⟩
    exact absurd (hsub bad hsucc') hbad_notin

theorem primRec_unique_output (X Y f g : Class) (hX : IsElement X) (hY : IsElement Y)
    (hf : IsFunctionFromInto f X Y) (hg : IsFunctionFromInto g (nXYProduct X Y) Y)
    (n : Class) (hn : n ∈ naturalNumbers) (x : Class) (hXx : x ∈ X) (y₁ y₂ : Class)
    (hY₁ : y₁ ∈ Y) (hY₂ : y₂ ∈ Y)
    (h₁ : memPrimRecGraph (primRecIntersect X Y f g) X Y n x y₁ hn hXx hY₁)
    (h₂ : memPrimRecGraph (primRecIntersect X Y f g) X Y n x y₂ hn hXx hY₂) :
    y₁ = y₂ := by
  have hind :=
    natural_induction
      (P := fun k =>
        ∀ (hk : k ∈ naturalNumbers) (x : Class) (hXx : x ∈ X) (y₁ y₂ : Class) (hY₁ : y₁ ∈ Y) (hY₂ : y₂ ∈ Y),
          memPrimRecGraph (primRecIntersect X Y f g) X Y k x y₁ hk hXx hY₁ →
            memPrimRecGraph (primRecIntersect X Y f g) X Y k x y₂ hk hXx hY₂ → y₁ = y₂)
      (by
        intro hk x hXx y₁ y₂ hY₁ hY₂ h₁ h₂
        exact primRec_unique_at_zero X Y f g hX hY hf hg x hXx y₁ y₂ hY₁ hY₂ h₁ h₂)
      (by
        intro k hk ih _hk_succ x hXx y₁ y₂ hY₁ hY₂ h₁ h₂
        let huniq :=
          fun y₁' y₂' hY₁' hY₂' h₁' h₂' => ih hk x hXx y₁' y₂' hY₁' hY₂' h₁' h₂'
        obtain ⟨y_a, hY_a, _hmem_a, hg_a⟩ :=
          primRec_mem_succ_implies_pred_aux X Y f g hX hY hf hg k hk x hXx huniq y₁ hY₁ h₁
        obtain ⟨y_b, hY_b, _hmem_b, hg_b⟩ :=
          primRec_mem_succ_implies_pred_aux X Y f g hX hY hf hg k hk x hXx huniq y₂ hY₂ h₂
        have hy_ab : y_a = y_b := ih hk x hXx y_a y_b hY_a hY_b _hmem_a _hmem_b
        subst hy_ab
        exact
          IsFunctionFromInto.unique_output hg
            (show nxyTriple X Y k x y_a hk hXx hY_a ∈ nXYProduct X Y from
              mem_nxyTriple_in_nXY X Y k x y_a hk hXx hY_a)
            hY₁ hY₂ hg_a hg_b)
  exact hind n hn hn x hXx y₁ y₂ hY₁ hY₂ h₁ h₂

theorem primRec_mem_succ_implies_pred (X Y f g : Class) (hX : IsElement X) (hY : IsElement Y)
    (hf : IsFunctionFromInto f X Y) (hg : IsFunctionFromInto g (nXYProduct X Y) Y)
    (k : Class) (hk : k ∈ naturalNumbers) (x : Class) (hXx : x ∈ X) (w : Class) (hW : w ∈ Y)
    (hsucc : memPrimRecGraph (primRecIntersect X Y f g) X Y (succMk k (isElement_of_mem_naturalNumbers hk)) x w
      (succMk_mem_naturalNumbers hk) hXx hW) :
    ∃ y, ∃ hY : y ∈ Y,
      memPrimRecGraph (primRecIntersect X Y f g) X Y k x y hk hXx hY ∧
      memRelPair g (nxyTriple X Y k x y hk hXx hY) w (isElement_nxyTriple X Y k x y hk hXx hY)
        (mem_implies_isElement w Y hW) := by
  exact
    primRec_mem_succ_implies_pred_aux X Y f g hX hY hf hg k hk x hXx
      (fun y₁ y₂ hY₁ hY₂ h₁ h₂ =>
        primRec_unique_output X Y f g hX hY hf hg k hk x hXx y₁ y₂ hY₁ hY₂ h₁ h₂)
      w hW hsucc

/-- The intersection graph is a class function `ℕ×X → Y` and satisfies primitive recursion. -/
theorem primRecIntersect_isFunctionFromInto (X Y f g : Class) (hX : IsElement X) (hY : IsElement Y)
    (hf : IsFunctionFromInto f X Y) (hg : IsFunctionFromInto g (nXYProduct X Y) Y) :
    IsFunctionFromInto (primRecIntersect X Y f g) (nXProduct X) Y := by
  constructor
  · intro p hp
    have hp' := (mem_primRecIntersect_iff X Y f g p).mp hp
    have hpNXY : p ∈ nXYGraph X Y :=
      hp'.1 (nXYGraph X Y) (ambient_recursionClosed X Y f g hX hY hf hg)
    rcases (mem_cartesianProduct_iff' (nXProduct X) Y p).mp hpNXY with
      ⟨nx, y, hnx_elem, hy_elem, hp_eq, hnxNX, hyY⟩
    refine ⟨nx, y, hnx_elem, hy_elem, hp_eq, hnxNX, hyY⟩
  · intro nx hnx
    rw [mem_cartesianProduct_iff' naturalNumbers X nx] at hnx
    obtain ⟨n, x, _hn_elem, _hx_elem, hnx_eq, hn, hxX⟩ := hnx
    subst hnx_eq
    obtain ⟨y, hYy, hy⟩ := primRec_exists_output X Y f g hX hY hf hg n hn x hxX
    refine ⟨y, hYy, ?_, ?_⟩
    · exact (memPrimRecGraph_iff _ _ _ n x y hn hxX hYy).mp hy
    · intro y' hY' hmem'
      exact
        primRec_unique_output X Y f g hX hY hf hg n hn x hxX y' y hY' hYy hmem'
          ((memPrimRecGraph_iff _ _ _ n x y hn hxX hYy).mpr hy)

end MkLib
