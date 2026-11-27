/-
  mklib:companion of=assets/lean/MkLib/SetTheory/Definitions/Functions/FunctionFrom.lean
  Total functions from a class into another (helper; no TeX node).
  Equivalent to `IsFunctionFrom` (colon notation: domain is the source class).
-/

import MkLib.SetTheory.Axioms.Extensionality
import MkLib.SetTheory.Definitions.Functions.Function
import MkLib.SetTheory.Definitions.Functions.FunctionFrom
import MkLib.SetTheory.Definitions.PairsAndProducts.CartesianProduct
import MkLib.SetTheory.Definitions.PairsAndProducts.MemRelPair
import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Definitions.Relations.RelationDomain
import MkLib.SetTheory.Theorems.OrderedPairCharacterization
import MkLib.MemImpliesIsElement

namespace MkLib

/--
  `f` is a function from `X` into `Y`: every pair in `f` has first component in `X` and
  second in `Y`, and each `x ∈ X` has a unique output in `Y`.
-/
abbrev IsFunctionFromInto (f X Y : Class) : Prop :=
  (∀ p, p ∈ f → ∃ x y, ∃ (hx : IsElement x) (hy : IsElement y),
      p = orderedPair x y hx hy ∧ x ∈ X ∧ y ∈ Y) ∧
  (∀ x, ∀ (hX : x ∈ X),
    ∃ y, ∃ (hY : y ∈ Y),
      memRelPair f x y (mem_implies_isElement x X hX) (mem_implies_isElement y Y hY) ∧
    ∀ y', ∀ (hY' : y' ∈ Y),
      memRelPair f x y' (mem_implies_isElement x X hX) (mem_implies_isElement y' Y hY') →
        y' = y)

theorem IsFunctionFromInto.obtain_pair_mem {f X Y : Class} (hf : IsFunctionFromInto f X Y)
    {x : Class} (hX : x ∈ X) :
    ∃ y, ∃ (hY : y ∈ Y),
      memRelPair f x y (mem_implies_isElement x X hX) (mem_implies_isElement y Y hY) := by
  obtain ⟨y, hY, hmem, _⟩ := hf.2 x hX
  exact ⟨y, hY, hmem⟩

theorem IsFunctionFromInto.unique_output {f X Y : Class} (hf : IsFunctionFromInto f X Y)
    {x y y' : Class} (hX : x ∈ X) (hY : y ∈ Y) (hY' : y' ∈ Y)
    (hmem : memRelPair f x y (mem_implies_isElement x X hX) (mem_implies_isElement y Y hY))
    (hmem' : memRelPair f x y' (mem_implies_isElement x X hX) (mem_implies_isElement y' Y hY')) :
    y = y' := by
  rcases hf.2 x hX with ⟨y0, hY0, _, huniq⟩
  have h1 : y = y0 := huniq y hY hmem
  have h2 : y' = y0 := huniq y' hY' hmem'
  exact h1.trans h2.symm

theorem isFunction_of_isFunctionFromInto {f X Y : Class} (hf : IsFunctionFromInto f X Y) :
    IsFunction f := by
  intro x y y' hx hy hy' hxy hxy'
  obtain ⟨x₁, y₁, hx₁, hy₁, heq₁, hX₁, hY₁⟩ := hf.1 (orderedPair x y hx hy) hxy
  have ⟨rfl, rfl⟩ := (orderedPair_eq_iff hx hy hx₁ hy₁).mp heq₁
  obtain ⟨x₂, y₂, hx₂, hy₂, heq₂, _, hY₂⟩ := hf.1 (orderedPair x y' hx hy') hxy'
  have ⟨rfl, rfl⟩ := (orderedPair_eq_iff hx hy' hx₂ hy₂).mp heq₂
  rcases hf.2 x hX₁ with ⟨_, _, _, huniq⟩
  exact Eq.symm ((huniq y' hY₂ hxy').trans (huniq y hY₁ hxy).symm)

theorem relationDomain_eq_of_isFunctionFromInto {f X Y : Class} (hf : IsFunctionFromInto f X Y) :
    relationDomain f = X := by
  apply extensionality
  intro x
  constructor
  · intro hxdom
    rcases (mem_relationDomain_iff' f x).mp hxdom with ⟨y, hx, hy, hxy⟩
    obtain ⟨x', y', hx', hy', heq, hX, _⟩ := hf.1 (orderedPair x y hx hy) hxy
    have ⟨rfl, _⟩ := (orderedPair_eq_iff hx hy hx' hy').mp heq
    exact hX
  · intro hX
    obtain ⟨y, hY, hmem, _⟩ := hf.2 x hX
    exact (mem_relationDomain_iff' f x).mpr
      ⟨y, mem_implies_isElement x X hX, mem_implies_isElement y Y hY, hmem⟩

theorem isFunctionFrom_of_isFunctionFromInto {f X Y : Class} (hf : IsFunctionFromInto f X Y) :
    IsFunctionFrom f X Y :=
  ⟨fun p hp => by
      obtain ⟨x, y, hx, hy, heq, hX, hY⟩ := hf.1 p hp
      rw [heq]
      exact (mem_cartesianProduct_iff' X Y _).mpr ⟨x, y, hx, hy, rfl, hX, hY⟩,
    isFunction_of_isFunctionFromInto hf,
    relationDomain_eq_of_isFunctionFromInto hf⟩

theorem isFunctionFromInto_of_isFunctionFrom {f X Y : Class} (hff : IsFunctionFrom f X Y) :
    IsFunctionFromInto f X Y := by
  constructor
  · intro p hp
    obtain ⟨x, y, hx, hy, heq, hX, hY⟩ := (mem_cartesianProduct_iff' X Y p).mp (hff.1 hp)
    exact ⟨x, y, hx, hy, heq, hX, hY⟩
  · intro x hX
    have hxdom : x ∈ relationDomain f := hff.domain_eq.symm ▸ hX
    rcases (mem_relationDomain_iff' f x).mp hxdom with ⟨y₁, hx, hy, hxy⟩
    obtain ⟨x', y', hx', hy', heq, _, hYmem⟩ :=
      (mem_cartesianProduct_iff' X Y (orderedPair x y₁ hx hy)).mp (hff.1 hxy)
    have ⟨rfl, rfl⟩ := (orderedPair_eq_iff hx hy hx' hy').mp heq
    refine ⟨y₁, hYmem, hxy, ?_⟩
    intro y'' hY'' hxy''
    exact (hff.2 (x:=x) (y:=y₁) (y':=y'') hx hy (mem_implies_isElement y'' Y hY'') hxy hxy'').symm

end MkLib
