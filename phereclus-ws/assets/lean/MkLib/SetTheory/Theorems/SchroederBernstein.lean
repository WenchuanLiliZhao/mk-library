/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/k5QB2nPPdyXyP5Tgq1c8C

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Classes.Complement
import MkLib.SetTheory.Definitions.Functions.EmbedsInto
import MkLib.SetTheory.Definitions.Functions.FunctionValue
import MkLib.SetTheory.Definitions.Relations.RelationCompose
import MkLib.SetTheory.Definitions.Relations.RelationImage
import MkLib.SetTheory.Definitions.Relations.RelationInverse
import MkLib.SetTheory.Definitions.Functions.Bijective
import MkLib.SetTheory.Axioms.Extensionality
import MkLib.SetTheory.Axioms.SchemaOfClassComprehension
import MkLib.SetTheory.Definitions.Functions.FunctionFrom
import MkLib.SetTheory.Theorems.RelationComposeIsFunction
import MkLib.SetTheory.Theorems.OrderedPairIsElement
import MkLib.SetTheory.Theorems.OrderedPairCharacterization
import MkLib.SetTheory.Theorems.InverseOfInjective

namespace MkLib

noncomputable def sbIter (f g X : Class) : Nat → Class
  | 0 => X \ relationRange g
  | n + 1 => relationImage g (relationImage f (sbIter f g X n))

def chainUnionFormula (sb : Nat → Class) (v : Fin 1 → Class) : Prop :=
  ∃ n : Nat, v 0 ∈ sb n

theorem chainUnionFormula_iff (sb : Nat → Class) (x : Class) :
    chainUnionFormula sb (Fin.cases x Fin.elim0) ↔ ∃ n : Nat, x ∈ sb n := by
  simp [chainUnionFormula]

noncomputable def chainUnion (sb : Nat → Class) : Class :=
  Classical.choose (schemaOfClassComprehension (n := 0) (chainUnionFormula sb) Fin.elim0)

theorem mem_chainUnion_iff (sb : Nat → Class) (x : Class) :
    x ∈ chainUnion sb ↔ chainUnionFormula sb (Fin.cases x Fin.elim0) ∧ IsElement x :=
  Classical.choose_spec (schemaOfClassComprehension (n := 0) (chainUnionFormula sb) Fin.elim0) x

theorem mem_chainUnion_iff' (sb : Nat → Class) (x : Class) :
    x ∈ chainUnion sb ↔ ∃ n : Nat, x ∈ sb n := by
  rw [mem_chainUnion_iff, chainUnionFormula_iff]
  refine Iff.intro (fun h => h.1) (fun h => ⟨h, ?_⟩)
  rcases h with ⟨n, hx⟩
  exact mem_implies_isElement x (sb n) hx

def schroederBernsteinFormula (f g _X chain : Class) (v : Fin 1 → Class) : Prop :=
  ∃ x y, ∃ (hx : IsElement x) (hy : IsElement y),
    v 0 = orderedPair x y hx hy ∧
      ((x ∈ chain ∧ orderedPair x y hx hy ∈ f) ∨ (x ∉ chain ∧ orderedPair y x hy hx ∈ g))

theorem schroederBernsteinFormula_iff (f g _X chain p : Class) :
    schroederBernsteinFormula f g _X chain (Fin.cases p Fin.elim0) ↔
      ∃ x y, ∃ (hx : IsElement x) (hy : IsElement y),
        p = orderedPair x y hx hy ∧
          ((x ∈ chain ∧ orderedPair x y hx hy ∈ f) ∨ (x ∉ chain ∧ orderedPair y x hy hx ∈ g)) := by
  simp [schroederBernsteinFormula]

noncomputable def schroederBernsteinMap (f g X : Class) (chain : Class) : Class :=
  Classical.choose
    (schemaOfClassComprehension (n := 0) (schroederBernsteinFormula f g X chain) Fin.elim0)

theorem mem_schroederBernsteinMap_iff (f g X chain p : Class) :
    p ∈ schroederBernsteinMap f g X chain ↔
      schroederBernsteinFormula f g X chain (Fin.cases p Fin.elim0) ∧ IsElement p :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0) (schroederBernsteinFormula f g X chain) Fin.elim0) p

theorem mem_schroederBernsteinMap_iff' (f g X chain : Class) {x y : Class} (hx : IsElement x)
    (hy : IsElement y) :
    orderedPair x y hx hy ∈ schroederBernsteinMap f g X chain ↔
      (x ∈ chain ∧ orderedPair x y hx hy ∈ f) ∨ (x ∉ chain ∧ orderedPair y x hy hx ∈ g) := by
  rw [mem_schroederBernsteinMap_iff, schroederBernsteinFormula_iff]
  constructor
  · intro ⟨h, _⟩
    rcases h with ⟨x', y', hx', hy', heq, hmem⟩
    obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hx' hy' hx hy).mp heq.symm
    exact hmem
  · intro h
    exact ⟨⟨x, y, hx, hy, rfl, h⟩, isElement_orderedPair x y hx hy⟩

theorem mem_sbIter_zero_iff (f g X x : Class) :
    x ∈ sbIter f g X 0 ↔ x ∈ X ∧ x ∉ relationRange g := by
  simp [sbIter, mem_sdiff_iff']

theorem sbIter_subset_X {f g X Y : Class} (n : Nat) (_hf : IsFunctionFrom f X Y)
    (hg : IsFunctionFrom g Y X) :
    sbIter f g X n ⊆ X := by
  induction n with
  | zero =>
    intro x hx
    exact (mem_sbIter_zero_iff f g X x).mp hx |>.1
  | succ n ih =>
    intro x hx
    rcases (mem_relationImage_iff' g _ x).mp hx with ⟨y, hy, hx', _, hyx⟩
    exact mem_isRelationFrom_right hy hx' hg.1 hyx

theorem mem_chainUnion_of_mem_sbIter {sb : Nat → Class} {x : Class} {n : Nat}
    (hx : x ∈ sb n) : x ∈ chainUnion sb :=
  (mem_chainUnion_iff' sb x).mpr ⟨n, hx⟩

theorem not_mem_chainUnion_zero_imp_mem_range {f g X x : Class} (hxX : x ∈ X)
    (hx : x ∉ chainUnion (sbIter f g X)) : x ∈ relationRange g := by
  have h0 : x ∉ sbIter f g X 0 := fun h =>
    hx (mem_chainUnion_of_mem_sbIter (sb := sbIter f g X) (n := 0) h)
  rw [mem_sbIter_zero_iff] at h0
  rcases Classical.em (x ∈ relationRange g) with hr | hnr
  · exact hr
  · exact absurd ⟨hxX, hnr⟩ h0

theorem mem_relationImage_of_mem_f {f A x y : Class} (hx : IsElement x) (hy : IsElement y)
    (hmem : x ∈ A) (hxy : orderedPair x y hx hy ∈ f) : y ∈ relationImage f A :=
  (mem_relationImage_iff' f A y).mpr ⟨x, hx, hy, hmem, hxy⟩

theorem mem_sbIter_succ_of_mem_f {f g X : Class} {n : Nat} {x y : Class} (hx : IsElement x)
    (hy : IsElement y) (hmem : x ∈ sbIter f g X n) (hxy : orderedPair x y hx hy ∈ f) :
    y ∈ relationImage f (sbIter f g X n) :=
  mem_relationImage_of_mem_f hx hy hmem hxy

theorem mem_sbIter_succ_of_mem_g {f g X : Class} {n : Nat} {y x : Class} (hy : IsElement y)
    (hx : IsElement x) (hyf : y ∈ relationImage f (sbIter f g X n))
    (hyx : orderedPair y x hy hx ∈ g) :
    x ∈ sbIter f g X (n + 1) := by
  dsimp [sbIter]
  exact (mem_relationImage_iff' g _ x).mpr ⟨y, hy, hx, hyf, hyx⟩

theorem mem_relationImage_chainUnion (f : Class) (sbFun : Nat → Class) {x y : Class}
    (hx : IsElement x) (hy : IsElement y) {n : Nat} (hn : x ∈ sbFun n)
    (hxy : orderedPair x y hx hy ∈ f) : y ∈ relationImage f (chainUnion sbFun) :=
  mem_relationImage_of_mem_f hx hy (mem_chainUnion_of_mem_sbIter hn) hxy

theorem mem_chainUnion_of_mem_g_f_sbIter {f g X : Class} {n : Nat} {y x : Class} (hy : IsElement y)
    (hx : IsElement x) (hyf : y ∈ relationImage f (sbIter f g X n))
    (hyx : orderedPair y x hy hx ∈ g) :
    x ∈ chainUnion (sbIter f g X) :=
  mem_chainUnion_of_mem_sbIter (mem_sbIter_succ_of_mem_g hy hx hyf hyx)

theorem mem_relationImage_f_chain_of_mem_sbIter_succ {f g X Y : Class} (_hg : IsFunctionFrom g Y X)
    (hInj : IsInjective g) {n : Nat} {y x : Class} (hy : IsElement y) (hx : IsElement x)
    (hxSucc : x ∈ sbIter f g X (n + 1)) (hyx : orderedPair y x hy hx ∈ g) :
    y ∈ relationImage f (chainUnion (sbIter f g X)) := by
  rcases (mem_relationImage_iff' g (relationImage f (sbIter f g X n)) x).mp hxSucc with
    ⟨z, hz, hx', hz', hzx⟩
  have zy : z = y :=
    hInj (x := z) (x' := y) (y := x) hz hy hx' hzx hyx
  rcases (mem_relationImage_iff' f (sbIter f g X n) y).mp (by simpa [zy] using hz') with
    ⟨w, hw, hyw, hmem, hxyw⟩
  exact (mem_relationImage_iff' f (chainUnion (sbIter f g X)) y).mpr
    ⟨w, hw, hyw, mem_chainUnion_of_mem_sbIter hmem, hxyw⟩

theorem g_dom_mem {g Y y : Class} (_hg : IsFunctionFrom g Y X) (hdomg : relationDomain g = Y)
    (hyY : y ∈ Y) (_hy : IsElement y) : y ∈ relationDomain g :=
  hdomg.symm ▸ hyY

theorem not_mem_chainUnion_of_mem_g_not_mem_f_image {f g X Y : Class} (_hf : IsFunctionFrom f X Y)
    (hg : IsFunctionFrom g Y X) (hInj : IsInjective g) (hdomg : relationDomain g = Y)
    {y : Class} (hyY : y ∈ Y) (hy : IsElement y)
    (hnot : y ∉ relationImage f (chainUnion (sbIter f g X))) :
    functionValue g y hy hg.2 (g_dom_mem hg hdomg hyY hy) ∉ chainUnion (sbIter f g X) := by
  intro hchain
  let x := functionValue g y hy hg.2 (g_dom_mem hg hdomg hyY hy)
  rcases (mem_chainUnion_iff' _ _).mp hchain with ⟨n, hx⟩
  rcases n with _ | n
  · have hx0 := (mem_sbIter_zero_iff f g X x).mp hx
    have hxElem : IsElement x := mem_implies_isElement x (sbIter f g X 0) hx
    have hxRange := (mem_relationRange_iff' g x).mpr ⟨y, hy, hxElem, by
      obtain ⟨_, hxy⟩ := mem_functionValue_iff g y hy hg.2 (g_dom_mem hg hdomg hyY hy)
      simpa [x] using hxy⟩
    exact hx0.2 hxRange
  · have hxElem : IsElement x := mem_implies_isElement x (sbIter f g X (n + 1)) hx
    have hyx : orderedPair y x hy hxElem ∈ g := by
      obtain ⟨_, hxy⟩ := mem_functionValue_iff g y hy hg.2 (g_dom_mem hg hdomg hyY hy)
      simpa [x] using hxy
    have hyF := mem_relationImage_f_chain_of_mem_sbIter_succ hg hInj hy hxElem hx hyx
    exact hnot hyF

theorem schroeder_bernstein {X Y : Class} (hXY : embedsInto X Y) (hYX : embedsInto Y X) :
    ∃ h, IsBijectiveFrom h X Y := by
  rcases hXY with ⟨f, hfXY, hfInj⟩
  rcases hYX with ⟨g, hgYX, hgInj⟩
  let sbFn := sbIter f g X
  let chain := chainUnion sbFn
  let h := schroederBernsteinMap f g X chain
  refine ⟨h, ⟨?rel, ?fn, ?tot⟩, ?inj, ?surj⟩
  · intro p hp
    rcases (mem_schroederBernsteinMap_iff f g X chain p).mp hp with ⟨hform, _⟩
    rcases hform with ⟨x, y, hx, hy, rfl, hmem⟩
    rcases hmem with ⟨_, hxy⟩ | ⟨_, hyx⟩
    · exact hfXY.1 hxy
    · exact (mem_cartesianProduct_iff' X Y (orderedPair x y hx hy)).mpr
        ⟨x, y, hx, hy, rfl, mem_isRelationFrom_right hy hx hgYX.1 hyx,
          mem_isRelationFrom_left hy hx hgYX.1 hyx⟩
  · intro x y y' hx hy hy' mem1 mem2
    rcases (mem_schroederBernsteinMap_iff' f g X chain hx hy).mp mem1 with case1
    rcases (mem_schroederBernsteinMap_iff' f g X chain hx hy').mp mem2 with case2
    match case1, case2 with
    | .inl caseF, .inl case2F => exact hfXY.2 hx hy hy' caseF.2 case2F.2
    | .inl caseF, .inr case2G => exact absurd caseF.1 case2G.1
    | .inr caseG, .inl case2F => exact absurd case2F.1 caseG.1
    | .inr caseG, .inr case2G => exact hgInj hy hy' hx caseG.2 case2G.2
  · apply extensionality
    intro x
    constructor
    · intro hxdom
      rcases (mem_relationDomain_iff' h x).mp hxdom with ⟨y, hx, hy, hxy⟩
      rcases (mem_schroederBernsteinMap_iff' f g X chain hx hy).mp hxy with
        (⟨_, hxyf⟩ | ⟨_, hyxg⟩)
      · exact mem_isRelationFrom_left hx hy hfXY.1 hxyf
      · exact mem_isRelationFrom_right hy hx hgYX.1 hyxg
    · intro hxX
      have hx : IsElement x := mem_implies_isElement x X hxX
      by_cases hxChain : x ∈ chain
      · have hxdomf : x ∈ relationDomain f := hfXY.domain_eq.symm ▸ hxX
        rcases mem_functionValue_iff f x hx hfXY.2 hxdomf with ⟨hy, hxy⟩
        exact (mem_relationDomain_iff' h x).mpr
          ⟨functionValue f x hx hfXY.2 hxdomf, hx, hy,
            (mem_schroederBernsteinMap_iff' f g X chain hx hy).mpr (Or.inl ⟨hxChain, hxy⟩)⟩
      · have hxran : x ∈ relationRange g := not_mem_chainUnion_zero_imp_mem_range hxX hxChain
        rcases (mem_relationRange_iff' g x).mp hxran with ⟨y, hy, hx', hyx⟩
        exact (mem_relationDomain_iff' h x).mpr
          ⟨y, hx', hy, (mem_schroederBernsteinMap_iff' f g X chain hx' hy).mpr (Or.inr ⟨hxChain, hyx⟩)⟩
  · intro x x' y hx hx' hy mem1 mem2
    rcases (mem_schroederBernsteinMap_iff' f g X chain hx hy).mp mem1 with case1
    rcases (mem_schroederBernsteinMap_iff' f g X chain hx' hy).mp mem2 with case2
    match case1, case2 with
    | .inl caseF, .inl case2F => exact hfInj hx hx' hy caseF.2 case2F.2
    | .inl caseF, .inr case2G =>
      rcases (mem_chainUnion_iff' sbFn x).mp caseF.1 with ⟨n, hxn⟩
      have hyImg := mem_sbIter_succ_of_mem_f hx hy hxn caseF.2
      exact absurd (mem_chainUnion_of_mem_sbIter <|
        mem_sbIter_succ_of_mem_g hy hx' hyImg case2G.2) case2G.1
    | .inr caseG, .inl case2F =>
      rcases (mem_chainUnion_iff' sbFn x').mp case2F.1 with ⟨n, hxn⟩
      have hyImg := mem_sbIter_succ_of_mem_f hx' hy hxn case2F.2
      exact absurd (mem_chainUnion_of_mem_sbIter <|
        mem_sbIter_succ_of_mem_g hy hx hyImg caseG.2) caseG.1
    | .inr caseG, .inr case2G => exact hgYX.2 hy hx hx' caseG.2 case2G.2
  · apply extensionality
    intro y
    rw [mem_relationRange_iff']
    constructor
    · rintro ⟨x, hx, hy, hxy⟩
      rcases (mem_schroederBernsteinMap_iff' f g X chain hx hy).mp hxy with
        (⟨_hxChain, hxyf⟩ | ⟨_hxChain, hyxg⟩)
      · exact mem_isRelationFrom_right hx hy hfXY.1 hxyf
      · exact mem_isRelationFrom_left hy hx hgYX.1 hyxg
    · intro hyY
      by_cases h : y ∈ relationImage f chain
      · rcases (mem_relationImage_iff' f chain y).mp h with ⟨x, hx, hy, hxChain, hxy⟩
        refine ⟨x, hx, hy, (mem_schroederBernsteinMap_iff' f g X chain hx hy).mpr (Or.inl ⟨hxChain, hxy⟩)⟩
      · have hy : IsElement y := mem_implies_isElement y Y hyY
        let x := functionValue g y hy hgYX.2 (g_dom_mem hgYX hgYX.domain_eq hyY hy)
        rcases mem_functionValue_iff g y hy hgYX.2 (g_dom_mem hgYX hgYX.domain_eq hyY hy) with ⟨hx, hxyg⟩
        have hxNot : x ∉ chain :=
          not_mem_chainUnion_of_mem_g_not_mem_f_image hfXY hgYX hgInj hgYX.domain_eq hyY hy h
        refine ⟨x, hx, hy, (mem_schroederBernsteinMap_iff' f g X chain hx hy).mpr (Or.inr ⟨hxNot, hxyg⟩)⟩

end MkLib
