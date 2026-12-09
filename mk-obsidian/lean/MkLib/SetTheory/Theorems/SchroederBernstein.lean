/-
  mklib:link node=wiki-nodes/set-theory/schröder–bernstein-theorem.md
-/

import MkLib.MemImpliesIsElement
import MkLib.SetTheory.Axioms.Extensionality
import MkLib.SetTheory.Axioms.SchemaOfClassComprehension
import MkLib.SetTheory.Definitions.Classes.ArbitraryIntersection
import MkLib.SetTheory.Definitions.Classes.Complement
import MkLib.SetTheory.Definitions.Classes.Union
import MkLib.SetTheory.Definitions.Functions.Bijective
import MkLib.SetTheory.Definitions.Functions.EmbedsInto
import MkLib.SetTheory.Definitions.Functions.FunctionFrom
import MkLib.SetTheory.Definitions.Functions.FunctionValue
import MkLib.SetTheory.Definitions.Functions.Injective
import MkLib.SetTheory.Definitions.PairsAndProducts.CartesianProduct
import MkLib.SetTheory.Definitions.Relations.RelationDomain
import MkLib.SetTheory.Definitions.Relations.RelationImage
import MkLib.SetTheory.Definitions.Relations.RelationRange
import MkLib.SetTheory.Theorems.OrderedPairCharacterization
import MkLib.SetTheory.Theorems.OrderedPairIsElement
import MkLib.SetTheory.Theorems.RelationComposeIsFunction

namespace MkLib

/-- The members of `X` that lie outside the range of `g`. -/
noncomputable def sbD (g X Y : Class) (hg : IsRelationFrom g Y X) : Class :=
  X \ relationRange g (isRelation g Y X hg)

/-- The image of `C` under `g` after `f`. -/
noncomputable def sbImage (f g X Y : Class) (hf : IsRelationFrom f X Y)
    (hg : IsRelationFrom g Y X) (C : Class) : Class :=
  relationImage g Y X hg (relationImage f X Y hf C)

/-- `C` contains `X \ ran(g)` and is closed under `g ∘ f`. -/
def sbClosed (f g X Y : Class) (hf : IsRelationFrom f X Y) (hg : IsRelationFrom g Y X)
    (C : Class) : Prop :=
  sbD g X Y hg ⊆ C ∧ sbImage f g X Y hf hg C ⊆ C

/-- The intersection of every closed class. -/
noncomputable def sbChain (f g X Y : Class) (hf : IsRelationFrom f X Y)
    (hg : IsRelationFrom g Y X) : Class :=
  arbitraryInter (sbClosed f g X Y hf hg) (fun C => C)

theorem mem_sbChain_iff' (f g X Y : Class) (hf : IsRelationFrom f X Y)
    (hg : IsRelationFrom g Y X) (x : Class) :
    x ∈ sbChain f g X Y hf hg ↔
      (∀ C, sbClosed f g X Y hf hg C → x ∈ C) ∧ IsElement x := by
  rw [sbChain, mem_arbitraryInter_iff']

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

theorem relationImage_mono {R X Y A B : Class} (hR : IsRelationFrom R X Y) (hAB : A ⊆ B) :
    relationImage R X Y hR A ⊆ relationImage R X Y hR B := by
  intro y hy
  rcases (mem_relationImage_iff' R X Y hR A y).mp hy with ⟨x, hx, hyE, hxA, hxy⟩
  exact (mem_relationImage_iff' R X Y hR B y).mpr ⟨x, hx, hyE, hAB x hxA, hxy⟩

theorem sbChain_subset_closed {f g X Y C : Class} (hf : IsRelationFrom f X Y)
    (hg : IsRelationFrom g Y X) (hC : sbClosed f g X Y hf hg C) :
    sbChain f g X Y hf hg ⊆ C := by
  intro x hx
  exact ((mem_sbChain_iff' f g X Y hf hg x).mp hx).1 C hC

theorem sbD_subset_sbChain {f g X Y : Class} (hf : IsRelationFrom f X Y)
    (hg : IsRelationFrom g Y X) :
    sbD g X Y hg ⊆ sbChain f g X Y hf hg := by
  intro x hx
  have hxX : x ∈ X := ((mem_sdiff_iff' X (relationRange g (isRelation g Y X hg)) x).mp hx).1
  refine (mem_sbChain_iff' f g X Y hf hg x).mpr
    ⟨fun C hC => hC.1 x hx, mem_implies_isElement x X hxX⟩

theorem sbChain_closed_step {f g X Y : Class} (hf : IsRelationFrom f X Y)
    (hg : IsRelationFrom g Y X) :
    sbImage f g X Y hf hg (sbChain f g X Y hf hg) ⊆ sbChain f g X Y hf hg := by
  intro x hx
  refine (mem_sbChain_iff' f g X Y hf hg x).mpr ⟨?_, mem_implies_isElement x _ hx⟩
  intro C hC
  exact hC.2 x (relationImage_mono hg (relationImage_mono hf (sbChain_subset_closed hf hg hC)) x hx)

/-- `X \ ran(g)` together with one application of `g ∘ f` to the chain. -/
noncomputable def sbCover (f g X Y : Class) (hf : IsRelationFrom f X Y)
    (hg : IsRelationFrom g Y X) : Class :=
  sbD g X Y hg ∪ sbImage f g X Y hf hg (sbChain f g X Y hf hg)

theorem sbCover_subset_sbChain {f g X Y : Class} (hf : IsRelationFrom f X Y)
    (hg : IsRelationFrom g Y X) :
    sbCover f g X Y hf hg ⊆ sbChain f g X Y hf hg := by
  intro x hx
  rcases (mem_binaryUnion_iff' (sbD g X Y hg)
      (sbImage f g X Y hf hg (sbChain f g X Y hf hg)) x).mp hx with h0 | himg
  · exact sbD_subset_sbChain hf hg x h0
  · exact sbChain_closed_step hf hg x himg

theorem sbCover_closed {f g X Y : Class} (hf : IsRelationFrom f X Y)
    (hg : IsRelationFrom g Y X) :
    sbClosed f g X Y hf hg (sbCover f g X Y hf hg) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    exact (mem_binaryUnion_iff' (sbD g X Y hg)
      (sbImage f g X Y hf hg (sbChain f g X Y hf hg)) x).mpr (Or.inl hx)
  · intro x hx
    have hmono : sbImage f g X Y hf hg (sbCover f g X Y hf hg) ⊆
        sbImage f g X Y hf hg (sbChain f g X Y hf hg) :=
      relationImage_mono hg (relationImage_mono hf (sbCover_subset_sbChain hf hg))
    exact (mem_binaryUnion_iff' (sbD g X Y hg)
      (sbImage f g X Y hf hg (sbChain f g X Y hf hg)) x).mpr (Or.inr (hmono x hx))

theorem mem_image_of_mem_sbChain_not_sbD {f g X Y x : Class} (hf : IsRelationFrom f X Y)
    (hg : IsRelationFrom g Y X) (hx : x ∈ sbChain f g X Y hf hg) (h0 : x ∉ sbD g X Y hg) :
    x ∈ sbImage f g X Y hf hg (sbChain f g X Y hf hg) := by
  have hxB : x ∈ sbCover f g X Y hf hg := sbChain_subset_closed hf hg (sbCover_closed hf hg) x hx
  rcases (mem_binaryUnion_iff' (sbD g X Y hg)
      (sbImage f g X Y hf hg (sbChain f g X Y hf hg)) x).mp hxB with hbase | himg
  · exact absurd hbase h0
  · exact himg

theorem mem_range_of_not_mem_sbChain {f g X Y x : Class} (hf : IsRelationFrom f X Y)
    (hg : IsRelationFrom g Y X) (hxX : x ∈ X) (hxA : x ∉ sbChain f g X Y hf hg) :
    x ∈ relationRange g (isRelation g Y X hg) := by
  by_cases hr : x ∈ relationRange g (isRelation g Y X hg)
  · exact hr
  · exact absurd (sbD_subset_sbChain hf hg x
      ((mem_sdiff_iff' X (relationRange g (isRelation g Y X hg)) x).mpr ⟨hxX, hr⟩)) hxA

theorem sb_mem_domain {g X Y y : Class} (hg : IsFunctionFrom g Y X) (hyY : y ∈ Y) :
    y ∈ relationDomain g (isRelation g Y X hg.1) :=
  hg.domain_eq.symm ▸ hyY

theorem not_mem_sbChain_of_not_mem_image {f g X Y : Class} (hf : IsRelationFrom f X Y)
    (hg : IsFunctionFrom g Y X) (hInj : IsInjective g) {y : Class} (hyY : y ∈ Y)
    (hy : IsElement y) (hnot : y ∉ relationImage f X Y hf (sbChain f g X Y hf hg.1)) :
    functionValue g (isRelation g Y X hg.1) y hy hg.2 (sb_mem_domain hg hyY) ∉
      sbChain f g X Y hf hg.1 := by
  intro hxA
  obtain ⟨hx, hyx⟩ :=
    mem_functionValue_iff g (isRelation g Y X hg.1) y hy hg.2 (sb_mem_domain hg hyY)
  have hx0 : functionValue g (isRelation g Y X hg.1) y hy hg.2 (sb_mem_domain hg hyY) ∉
      sbD g X Y hg.1 := by
    intro hbase
    exact ((mem_sdiff_iff' X (relationRange g (isRelation g Y X hg.1))
        (functionValue g (isRelation g Y X hg.1) y hy hg.2 (sb_mem_domain hg hyY))).mp hbase).2
      ((mem_relationRange_iff' g (isRelation g Y X hg.1)
        (functionValue g (isRelation g Y X hg.1) y hy hg.2 (sb_mem_domain hg hyY))).mpr
        ⟨y, hy, hx, hyx⟩)
  have hxImg := mem_image_of_mem_sbChain_not_sbD hf hg.1 hxA hx0
  rcases (mem_relationImage_iff' g Y X hg.1 (relationImage f X Y hf (sbChain f g X Y hf hg.1))
      (functionValue g (isRelation g Y X hg.1) y hy hg.2 (sb_mem_domain hg hyY))).mp hxImg with
    ⟨z, hz, hx', hzF, hzx⟩
  have hzy : z = y :=
    IsInjective.eq_of_mem hInj hz hy hx (orderedPair_mem_right hz hx' hx rfl hzx) hyx
  rw [hzy] at hzF
  exact hnot hzF

theorem mem_sbChain_of_gf {f g X Y x y x' : Class} (hf : IsRelationFrom f X Y)
    (hg : IsRelationFrom g Y X) (hx : IsElement x) (hy : IsElement y) (hx' : IsElement x')
    (hxA : x ∈ sbChain f g X Y hf hg) (hxy : orderedPair x y hx hy ∈ f)
    (hyx' : orderedPair y x' hy hx' ∈ g) :
    x' ∈ sbChain f g X Y hf hg := by
  have hyImg : y ∈ relationImage f X Y hf (sbChain f g X Y hf hg) :=
    (mem_relationImage_iff' f X Y hf (sbChain f g X Y hf hg) y).mpr ⟨x, hx, hy, hxA, hxy⟩
  exact sbChain_closed_step hf hg x'
    ((mem_relationImage_iff' g Y X hg (relationImage f X Y hf (sbChain f g X Y hf hg)) x').mpr
      ⟨y, hy, hx', hyImg, hyx'⟩)

theorem schroeder_bernstein {X Y : Class} (hXY : embedsInto X Y) (hYX : embedsInto Y X) :
    ∃ h, IsBijectiveFrom h X Y := by
  rcases hXY with ⟨f, hfXY, hfInj⟩
  rcases hYX with ⟨g, hgYX, hgInj⟩
  let chain := sbChain f g X Y hfXY.1 hgYX.1
  let h := schroederBernsteinMap f g X chain
  have hrel : IsRelationFrom h X Y := by
    intro p hp
    rcases (mem_schroederBernsteinMap_iff f g X chain p).mp hp with ⟨hform, _⟩
    rcases hform with ⟨x, y, hx, hy, rfl, hmem⟩
    rcases hmem with ⟨_, hxy⟩ | ⟨_, hyx⟩
    · exact hfXY.1 hxy
    · exact (mem_cartesianProduct_iff' X Y (orderedPair x y hx hy)).mpr
        ⟨x, y, hx, hy, rfl, mem_isRelationFrom_right hy hx hgYX.1 hyx,
          mem_isRelationFrom_left hy hx hgYX.1 hyx⟩
  have hfn : IsFunction h := by
    refine ⟨isRelation h X Y hrel, ?_⟩
    intro x y y' hx hy hy' mem1 mem2
    rcases (mem_schroederBernsteinMap_iff' f g X chain hx hy).mp mem1 with case1
    rcases (mem_schroederBernsteinMap_iff' f g X chain hx hy').mp mem2 with case2
    match case1, case2 with
    | .inl caseF, .inl case2F => exact hfXY.2.2 hx hy hy' caseF.2 case2F.2
    | .inl caseF, .inr case2G => exact absurd caseF.1 case2G.1
    | .inr caseG, .inl case2F => exact absurd case2F.1 caseG.1
    | .inr caseG, .inr case2G => exact IsInjective.eq_of_mem hgInj hy hy' hx caseG.2 case2G.2
  have hdomEq : relationDomain h (isRelation h X Y hrel) = X := by
    apply extensionality
    intro x
    constructor
    · intro hxdom
      rcases (mem_relationDomain_iff' h (isRelation h X Y hrel) x).mp hxdom with ⟨y, hx, hy, hxy⟩
      rcases (mem_schroederBernsteinMap_iff' f g X chain hx hy).mp hxy with
        (⟨_, hxyf⟩ | ⟨_, hyxg⟩)
      · exact mem_isRelationFrom_left hx hy hfXY.1 hxyf
      · exact mem_isRelationFrom_right hy hx hgYX.1 hyxg
    · intro hxX
      have hx : IsElement x := mem_implies_isElement x X hxX
      by_cases hxChain : x ∈ chain
      · have hxdomf : x ∈ relationDomain f (isRelation f X Y hfXY.1) :=
          hfXY.domain_eq.symm ▸ hxX
        rcases mem_functionValue_iff f (isRelation f X Y hfXY.1) x hx hfXY.2 hxdomf with ⟨hy, hxy⟩
        exact (mem_relationDomain_iff' h (isRelation h X Y hrel) x).mpr
          ⟨functionValue f (isRelation f X Y hfXY.1) x hx hfXY.2 hxdomf, hx, hy,
            (mem_schroederBernsteinMap_iff' f g X chain hx hy).mpr (Or.inl ⟨hxChain, hxy⟩)⟩
      · have hxran : x ∈ relationRange g (isRelation g Y X hgYX.1) :=
          mem_range_of_not_mem_sbChain hfXY.1 hgYX.1 hxX hxChain
        rcases (mem_relationRange_iff' g (isRelation g Y X hgYX.1) x).mp hxran with ⟨y, hy, hx', hyx⟩
        exact (mem_relationDomain_iff' h (isRelation h X Y hrel) x).mpr
          ⟨y, hx', hy, (mem_schroederBernsteinMap_iff' f g X chain hx' hy).mpr
            (Or.inr ⟨hxChain, hyx⟩)⟩
  have hinj : IsInjective h := by
    refine ⟨hfn, ?_⟩
    intro _ x x' hx hx' hxdom hx'dom hval
    obtain ⟨hy, mem1⟩ := mem_functionValue_iff h (isRelation h X Y hrel) x hx hfn hxdom
    obtain ⟨hy', mem2⟩ := mem_functionValue_iff h (isRelation h X Y hrel) x' hx' hfn hx'dom
    have mem2 :=
      orderedPair_mem_right (x := x')
        (y := functionValue h (isRelation h X Y hrel) x' hx' hfn hx'dom)
        (y' := functionValue h (isRelation h X Y hrel) x hx hfn hxdom)
        hx' hy' hy hval.symm mem2
    rcases (mem_schroederBernsteinMap_iff' f g X chain hx hy).mp mem1 with case1
    rcases (mem_schroederBernsteinMap_iff' f g X chain hx' hy).mp mem2 with case2
    match case1, case2 with
    | .inl caseF, .inl case2F => exact IsInjective.eq_of_mem hfInj hx hx' hy caseF.2 case2F.2
    | .inl caseF, .inr case2G =>
      exact absurd (mem_sbChain_of_gf hfXY.1 hgYX.1 hx hy hx' caseF.1 caseF.2 case2G.2) case2G.1
    | .inr caseG, .inl case2F =>
      exact absurd (mem_sbChain_of_gf hfXY.1 hgYX.1 hx' hy hx case2F.1 case2F.2 caseG.2) caseG.1
    | .inr caseG, .inr case2G => exact hgYX.2.2 hy hx hx' caseG.2 case2G.2
  have hsurj : IsSurjectiveOnto h Y := by
    refine ⟨hfn, ?_⟩
    apply extensionality
    intro y
    rw [mem_relationRange_iff']
    constructor
    · rintro ⟨x, hx, hy, hxy⟩
      rcases (mem_schroederBernsteinMap_iff' f g X chain hx hy).mp hxy with
        (⟨_hxChain, hxyf⟩ | ⟨_hxChain, hyxg⟩)
      · exact mem_isRelationFrom_right hx hy hfXY.1 hxyf
      · exact mem_isRelationFrom_left hy hx hgYX.1 hyxg
    · intro hyY
      by_cases himg : y ∈ relationImage f X Y hfXY.1 chain
      · rcases (mem_relationImage_iff' f X Y hfXY.1 chain y).mp himg with ⟨x, hx, hy, hxChain, hxy⟩
        refine ⟨x, hx, hy, (mem_schroederBernsteinMap_iff' f g X chain hx hy).mpr
          (Or.inl ⟨hxChain, hxy⟩)⟩
      · have hy : IsElement y := mem_implies_isElement y Y hyY
        obtain ⟨hx, hxyg⟩ := mem_functionValue_iff g (isRelation g Y X hgYX.1) y hy hgYX.2
          (sb_mem_domain hgYX hyY)
        have hxNot : functionValue g (isRelation g Y X hgYX.1) y hy hgYX.2
            (sb_mem_domain hgYX hyY) ∉ chain :=
          not_mem_sbChain_of_not_mem_image hfXY.1 hgYX hgInj hyY hy himg
        refine ⟨functionValue g (isRelation g Y X hgYX.1) y hy hgYX.2 (sb_mem_domain hgYX hyY),
          hx, hy, (mem_schroederBernsteinMap_iff' f g X chain hx hy).mpr (Or.inr ⟨hxNot, hxyg⟩)⟩
  exact ⟨h, ⟨⟨hrel, hfn, hdomEq⟩, hinj, hsurj⟩⟩

end MkLib
