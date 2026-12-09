/-
  mklib:link node=wiki-nodes/set-theory/schröder–bernstein-theorem.md
-/

import MkLib.MemImpliesIsElement
import MkLib.SetTheory.Axioms.Extensionality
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
import MkLib.SetTheory.Definitions.Relations.RelationInverse
import MkLib.SetTheory.Definitions.Relations.RelationRange
import MkLib.SetTheory.Definitions.Relations.RelationRestrictionToSubclass
import MkLib.SetTheory.Theorems.InverseOfInjective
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

/-- The least closed class is itself closed. -/
theorem sbChain_closed {f g X Y : Class} (hf : IsRelationFrom f X Y)
    (hg : IsRelationFrom g Y X) :
    sbClosed f g X Y hf hg (sbChain f g X Y hf hg) :=
  ⟨sbD_subset_sbChain hf hg, sbChain_closed_step hf hg⟩

/-- The class `X` is closed. -/
theorem sbClosed_X {f g X Y : Class} (hf : IsRelationFrom f X Y)
    (hg : IsRelationFrom g Y X) : sbClosed f g X Y hf hg X := by
  refine ⟨?_, ?_⟩
  · intro x hx
    exact ((mem_sdiff_iff' X (relationRange g (isRelation g Y X hg)) x).mp hx).1
  · intro x hx
    rcases (mem_relationImage_iff' g Y X hg (relationImage f X Y hf X) x).mp hx with
      ⟨y, hy, hxE, _, hyx⟩
    exact mem_isRelationFrom_right hy hxE hg hyx

/-- The least closed class is a subclass of `X`. -/
theorem sbChain_subset {f g X Y : Class} (hf : IsRelationFrom f X Y)
    (hg : IsRelationFrom g Y X) : sbChain f g X Y hf hg ⊆ X :=
  sbChain_subset_closed hf hg (sbClosed_X hf hg)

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

/-- The restriction of an injection to a subclass is a bijection onto its image. -/
theorem isBijectiveFrom_relRestrict_of_injective {f X Y A : Class}
    (hf : IsFunctionFrom f X Y) (hinj : IsInjective f) (hA : A ⊆ X) :
    IsBijectiveFrom (relRestrict f (isRelation f X Y hf.1) A) A
      (relationImage f X Y hf.1 A) := by
  let hR := isRelation f X Y hf.1
  let img := relationImage f X Y hf.1 A
  let restr := relRestrict f hR A
  have hrel : IsRelationFrom restr A img := by
    intro p hp
    rcases (mem_relRestrict_iff f hR A p).mp hp with ⟨hform, _⟩
    rcases hform with ⟨x, y, hx, hy, rfl, hxy, hxA⟩
    refine (mem_cartesianProduct_iff' A img (orderedPair x y hx hy)).mpr
      ⟨x, y, hx, hy, rfl, hxA, ?_⟩
    exact (mem_relationImage_iff' f X Y hf.1 A y).mpr ⟨x, hx, hy, hxA, hxy⟩
  have hfun : IsFunction restr := by
    refine ⟨isRelation restr A img hrel, ?_⟩
    intro x y y' hx hy hy' hmem hmem'
    rcases (mem_relRestrict_iff' f hR A hx hy).mp hmem with ⟨hxy, _⟩
    rcases (mem_relRestrict_iff' f hR A hx hy').mp hmem' with ⟨hxy', _⟩
    exact hf.2.2 hx hy hy' hxy hxy'
  have hdom : relationDomain restr (isRelation restr A img hrel) = A := by
    apply extensionality
    intro x
    constructor
    · intro hxdom
      rcases (mem_relationDomain_iff' restr (isRelation restr A img hrel) x).mp hxdom with
        ⟨y, hx, hy, hxy⟩
      exact ((mem_relRestrict_iff' f hR A hx hy).mp hxy).2
    · intro hxA
      have hxX : x ∈ X := hA x hxA
      have hx : IsElement x := mem_implies_isElement x A hxA
      have hxdomf : x ∈ relationDomain f hR := hf.domain_eq.symm ▸ hxX
      obtain ⟨hy, hxy⟩ := mem_functionValue_iff f hR x hx hf.2 hxdomf
      exact (mem_relationDomain_iff' restr (isRelation restr A img hrel) x).mpr
        ⟨functionValue f hR x hx hf.2 hxdomf, hx, hy,
          (mem_relRestrict_iff' f hR A hx hy).mpr ⟨hxy, hxA⟩⟩
  have hinjR : IsInjective restr := by
    refine ⟨hfun, ?_⟩
    intro hfun' x x' hx hx' hxdom hx'dom hval
    obtain ⟨hy, hmem⟩ := mem_functionValue_iff restr hfun'.1 x hx hfun' hxdom
    obtain ⟨hy', hmem'⟩ := mem_functionValue_iff restr hfun'.1 x' hx' hfun' hx'dom
    have hmem' :=
      orderedPair_mem_right (x := x')
        (y := functionValue restr hfun'.1 x' hx' hfun' hx'dom)
        (y' := functionValue restr hfun'.1 x hx hfun' hxdom)
        hx' hy' hy hval.symm hmem'
    rcases (mem_relRestrict_iff' f hR A hx hy).mp hmem with ⟨hxy, _⟩
    rcases (mem_relRestrict_iff' f hR A hx' hy).mp hmem' with ⟨hxy', _⟩
    exact IsInjective.eq_of_mem hinj hx hx' hy hxy hxy'
  have hsurj : IsSurjectiveOnto restr img := by
    refine ⟨hfun, ?_⟩
    apply extensionality
    intro y
    constructor
    · intro hyRan
      rcases (mem_relationRange_iff' restr hfun.1 y).mp hyRan with ⟨x, hx, hy, hxy⟩
      rcases (mem_relRestrict_iff' f hR A hx hy).mp hxy with ⟨hxyf, hxA⟩
      exact (mem_relationImage_iff' f X Y hf.1 A y).mpr ⟨x, hx, hy, hxA, hxyf⟩
    · intro hyImg
      rcases (mem_relationImage_iff' f X Y hf.1 A y).mp hyImg with ⟨x, hx, hy, hxyA⟩
      rcases hxyA with ⟨hxA, hxy⟩
      exact (mem_relationRange_iff' restr hfun.1 y).mpr
        ⟨x, hx, hy, (mem_relRestrict_iff' f hR A hx hy).mpr ⟨hxy, hxA⟩⟩
  exact ⟨⟨hrel, hfun, hdom⟩, hinjR, hsurj⟩

theorem mem_range_of_not_mem_sbChain {f g X Y x : Class} (hf : IsRelationFrom f X Y)
    (hg : IsRelationFrom g Y X) (hxX : x ∈ X) (hxA : x ∉ sbChain f g X Y hf hg) :
    x ∈ relationRange g (isRelation g Y X hg) := by
  by_cases hr : x ∈ relationRange g (isRelation g Y X hg)
  · exact hr
  · exact absurd (sbD_subset_sbChain hf hg x
      ((mem_sdiff_iff' X (relationRange g (isRelation g Y X hg)) x).mpr ⟨hxX, hr⟩)) hxA

/-- The restriction of the inverse of an injection to a subclass of the range is a bijection
onto the preimage. -/
theorem isBijectiveFrom_inverse_relRestrict {g X Y A : Class}
    (hg : IsFunctionFrom g Y X) (hinj : IsInjective g)
    (hcomp : (X \ A) ⊆ relationRange g (isRelation g Y X hg.1)) :
    IsBijectiveFrom
      (relRestrict (relationInverse g Y X hg.1)
        (isRelation (relationInverse g Y X hg.1)
          (relationRange g (isRelation g Y X hg.1)) Y
          (isFunctionFrom_relationInverse_of_injective hg hinj).1)
        (X \ A))
      (X \ A)
      (relationImage (relationInverse g Y X hg.1)
        (relationRange g (isRelation g Y X hg.1)) Y
        (isFunctionFrom_relationInverse_of_injective hg hinj).1
        (X \ A)) := by
  let hInv := isFunctionFrom_relationInverse_of_injective hg hinj
  let ran := relationRange g (isRelation g Y X hg.1)
  let inv := relationInverse g Y X hg.1
  let hR := isRelation inv ran Y hInv.1
  let S := X \ A
  let img := relationImage inv ran Y hInv.1 S
  let restr := relRestrict inv hR S
  have hrel : IsRelationFrom restr S img := by
    intro p hp
    rcases (mem_relRestrict_iff inv hR S p).mp hp with ⟨hform, _⟩
    rcases hform with ⟨x, y, hx, hy, rfl, hxy, hxS⟩
    refine (mem_cartesianProduct_iff' S img (orderedPair x y hx hy)).mpr
      ⟨x, y, hx, hy, rfl, hxS, ?_⟩
    exact (mem_relationImage_iff' inv ran Y hInv.1 S y).mpr ⟨x, hx, hy, hxS, hxy⟩
  have hfun : IsFunction restr := by
    refine ⟨isRelation restr S img hrel, ?_⟩
    intro x y y' hx hy hy' hmem hmem'
    rcases (mem_relRestrict_iff' inv hR S hx hy).mp hmem with ⟨hxy, _⟩
    rcases (mem_relRestrict_iff' inv hR S hx hy').mp hmem' with ⟨hxy', _⟩
    exact hInv.2.2 hx hy hy' hxy hxy'
  have hdom : relationDomain restr (isRelation restr S img hrel) = S := by
    apply extensionality
    intro x
    constructor
    · intro hxdom
      rcases (mem_relationDomain_iff' restr (isRelation restr S img hrel) x).mp hxdom with
        ⟨y, hx, hy, hxy⟩
      exact ((mem_relRestrict_iff' inv hR S hx hy).mp hxy).2
    · intro hxS
      have hxRan : x ∈ ran := hcomp x hxS
      have hx : IsElement x := mem_implies_isElement x S hxS
      have hxdomInv : x ∈ relationDomain inv hR := hInv.domain_eq.symm ▸ hxRan
      obtain ⟨hy, hxy⟩ := mem_functionValue_iff inv hR x hx hInv.2 hxdomInv
      exact (mem_relationDomain_iff' restr (isRelation restr S img hrel) x).mpr
        ⟨functionValue inv hR x hx hInv.2 hxdomInv, hx, hy,
          (mem_relRestrict_iff' inv hR S hx hy).mpr ⟨hxy, hxS⟩⟩
  have hinjR : IsInjective restr := by
    refine ⟨hfun, ?_⟩
    intro hfun' x x' hx hx' hxdom hx'dom hval
    obtain ⟨hy, hmem⟩ := mem_functionValue_iff restr hfun'.1 x hx hfun' hxdom
    obtain ⟨hy', hmem'⟩ := mem_functionValue_iff restr hfun'.1 x' hx' hfun' hx'dom
    have hmem' :=
      orderedPair_mem_right (x := x')
        (y := functionValue restr hfun'.1 x' hx' hfun' hx'dom)
        (y' := functionValue restr hfun'.1 x hx hfun' hxdom)
        hx' hy' hy hval.symm hmem'
    rcases (mem_relRestrict_iff' inv hR S hx hy).mp hmem with ⟨hinv, _⟩
    rcases (mem_relRestrict_iff' inv hR S hx' hy).mp hmem' with ⟨hinv', _⟩
    let y := functionValue restr hfun'.1 x hx hfun' hxdom
    have hgx : orderedPair y x hy hx ∈ g :=
      (mem_relationInverse_iff'' g Y X hg.1 hx hy).mp hinv
    have hgx' : orderedPair y x' hy hx' ∈ g :=
      (mem_relationInverse_iff'' g Y X hg.1 hx' hy).mp hinv'
    exact hg.2.2 hy hx hx' hgx hgx'
  have hsurj : IsSurjectiveOnto restr img := by
    refine ⟨hfun, ?_⟩
    apply extensionality
    intro y
    constructor
    · intro hyRan
      rcases (mem_relationRange_iff' restr hfun.1 y).mp hyRan with ⟨x, hx, hy, hxy⟩
      rcases (mem_relRestrict_iff' inv hR S hx hy).mp hxy with ⟨hxyInv, hxS⟩
      exact (mem_relationImage_iff' inv ran Y hInv.1 S y).mpr ⟨x, hx, hy, hxS, hxyInv⟩
    · intro hyImg
      rcases (mem_relationImage_iff' inv ran Y hInv.1 S y).mp hyImg with ⟨x, hx, hy, hxyS⟩
      rcases hxyS with ⟨hxS, hxy⟩
      exact (mem_relationRange_iff' restr hfun.1 y).mpr
        ⟨x, hx, hy, (mem_relRestrict_iff' inv hR S hx hy).mpr ⟨hxy, hxS⟩⟩
  exact ⟨⟨hrel, hfun, hdom⟩, hinjR, hsurj⟩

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

/-- The image of the least closed class and the preimage of its complement share no member. -/
theorem sbImage_disjoint_inverseImage {f g X Y : Class}
    (hf : IsFunctionFrom f X Y) (hg : IsFunctionFrom g Y X) (hgInj : IsInjective g)
    {y : Class} (hy : y ∈ relationImage f X Y hf.1 (sbChain f g X Y hf.1 hg.1)) :
    y ∉ relationImage (relationInverse g Y X hg.1)
      (relationRange g (isRelation g Y X hg.1)) Y
      (isFunctionFrom_relationInverse_of_injective hg hgInj).1
      (X \ sbChain f g X Y hf.1 hg.1) := by
  intro hyPre
  let A := sbChain f g X Y hf.1 hg.1
  let hInv := isFunctionFrom_relationInverse_of_injective hg hgInj
  rcases (mem_relationImage_iff' (relationInverse g Y X hg.1)
      (relationRange g (isRelation g Y X hg.1)) Y hInv.1 (X \ A) y).mp hyPre with
    ⟨x', hx', hy', hx'comp, hinv⟩
  have hyx' : orderedPair y x' hy' hx' ∈ g :=
    (mem_relationInverse_iff'' g Y X hg.1 hx' hy').mp hinv
  have hx'img : x' ∈ sbImage f g X Y hf.1 hg.1 A :=
    (mem_relationImage_iff' g Y X hg.1 (relationImage f X Y hf.1 A) x').mpr
      ⟨y, hy', hx', hy, hyx'⟩
  have hx'A : x' ∈ A := (sbChain_closed hf.1 hg.1).2 x' hx'img
  exact ((mem_sdiff_iff' X A x').mp hx'comp).2 hx'A

/-- The union of that image and that preimage is the codomain. -/
theorem sbImage_union_inverseImage {f g X Y : Class}
    (hf : IsFunctionFrom f X Y) (hg : IsFunctionFrom g Y X) (hgInj : IsInjective g) :
    relationImage f X Y hf.1 (sbChain f g X Y hf.1 hg.1) ∪
      relationImage (relationInverse g Y X hg.1)
        (relationRange g (isRelation g Y X hg.1)) Y
        (isFunctionFrom_relationInverse_of_injective hg hgInj).1
        (X \ sbChain f g X Y hf.1 hg.1) = Y := by
  let A := sbChain f g X Y hf.1 hg.1
  let hInv := isFunctionFrom_relationInverse_of_injective hg hgInj
  let ran := relationRange g (isRelation g Y X hg.1)
  let inv := relationInverse g Y X hg.1
  let img := relationImage f X Y hf.1 A
  let pre := relationImage inv ran Y hInv.1 (X \ A)
  apply extensionality
  intro y
  constructor
  · intro hyU
    rcases (mem_binaryUnion_iff' img pre y).mp hyU with hyImg | hyPre
    · rcases (mem_relationImage_iff' f X Y hf.1 A y).mp hyImg with ⟨x, hx, hy, _, hxy⟩
      exact mem_isRelationFrom_right hx hy hf.1 hxy
    · rcases (mem_relationImage_iff' inv ran Y hInv.1 (X \ A) y).mp hyPre with
        ⟨x, hx, hy, _, hinv⟩
      have hgy : orderedPair y x hy hx ∈ g :=
        (mem_relationInverse_iff'' g Y X hg.1 hx hy).mp hinv
      exact mem_isRelationFrom_left hy hx hg.1 hgy
  · intro hyY
    by_cases hyImg : y ∈ img
    · exact (mem_binaryUnion_iff' img pre y).mpr (Or.inl hyImg)
    · have hyE : IsElement y := mem_implies_isElement y Y hyY
      have hgv : functionValue g (isRelation g Y X hg.1) y hyE hg.2 (sb_mem_domain hg hyY) ∉ A :=
        not_mem_sbChain_of_not_mem_image hf.1 hg hgInj hyY hyE hyImg
      obtain ⟨hx, hxy⟩ :=
        mem_functionValue_iff g (isRelation g Y X hg.1) y hyE hg.2 (sb_mem_domain hg hyY)
      let x := functionValue g (isRelation g Y X hg.1) y hyE hg.2 (sb_mem_domain hg hyY)
      have hxX : x ∈ X := mem_isRelationFrom_right hyE hx hg.1 hxy
      have hxComp : x ∈ X \ A := (mem_sdiff_iff' X A x).mpr ⟨hxX, hgv⟩
      have hinv : orderedPair x y hx hyE ∈ inv :=
        (mem_relationInverse_iff'' g Y X hg.1 hx hyE).mpr hxy
      exact (mem_binaryUnion_iff' img pre y).mpr (Or.inr
        ((mem_relationImage_iff' inv ran Y hInv.1 (X \ A) y).mpr ⟨x, hx, hyE, hxComp, hinv⟩))

/-- A union of bijections on disjoint classes, onto disjoint classes, is a bijection of the unions. -/
theorem isBijectiveFrom_binaryUnion {F G S S' T T' : Class}
    (hF : IsBijectiveFrom F S T) (hG : IsBijectiveFrom G S' T')
    (hdisjS : ∀ x, x ∈ S → x ∉ S') (hdisjT : ∀ y, y ∈ T → y ∉ T') :
    IsBijectiveFrom (F ∪ G) (S ∪ S') (T ∪ T') := by
  have hrel : IsRelationFrom (F ∪ G) (S ∪ S') (T ∪ T') := by
    intro p hp
    rcases (mem_binaryUnion_iff' F G p).mp hp with hpF | hpG
    · rcases (mem_cartesianProduct_iff' S T p).mp (hF.1.1 hpF) with
        ⟨x, y, hx, hy, rfl, hxS, hyT⟩
      exact (mem_cartesianProduct_iff' (S ∪ S') (T ∪ T') (orderedPair x y hx hy)).mpr
        ⟨x, y, hx, hy, rfl,
          (mem_binaryUnion_iff' S S' x).mpr (Or.inl hxS),
          (mem_binaryUnion_iff' T T' y).mpr (Or.inl hyT)⟩
    · rcases (mem_cartesianProduct_iff' S' T' p).mp (hG.1.1 hpG) with
        ⟨x, y, hx, hy, rfl, hxS, hyT⟩
      exact (mem_cartesianProduct_iff' (S ∪ S') (T ∪ T') (orderedPair x y hx hy)).mpr
        ⟨x, y, hx, hy, rfl,
          (mem_binaryUnion_iff' S S' x).mpr (Or.inr hxS),
          (mem_binaryUnion_iff' T T' y).mpr (Or.inr hyT)⟩
  have hfun : IsFunction (F ∪ G) := by
    refine ⟨isRelation (F ∪ G) (S ∪ S') (T ∪ T') hrel, ?_⟩
    intro x y y' hx hy hy' hxy hxy'
    rcases (mem_binaryUnion_iff' F G (orderedPair x y hx hy)).mp hxy with hFxy | hGxy
    · rcases (mem_binaryUnion_iff' F G (orderedPair x y' hx hy')).mp hxy' with hFxy' | hGxy'
      · exact hF.1.2.2 hx hy hy' hFxy hFxy'
      · exact False.elim ((hdisjS x (mem_isRelationFrom_left hx hy hF.1.1 hFxy))
          (mem_isRelationFrom_left hx hy' hG.1.1 hGxy'))
    · rcases (mem_binaryUnion_iff' F G (orderedPair x y' hx hy')).mp hxy' with hFxy' | hGxy'
      · exact False.elim ((hdisjS x (mem_isRelationFrom_left hx hy' hF.1.1 hFxy'))
          (mem_isRelationFrom_left hx hy hG.1.1 hGxy))
      · exact hG.1.2.2 hx hy hy' hGxy hGxy'
  have hdom : relationDomain (F ∪ G) (isRelation (F ∪ G) (S ∪ S') (T ∪ T') hrel) =
      S ∪ S' := by
    apply extensionality
    intro x
    constructor
    · intro hxdom
      rcases (mem_relationDomain_iff' (F ∪ G)
          (isRelation (F ∪ G) (S ∪ S') (T ∪ T') hrel) x).mp hxdom with ⟨y, hx, hy, hxy⟩
      rcases (mem_binaryUnion_iff' F G (orderedPair x y hx hy)).mp hxy with hFxy | hGxy
      · have hxdomF : x ∈ relationDomain F (isRelation F S T hF.1.1) :=
          (mem_relationDomain_iff' F (isRelation F S T hF.1.1) x).mpr ⟨y, hx, hy, hFxy⟩
        exact (mem_binaryUnion_iff' S S' x).mpr (Or.inl (hF.1.domain_eq ▸ hxdomF))
      · have hxdomG : x ∈ relationDomain G (isRelation G S' T' hG.1.1) :=
          (mem_relationDomain_iff' G (isRelation G S' T' hG.1.1) x).mpr ⟨y, hx, hy, hGxy⟩
        exact (mem_binaryUnion_iff' S S' x).mpr (Or.inr (hG.1.domain_eq ▸ hxdomG))
    · intro hx
      rcases (mem_binaryUnion_iff' S S' x).mp hx with hxS | hxS'
      · have hxE : IsElement x := mem_implies_isElement x S hxS
        have hxdomF : x ∈ relationDomain F (isRelation F S T hF.1.1) :=
          hF.1.domain_eq.symm ▸ hxS
        obtain ⟨hy, hxy⟩ :=
          mem_functionValue_iff F (isRelation F S T hF.1.1) x hxE hF.1.2 hxdomF
        exact (mem_relationDomain_iff' (F ∪ G)
            (isRelation (F ∪ G) (S ∪ S') (T ∪ T') hrel) x).mpr
          ⟨functionValue F (isRelation F S T hF.1.1) x hxE hF.1.2 hxdomF, hxE, hy,
            (mem_binaryUnion_iff' F G
              (orderedPair x (functionValue F (isRelation F S T hF.1.1) x hxE hF.1.2 hxdomF)
                hxE hy)).mpr (Or.inl hxy)⟩
      · have hxE : IsElement x := mem_implies_isElement x S' hxS'
        have hxdomG : x ∈ relationDomain G (isRelation G S' T' hG.1.1) :=
          hG.1.domain_eq.symm ▸ hxS'
        obtain ⟨hy, hxy⟩ :=
          mem_functionValue_iff G (isRelation G S' T' hG.1.1) x hxE hG.1.2 hxdomG
        exact (mem_relationDomain_iff' (F ∪ G)
            (isRelation (F ∪ G) (S ∪ S') (T ∪ T') hrel) x).mpr
          ⟨functionValue G (isRelation G S' T' hG.1.1) x hxE hG.1.2 hxdomG, hxE, hy,
            (mem_binaryUnion_iff' F G
              (orderedPair x (functionValue G (isRelation G S' T' hG.1.1) x hxE hG.1.2 hxdomG)
                hxE hy)).mpr (Or.inr hxy)⟩
  have hinj : IsInjective (F ∪ G) := by
    refine ⟨hfun, ?_⟩
    intro hfun' x x' hx hx' hxdom hx'dom hval
    obtain ⟨hy, hmem⟩ := mem_functionValue_iff (F ∪ G) hfun'.1 x hx hfun' hxdom
    obtain ⟨hy', hmem'⟩ := mem_functionValue_iff (F ∪ G) hfun'.1 x' hx' hfun' hx'dom
    have hmem' :=
      orderedPair_mem_right (x := x')
        (y := functionValue (F ∪ G) hfun'.1 x' hx' hfun' hx'dom)
        (y' := functionValue (F ∪ G) hfun'.1 x hx hfun' hxdom)
        hx' hy' hy hval.symm hmem'
    let y := functionValue (F ∪ G) hfun'.1 x hx hfun' hxdom
    rcases (mem_binaryUnion_iff' F G (orderedPair x y hx hy)).mp hmem with hFx | hGx
    · rcases (mem_binaryUnion_iff' F G (orderedPair x' y hx' hy)).mp hmem' with hFx' | hGx'
      · exact IsInjective.eq_of_mem hF.2.1 hx hx' hy hFx hFx'
      · exact False.elim ((hdisjT y (mem_isRelationFrom_right hx hy hF.1.1 hFx))
          (mem_isRelationFrom_right hx' hy hG.1.1 hGx'))
    · rcases (mem_binaryUnion_iff' F G (orderedPair x' y hx' hy)).mp hmem' with hFx' | hGx'
      · exact False.elim ((hdisjT y (mem_isRelationFrom_right hx' hy hF.1.1 hFx'))
          (mem_isRelationFrom_right hx hy hG.1.1 hGx))
      · exact IsInjective.eq_of_mem hG.2.1 hx hx' hy hGx hGx'
  have hsurj : IsSurjectiveOnto (F ∪ G) (T ∪ T') := by
    refine ⟨hfun, ?_⟩
    apply extensionality
    intro y
    constructor
    · intro hyRan
      rcases (mem_relationRange_iff' (F ∪ G) hfun.1 y).mp hyRan with ⟨x, hx, hy, hxy⟩
      rcases (mem_binaryUnion_iff' F G (orderedPair x y hx hy)).mp hxy with hFxy | hGxy
      · rcases hF.2.2 with ⟨hFf, hFr⟩
        exact (mem_binaryUnion_iff' T T' y).mpr (Or.inl
          (hFr ▸ (mem_relationRange_iff' F hFf.1 y).mpr ⟨x, hx, hy, hFxy⟩))
      · rcases hG.2.2 with ⟨hGf, hGr⟩
        exact (mem_binaryUnion_iff' T T' y).mpr (Or.inr
          (hGr ▸ (mem_relationRange_iff' G hGf.1 y).mpr ⟨x, hx, hy, hGxy⟩))
    · intro hyU
      rcases (mem_binaryUnion_iff' T T' y).mp hyU with hyT | hyT'
      · rcases hF.2.2 with ⟨hFf, hFr⟩
        have hyF : y ∈ relationRange F hFf.1 := hFr.symm ▸ hyT
        rcases (mem_relationRange_iff' F hFf.1 y).mp hyF with ⟨x, hx, hy, hxy⟩
        exact (mem_relationRange_iff' (F ∪ G) hfun.1 y).mpr
          ⟨x, hx, hy, (mem_binaryUnion_iff' F G (orderedPair x y hx hy)).mpr (Or.inl hxy)⟩
      · rcases hG.2.2 with ⟨hGf, hGr⟩
        have hyG : y ∈ relationRange G hGf.1 := hGr.symm ▸ hyT'
        rcases (mem_relationRange_iff' G hGf.1 y).mp hyG with ⟨x, hx, hy, hxy⟩
        exact (mem_relationRange_iff' (F ∪ G) hfun.1 y).mpr
          ⟨x, hx, hy, (mem_binaryUnion_iff' F G (orderedPair x y hx hy)).mpr (Or.inr hxy)⟩
  exact ⟨⟨hrel, hfun, hdom⟩, hinj, hsurj⟩

theorem schroeder_bernstein {X Y : Class} (hXY : embedsInto X Y) (hYX : embedsInto Y X) :
    ∃ h, IsBijectiveFrom h X Y := by
  rcases hXY with ⟨f, hf, hfInj⟩
  rcases hYX with ⟨g, hg, hgInj⟩
  let A := sbChain f g X Y hf.1 hg.1
  have hSub : A ⊆ X := sbChain_subset hf.1 hg.1
  have hF := isBijectiveFrom_relRestrict_of_injective hf hfInj hSub
  have hOut : (X \ A) ⊆ relationRange g (isRelation g Y X hg.1) := by
    intro x hx
    rcases (mem_sdiff_iff' X A x).mp hx with ⟨hxX, hxA⟩
    exact mem_range_of_not_mem_sbChain hf.1 hg.1 hxX hxA
  have hG := isBijectiveFrom_inverse_relRestrict hg hgInj hOut
  have hdisjS : ∀ x, x ∈ A → x ∉ X \ A := by
    intro x hxA hxC
    exact ((mem_sdiff_iff' X A x).mp hxC).2 hxA
  have hdisjT : ∀ y, y ∈ relationImage f X Y hf.1 A →
      y ∉ relationImage (relationInverse g Y X hg.1)
        (relationRange g (isRelation g Y X hg.1)) Y
        (isFunctionFrom_relationInverse_of_injective hg hgInj).1 (X \ A) :=
    fun y hyImg => sbImage_disjoint_inverseImage hf hg hgInj hyImg
  have hUnion := isBijectiveFrom_binaryUnion hF hG hdisjS hdisjT
  have hDom : A ∪ (X \ A) = X := by
    apply extensionality
    intro x
    constructor
    · intro hx
      rcases (mem_binaryUnion_iff' A (X \ A) x).mp hx with hxA | hxC
      · exact hSub x hxA
      · exact ((mem_sdiff_iff' X A x).mp hxC).1
    · intro hxX
      by_cases hxA : x ∈ A
      · exact (mem_binaryUnion_iff' A (X \ A) x).mpr (Or.inl hxA)
      · exact (mem_binaryUnion_iff' A (X \ A) x).mpr
          (Or.inr ((mem_sdiff_iff' X A x).mpr ⟨hxX, hxA⟩))
  have hCod := sbImage_union_inverseImage hf hg hgInj
  let h := relRestrict f (isRelation f X Y hf.1) A ∪
    relRestrict (relationInverse g Y X hg.1)
      (isRelation (relationInverse g Y X hg.1)
        (relationRange g (isRelation g Y X hg.1)) Y
        (isFunctionFrom_relationInverse_of_injective hg hgInj).1)
      (X \ A)
  have hrel : IsRelationFrom h X Y := by
    intro p hp
    have hp' := hUnion.1.1 hp
    rw [hDom, hCod] at hp'
    exact hp'
  have hdom : relationDomain h (isRelation h X Y hrel) = X :=
    hUnion.1.domain_eq.trans hDom
  have hsurj : IsSurjectiveOnto h Y := by
    rcases hUnion.2.2 with ⟨hfun, hran⟩
    exact ⟨hUnion.1.2, hran.trans hCod⟩
  exact ⟨h, ⟨⟨hrel, hUnion.1.2, hdom⟩, hUnion.2.1, hsurj⟩⟩

end MkLib
