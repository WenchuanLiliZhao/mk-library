/-
  mklib:link node=wiki-nodes/set-theory/union-of-surjections-is-surjective.md
-/

import MkLib.MemImpliesIsElement
import MkLib.SetTheory.Axioms.Extensionality
import MkLib.SetTheory.Definitions.Classes.Union
import MkLib.SetTheory.Definitions.Functions.FunctionFrom
import MkLib.SetTheory.Definitions.Functions.FunctionValue
import MkLib.SetTheory.Definitions.Functions.Surjective
import MkLib.SetTheory.Definitions.PairsAndProducts.CartesianProduct
import MkLib.SetTheory.Definitions.Relations.RelationDomain
import MkLib.SetTheory.Definitions.Relations.RelationRange
import MkLib.SetTheory.Theorems.RelationComposeIsFunction

namespace MkLib

theorem isFunctionFrom_union_of_surjective {f g X X' Y Y' : Class}
    (hf : IsFunctionFrom f X Y) (hfSurj : IsSurjectiveOnto f Y)
    (hg : IsFunctionFrom g X' Y') (hgSurj : IsSurjectiveOnto g Y')
    (hX : ∀ x, x ∈ X → x ∉ X') :
    IsFunctionFrom (f ∪ g) (X ∪ X') (Y ∪ Y') ∧ IsSurjectiveOnto (f ∪ g) (Y ∪ Y') := by
  have hrel : IsRelationFrom (f ∪ g) (X ∪ X') (Y ∪ Y') := by
    intro p hp
    rcases (mem_binaryUnion_iff' f g p).mp hp with hpf | hpg
    · rcases (mem_cartesianProduct_iff' X Y p).mp (hf.1 hpf) with
        ⟨x, y, hx, hy, rfl, hxX, hyY⟩
      exact (mem_cartesianProduct_iff' (X ∪ X') (Y ∪ Y') (orderedPair x y hx hy)).mpr
        ⟨x, y, hx, hy, rfl,
          (mem_binaryUnion_iff' X X' x).mpr (Or.inl hxX),
          (mem_binaryUnion_iff' Y Y' y).mpr (Or.inl hyY)⟩
    · rcases (mem_cartesianProduct_iff' X' Y' p).mp (hg.1 hpg) with
        ⟨x, y, hx, hy, rfl, hxX, hyY⟩
      exact (mem_cartesianProduct_iff' (X ∪ X') (Y ∪ Y') (orderedPair x y hx hy)).mpr
        ⟨x, y, hx, hy, rfl,
          (mem_binaryUnion_iff' X X' x).mpr (Or.inr hxX),
          (mem_binaryUnion_iff' Y Y' y).mpr (Or.inr hyY)⟩
  have hfun : IsFunction (f ∪ g) := by
    refine ⟨isRelation (f ∪ g) (X ∪ X') (Y ∪ Y') hrel, ?_⟩
    intro x y y' hx hy hy' hxy hxy'
    rcases (mem_binaryUnion_iff' f g (orderedPair x y hx hy)).mp hxy with hpf | hpg
    · rcases (mem_binaryUnion_iff' f g (orderedPair x y' hx hy')).mp hxy' with hpf' | hpg'
      · exact hf.2.2 hx hy hy' hpf hpf'
      · exact False.elim ((hX x (mem_isRelationFrom_left hx hy hf.1 hpf))
          (mem_isRelationFrom_left hx hy' hg.1 hpg'))
    · rcases (mem_binaryUnion_iff' f g (orderedPair x y' hx hy')).mp hxy' with hpf' | hpg'
      · exact False.elim ((hX x (mem_isRelationFrom_left hx hy' hf.1 hpf'))
          (mem_isRelationFrom_left hx hy hg.1 hpg))
      · exact hg.2.2 hx hy hy' hpg hpg'
  have hdom : relationDomain (f ∪ g) (isRelation (f ∪ g) (X ∪ X') (Y ∪ Y') hrel) =
      X ∪ X' := by
    apply extensionality
    intro x
    constructor
    · intro hxdom
      rcases (mem_relationDomain_iff' (f ∪ g)
          (isRelation (f ∪ g) (X ∪ X') (Y ∪ Y') hrel) x).mp hxdom with ⟨y, hx, hy, hxy⟩
      rcases (mem_binaryUnion_iff' f g (orderedPair x y hx hy)).mp hxy with hpf | hpg
      · have hxdomf : x ∈ relationDomain f (isRelation f X Y hf.1) :=
          (mem_relationDomain_iff' f (isRelation f X Y hf.1) x).mpr ⟨y, hx, hy, hpf⟩
        exact (mem_binaryUnion_iff' X X' x).mpr (Or.inl (hf.domain_eq ▸ hxdomf))
      · have hxdomg : x ∈ relationDomain g (isRelation g X' Y' hg.1) :=
          (mem_relationDomain_iff' g (isRelation g X' Y' hg.1) x).mpr ⟨y, hx, hy, hpg⟩
        exact (mem_binaryUnion_iff' X X' x).mpr (Or.inr (hg.domain_eq ▸ hxdomg))
    · intro hx
      rcases (mem_binaryUnion_iff' X X' x).mp hx with hxX | hxX'
      · have hxE : IsElement x := mem_implies_isElement x X hxX
        have hxdomf : x ∈ relationDomain f (isRelation f X Y hf.1) :=
          hf.domain_eq.symm ▸ hxX
        obtain ⟨hy, hxy⟩ :=
          mem_functionValue_iff f (isRelation f X Y hf.1) x hxE hf.2 hxdomf
        exact (mem_relationDomain_iff' (f ∪ g)
            (isRelation (f ∪ g) (X ∪ X') (Y ∪ Y') hrel) x).mpr
          ⟨functionValue f (isRelation f X Y hf.1) x hxE hf.2 hxdomf, hxE, hy,
            (mem_binaryUnion_iff' f g
              (orderedPair x (functionValue f (isRelation f X Y hf.1) x hxE hf.2 hxdomf)
                hxE hy)).mpr (Or.inl hxy)⟩
      · have hxE : IsElement x := mem_implies_isElement x X' hxX'
        have hxdomg : x ∈ relationDomain g (isRelation g X' Y' hg.1) :=
          hg.domain_eq.symm ▸ hxX'
        obtain ⟨hy, hxy⟩ :=
          mem_functionValue_iff g (isRelation g X' Y' hg.1) x hxE hg.2 hxdomg
        exact (mem_relationDomain_iff' (f ∪ g)
            (isRelation (f ∪ g) (X ∪ X') (Y ∪ Y') hrel) x).mpr
          ⟨functionValue g (isRelation g X' Y' hg.1) x hxE hg.2 hxdomg, hxE, hy,
            (mem_binaryUnion_iff' f g
              (orderedPair x (functionValue g (isRelation g X' Y' hg.1) x hxE hg.2 hxdomg)
                hxE hy)).mpr (Or.inr hxy)⟩
  have hsurj : IsSurjectiveOnto (f ∪ g) (Y ∪ Y') := by
    refine ⟨hfun, ?_⟩
    apply extensionality
    intro y
    constructor
    · intro hyRan
      rcases (mem_relationRange_iff' (f ∪ g) hfun.1 y).mp hyRan with ⟨x, hx, hy, hxy⟩
      rcases (mem_binaryUnion_iff' f g (orderedPair x y hx hy)).mp hxy with hfxy | hgxy
      · rcases hfSurj with ⟨hFf, hFr⟩
        exact (mem_binaryUnion_iff' Y Y' y).mpr (Or.inl
          (hFr ▸ (mem_relationRange_iff' f hFf.1 y).mpr ⟨x, hx, hy, hfxy⟩))
      · rcases hgSurj with ⟨hGf, hGr⟩
        exact (mem_binaryUnion_iff' Y Y' y).mpr (Or.inr
          (hGr ▸ (mem_relationRange_iff' g hGf.1 y).mpr ⟨x, hx, hy, hgxy⟩))
    · intro hyU
      rcases (mem_binaryUnion_iff' Y Y' y).mp hyU with hyY | hyY'
      · rcases hfSurj with ⟨hFf, hFr⟩
        have hyF : y ∈ relationRange f hFf.1 := hFr.symm ▸ hyY
        rcases (mem_relationRange_iff' f hFf.1 y).mp hyF with ⟨x, hx, hy, hxy⟩
        exact (mem_relationRange_iff' (f ∪ g) hfun.1 y).mpr
          ⟨x, hx, hy, (mem_binaryUnion_iff' f g (orderedPair x y hx hy)).mpr (Or.inl hxy)⟩
      · rcases hgSurj with ⟨hGf, hGr⟩
        have hyG : y ∈ relationRange g hGf.1 := hGr.symm ▸ hyY'
        rcases (mem_relationRange_iff' g hGf.1 y).mp hyG with ⟨x, hx, hy, hxy⟩
        exact (mem_relationRange_iff' (f ∪ g) hfun.1 y).mpr
          ⟨x, hx, hy, (mem_binaryUnion_iff' f g (orderedPair x y hx hy)).mpr (Or.inr hxy)⟩
  exact ⟨⟨hrel, hfun, hdom⟩, hsurj⟩

end MkLib
