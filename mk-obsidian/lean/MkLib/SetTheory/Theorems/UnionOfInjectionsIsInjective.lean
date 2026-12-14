/-
  mklib:link node=wiki-nodes/set-theory/union-of-injections-is-injective.md
-/

import MkLib.MemImpliesIsElement
import MkLib.SetTheory.Axioms.Extensionality
import MkLib.SetTheory.Definitions.Classes.Union
import MkLib.SetTheory.Definitions.Functions.FunctionFrom
import MkLib.SetTheory.Definitions.Functions.FunctionValue
import MkLib.SetTheory.Definitions.Functions.Injective
import MkLib.SetTheory.Definitions.PairsAndProducts.CartesianProduct
import MkLib.SetTheory.Definitions.Relations.RelationDomain
import MkLib.SetTheory.Theorems.RelationComposeIsFunction

namespace MkLib

theorem isFunctionFrom_union_of_injective {f g X X' Y Y' : Class}
    (hf : IsFunctionFrom f X Y) (hfInj : IsInjective f)
    (hg : IsFunctionFrom g X' Y') (hgInj : IsInjective g)
    (hX : ∀ x, x ∈ X → x ∉ X')
    (hY : ∀ y, y ∈ Y → y ∉ Y') :
    IsFunctionFrom (f ∪ g) (X ∪ X') (Y ∪ Y') ∧ IsInjective (f ∪ g) := by
  -- mklib:note human 2026-12-12: the note leaves out the elementwise passage into the product of the unions; the human called that chase unnecessary for a reader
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
  -- mklib:note human 2026-12-12: the note does not unfold why a pair in one summand has its first component in that summand's class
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
  -- mklib:note human 2026-12-12: the note does not spell the return from a member of either class into the domain of the union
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
  -- mklib:note human 2026-12-12: the note does not unfold why a pair in one summand has its second component in that summand's class
  have hinj : IsInjective (f ∪ g) := by
    refine ⟨hfun, ?_⟩
    intro hfun' x x' hx hx' hxdom hx'dom hval
    obtain ⟨hy, hmem⟩ := mem_functionValue_iff (f ∪ g) hfun'.1 x hx hfun' hxdom
    obtain ⟨hy', hmem'⟩ := mem_functionValue_iff (f ∪ g) hfun'.1 x' hx' hfun' hx'dom
    have hmem' :=
      orderedPair_mem_right (x := x')
        (y := functionValue (f ∪ g) hfun'.1 x' hx' hfun' hx'dom)
        (y' := functionValue (f ∪ g) hfun'.1 x hx hfun' hxdom)
        hx' hy' hy hval.symm hmem'
    let y := functionValue (f ∪ g) hfun'.1 x hx hfun' hxdom
    rcases (mem_binaryUnion_iff' f g (orderedPair x y hx hy)).mp hmem with hpf | hpg
    · rcases (mem_binaryUnion_iff' f g (orderedPair x' y hx' hy)).mp hmem' with hpf' | hpg'
      · exact IsInjective.eq_of_mem hfInj hx hx' hy hpf hpf'
      · exact False.elim ((hY y (mem_isRelationFrom_right hx hy hf.1 hpf))
          (mem_isRelationFrom_right hx' hy hg.1 hpg'))
    · rcases (mem_binaryUnion_iff' f g (orderedPair x' y hx' hy)).mp hmem' with hpf' | hpg'
      · exact False.elim ((hY y (mem_isRelationFrom_right hx' hy hf.1 hpf'))
          (mem_isRelationFrom_right hx hy hg.1 hpg))
      · exact IsInjective.eq_of_mem hgInj hx hx' hy hpg hpg'
  exact ⟨⟨hrel, hfun, hdom⟩, hinj⟩

end MkLib
