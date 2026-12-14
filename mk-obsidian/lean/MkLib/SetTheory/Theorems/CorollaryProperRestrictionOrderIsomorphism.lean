/-
  mklib:link node=wiki-nodes/set-theory/proper-restriction-of-an-order-isomorphism.md
-/

import MkLib.SetTheory.Definitions.Functions.Bijective
import MkLib.SetTheory.Definitions.PairsAndProducts.CartesianProduct
import MkLib.SetTheory.Definitions.Functions.FunctionFrom
import MkLib.SetTheory.Definitions.Functions.FunctionValue
import MkLib.SetTheory.Definitions.Orderings.OrderIsomorphism
import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Definitions.Relations.RelationDomain
import MkLib.SetTheory.Definitions.Relations.RelationImage
import MkLib.SetTheory.Definitions.Relations.RelationRange
import MkLib.MemImpliesIsElement
import MkLib.SetTheory.Axioms.Extensionality
import MkLib.SetTheory.Definitions.Relations.RelationRestrictionToSubclass
import MkLib.SetTheory.Theorems.RelationComposeIsFunction

namespace Exists

/-- The witness of an existential whose witness is a proposition. -/
private theorem fst {p : Prop} {q : p → Prop} (h : ∃ hp : p, q hp) : p :=
  h.elim fun hp _ => hp

/-- The property proved of that witness. -/
private theorem snd {p : Prop} {q : p → Prop} (h : ∃ hp : p, q hp) : q (fst h) :=
  h.elim fun hp hq => proof_irrel hp (fst h) ▸ hq

end Exists

namespace MkLib

theorem relationDomain_relRestrict {f X S cod : Class} (hR : ∃ X Y, IsRelationFrom f X Y)
    (hdom : relationDomain f hR = X) (hS : S ⊆ X)
    (hrel : IsRelationFrom (relRestrict f hR S) S cod) :
    relationDomain (relRestrict f hR S) ⟨S, cod, hrel⟩ = S := by
  apply extensionality
  intro x
  constructor
  · intro hx
    rw [mem_relationDomain_iff'] at hx
    rcases hx with ⟨y, hx', hy, hxy⟩
    rcases (mem_relRestrict_iff' f hR S hx' hy).mp hxy with ⟨_, hSx⟩
    exact hSx
  · intro hSx
    rw [mem_relationDomain_iff']
    have hxdom : x ∈ relationDomain f hR := hdom.symm ▸ hS x hSx
    rcases (mem_relationDomain_iff' f hR x).mp hxdom with ⟨y, hx', hy, hxy⟩
    refine ⟨y, hx', hy, ?_⟩
    exact (mem_relRestrict_iff' f hR S hx' hy).mpr ⟨hxy, hSx⟩

theorem isFunctionFrom_relRestrict {f X Y S : Class} (hf : IsFunctionFrom f X Y) (hS : S ⊆ X)
    (hdom : relationDomain f (isRelation f X Y hf.1) = X) :
    IsFunctionFrom (relRestrict f (isRelation f X Y hf.1) S) S
      (relationImage f X Y hf.toRelationFrom S) := by
  let hR := isRelation f X Y hf.1
  let img := relationImage f X Y hf.toRelationFrom S
  have hrel : IsRelationFrom (relRestrict f hR S) S img := by
    intro p hp
    rcases (mem_relRestrict_iff f hR S p).mp hp with ⟨hform, _⟩
    rcases hform with ⟨x, y, hx, hy, rfl, hxy, hSx⟩
    refine (mem_cartesianProduct_iff' S img _).mpr ⟨_, _, hx, hy, rfl, hSx, ?_⟩
    rw [mem_relationImage_iff' f X Y hf.toRelationFrom S y]
    exact ⟨x, hx, hy, hSx, hxy⟩
  refine ⟨hrel, ⟨isRelation (relRestrict f hR S) S img hrel, ?_⟩,
    relationDomain_relRestrict hR hdom hS hrel⟩
  intro x y y' hx hy hy' hmem hmem'
  rcases (mem_relRestrict_iff' f hR S hx hy).mp hmem with ⟨hxy, _⟩
  rcases (mem_relRestrict_iff' f hR S hx hy').mp hmem' with ⟨hxy', _⟩
  exact hf.2.2 hx hy hy' hxy hxy'

theorem isInjective_relRestrict {f S : Class} (hR : ∃ X Y, IsRelationFrom f X Y)
    (hinj : IsInjective f) : IsInjective (relRestrict f hR S) := by
  refine ⟨?hfun, ?_⟩
  · refine ⟨?rel, ?single⟩
    · have hR' := hR
      rcases hR' with ⟨A, B, hAB⟩
      refine ⟨A, B, ?_⟩
      intro p hp
      rcases (mem_relRestrict_iff f hR S p).mp hp with ⟨hform, _⟩
      rcases hform with ⟨x, y, hx, hy, rfl, hxy, _⟩
      exact hAB hxy
    · intro x y y' hx hy hy' hmem hmem'
      rcases (mem_relRestrict_iff' f hR S hx hy).mp hmem with ⟨hxy, _⟩
      rcases (mem_relRestrict_iff' f hR S hx hy').mp hmem' with ⟨hxy', _⟩
      exact hinj.1.2 hx hy hy' hxy hxy'
  · intro hfun x x' hx hx' hxdom hx'dom hval
    obtain ⟨hy, hmem⟩ :=
      mem_functionValue_iff (relRestrict f hR S) hfun.1 x hx hfun hxdom
    obtain ⟨hy', hmem'⟩ :=
      mem_functionValue_iff (relRestrict f hR S) hfun.1 x' hx' hfun hx'dom
    have hmem' :=
      orderedPair_mem_right (x := x')
        (y := functionValue (relRestrict f hR S) hfun.1 x' hx' hfun hx'dom)
        (y' := functionValue (relRestrict f hR S) hfun.1 x hx hfun hxdom)
        hx' hy' hy hval.symm hmem'
    rcases (mem_relRestrict_iff' f hR S hx hy).mp hmem with ⟨hxy, _⟩
    rcases (mem_relRestrict_iff' f hR S hx' hy).mp hmem' with ⟨hxy', _⟩
    exact IsInjective.eq_of_mem hinj hx hx' hy hxy hxy'

theorem isSurjectiveOnto_relRestrict {f X Y S : Class} (hf : IsFunctionFrom f X Y)
    (_hdom : relationDomain f (isRelation f X Y hf.1) = X) :
    IsSurjectiveOnto (relRestrict f (isRelation f X Y hf.1) S)
      (relationImage f X Y hf.toRelationFrom S) := by
  let hR := isRelation f X Y hf.1
  let img := relationImage f X Y hf.toRelationFrom S
  have hrel : IsRelationFrom (relRestrict f hR S) S img := by
    intro p hp
    rcases (mem_relRestrict_iff f hR S p).mp hp with ⟨hform, _⟩
    rcases hform with ⟨x, y, hx, hy, rfl, hxy, hSx⟩
    refine (mem_cartesianProduct_iff' S img _).mpr ⟨x, y, hx, hy, rfl, hSx, ?_⟩
    rw [mem_relationImage_iff' f X Y hf.toRelationFrom S y]
    exact ⟨x, hx, hy, hSx, hxy⟩
  have hfun : IsFunction (relRestrict f hR S) := by
    refine ⟨⟨S, img, hrel⟩, ?_⟩
    intro x y y' hx hy hy' hmem hmem'
    rcases (mem_relRestrict_iff' f hR S hx hy).mp hmem with ⟨hxy, _⟩
    rcases (mem_relRestrict_iff' f hR S hx hy').mp hmem' with ⟨hxy', _⟩
    exact hf.2.2 hx hy hy' hxy hxy'
  refine ⟨hfun, ?_⟩
  apply extensionality
  intro y
  constructor
  · intro hy
    rcases (mem_relationRange_iff' (relRestrict f hR S) ⟨S, img, hrel⟩ y).mp hy with ⟨x, hx, hy', hxy⟩
    rcases (mem_relRestrict_iff' f hR S hx hy').mp hxy with ⟨hxy, hSx⟩
    rw [mem_relationImage_iff' f X Y hf.toRelationFrom S y]
    exact ⟨x, hx, hy', hSx, hxy⟩
  · intro hy
    rw [mem_relationRange_iff' (relRestrict f hR S) ⟨S, img, hrel⟩]
    rcases (mem_relationImage_iff' f X Y hf.toRelationFrom S y).mp hy with ⟨x, hx, hy', hSx, hxy⟩
    refine ⟨x, hx, hy', ?_⟩
    exact (mem_relRestrict_iff' f hR S hx hy').mpr ⟨hxy, hSx⟩

theorem isBijectiveFrom_relRestrict {f X Y S : Class} (hf : IsBijectiveFrom f X Y)
    (hdom : relationDomain f (isRelation f X Y hf.1.1) = X) (hS : S ⊆ X) :
    IsBijectiveFrom (relRestrict f (isRelation f X Y hf.1.1) S) S
      (relationImage f X Y hf.1.toRelationFrom S) :=
  ⟨isFunctionFrom_relRestrict hf.1 hS hdom,
    isInjective_relRestrict (isRelation f X Y hf.1.1) hf.2.1,
    isSurjectiveOnto_relRestrict hf.1 hdom⟩

theorem functionValue_relRestrict_eq {f X Y S x : Class} (hf : IsFunctionFrom f X Y) (hS : S ⊆ X)
    (hdom : relationDomain f (isRelation f X Y hf.1) = X) (hxS : x ∈ S) :
    let hR := isRelation f X Y hf.1
    let img := relationImage f X Y hf.toRelationFrom S
    let hfun := isFunctionFrom_relRestrict hf hS hdom
    let hxS' := mem_implies_isElement x S hxS
    let hxX := mem_implies_isElement x X (hS x hxS)
    let hRrest := isRelation (relRestrict f hR S) S img hfun.1
    let hxdomR : x ∈ relationDomain (relRestrict f hR S) hRrest := hfun.domain_eq.symm ▸ hxS
    let hxdomF : x ∈ relationDomain f hR := hdom.symm ▸ hS x hxS
    functionValue (relRestrict f hR S) hRrest x hxS' hfun.2 hxdomR =
      functionValue f hR x hxX hf.2 hxdomF := by
  intro hR img hfun hxS' hxX hRrest hxdomR hxdomF
  rcases mem_functionValue_iff (relRestrict f hR S) hRrest x hxS' hfun.2 hxdomR with ⟨hy, hxy⟩
  rcases (mem_relRestrict_iff' f hR S hxS' hy).mp hxy with ⟨hxyf, _⟩
  exact (functionValue_eq_of_mem f x _ hxX hy hR hf.2 hxdomF hxyf).symm

theorem properRestriction_orderIso {f X Y S R_X R_Y : Class}
    (hiso : IsOrderIsomorphismFrom f X Y R_X R_Y) (hS : S ⊊ X) :
    IsOrderIsomorphismFrom (relRestrict f (isRelation f X Y hiso.fst.1.1) S) S
      (relationImage f X Y hiso.fst.1.toRelationFrom S) R_X R_Y := by
  rcases hiso with ⟨hf, hdom, hiff⟩
  refine ⟨isBijectiveFrom_relRestrict hf hdom hS.1,
    (isBijectiveFrom_relRestrict hf hdom hS.1).1.domain_eq, ?_⟩
  intro x y hxS hyS
  have hxX := hS.1 x hxS
  have hyX := hS.1 y hyS
  have hfx := functionValue_relRestrict_eq hf.1 hS.1 hdom hxS
  have hfy := functionValue_relRestrict_eq hf.1 hS.1 hdom hyS
  simpa [hfx, hfy] using hiff hxX hyX

theorem exists_mem_sdiff_of_ssubset {S X : Class} (hS : S ⊊ X) : ∃ x, x ∈ X ∧ x ∉ S := by
  apply Classical.byContradiction
  intro h
  apply hS.2
  apply extensionality
  intro x
  refine ⟨fun hxS => hS.1 x hxS, fun hxX => ?_⟩
  apply Classical.byContradiction
  intro hxS
  exact h ⟨x, hxX, hxS⟩

theorem relationImage_relRestrict_ssubset {f X Y S : Class} (hf : IsBijectiveFrom f X Y)
    (hdom : relationDomain f (isRelation f X Y hf.1.1) = X) (hS : S ⊊ X) :
    relationImage f X Y hf.1.toRelationFrom S ⊊ Y := by
  refine ⟨?_, ?_⟩
  · intro y hy
    rcases (mem_relationImage_iff' f X Y hf.1.toRelationFrom S y).mp hy with ⟨x, hx, hy', _, hxy⟩
    exact mem_isRelationFrom_right hx hy' hf.1.1 hxy
  · intro heq
    obtain ⟨x0, hx0X, hx0S⟩ := exists_mem_sdiff_of_ssubset hS
    have hx0 := mem_implies_isElement x0 X hx0X
    have hx0dom : x0 ∈ relationDomain f (isRelation f X Y hf.1.1) := hdom.symm ▸ hx0X
    obtain ⟨hy0, hxy0⟩ :=
      mem_functionValue_iff f (isRelation f X Y hf.1.1) x0 hx0 hf.1.2 hx0dom
    have hy0Y : functionValue f (isRelation f X Y hf.1.1) x0 hx0 hf.1.2 hx0dom ∈ Y :=
      mem_isRelationFrom_right hx0 hy0 hf.1.1 hxy0
    have hy0img : functionValue f (isRelation f X Y hf.1.1) x0 hx0 hf.1.2 hx0dom ∈
        relationImage f X Y hf.1.toRelationFrom S := heq.symm ▸ hy0Y
    rcases (mem_relationImage_iff' f X Y hf.1.toRelationFrom S _).mp hy0img with
      ⟨x1, hx1, hy1, hSx1, hxy1⟩
    have hx01 : x0 = x1 := IsInjective.eq_of_mem hf.2.1 hx0 hx1 hy0 hxy0 hxy1
    exact hx0S (hx01.symm ▸ hSx1)

theorem properRestriction_orderIso_and_proper {f X Y S R_X R_Y : Class}
    (hiso : IsOrderIsomorphismFrom f X Y R_X R_Y) (hS : S ⊊ X) :
    IsOrderIsomorphismFrom (relRestrict f (isRelation f X Y hiso.fst.1.1) S) S
        (relationImage f X Y hiso.fst.1.toRelationFrom S) R_X R_Y ∧
      relationImage f X Y hiso.fst.1.toRelationFrom S ⊊ Y :=
  ⟨properRestriction_orderIso hiso hS,
    relationImage_relRestrict_ssubset hiso.fst hiso.snd.fst hS⟩

end MkLib
