/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/RbhiXQsDvhE18KPg6fsaU

  Coverage failed. The node assumes the two relations are orderings.
  properRestriction_orderIso_and_proper assumes only IsOrderIsomorphismFrom and a proper
  subclass. The coverage review is stale: the statement changed since the review.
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

namespace MkLib

theorem relationDomain_relRestrict {f X S : Class} (hdom : relationDomain f = X) (hS : S ⊆ X) :
    relationDomain (relRestrict f S) = S := by
  apply extensionality
  intro x
  constructor
  · intro hx
    rw [mem_relationDomain_iff'] at hx
    rcases hx with ⟨y, hx', hy, hxy⟩
    rcases (mem_relRestrict_iff' f S hx' hy).mp hxy with ⟨_, hSx⟩
    exact hSx
  · intro hSx
    rw [mem_relationDomain_iff']
    have hxdom : x ∈ relationDomain f := hdom.symm ▸ hS x hSx
    rcases (mem_relationDomain_iff' f x).mp hxdom with ⟨y, hx', hy, hxy⟩
    refine ⟨y, hx', hy, ?_⟩
    exact (mem_relRestrict_iff' f S hx' hy).mpr ⟨hxy, hSx⟩

theorem isFunctionFrom_relRestrict {f X Y S : Class} (hf : IsFunctionFrom f X Y) (hS : S ⊆ X)
    (hdom : relationDomain f = X) :
    IsFunctionFrom (relRestrict f S) S (relationImage f S) := by
  refine ⟨fun p hp => ?_, fun {x y y'} hx hy hy' hmem hmem' => ?_,
    relationDomain_relRestrict hdom hS⟩
  · rcases (mem_relRestrict_iff f S p).mp hp with ⟨hform, _⟩
    rcases hform with ⟨x, y, hx, hy, rfl, hxy, hSx⟩
    refine (mem_cartesianProduct_iff' S (relationImage f S) _).mpr ⟨_, _, hx, hy, rfl, hSx, ?_⟩
    rw [mem_relationImage_iff' f S y]
    exact ⟨x, hx, hy, hSx, hxy⟩
  · rcases (mem_relRestrict_iff' f S hx hy).mp hmem with ⟨hxy, _⟩
    rcases (mem_relRestrict_iff' f S hx hy').mp hmem' with ⟨hxy', _⟩
    exact hf.2 hx hy hy' hxy hxy'

theorem isInjective_relRestrict {f S : Class} (hinj : IsInjective f) :
    IsInjective (relRestrict f S) := by
  intro x x' y hx hx' hy hmem hmem'
  rcases (mem_relRestrict_iff' f S hx hy).mp hmem with ⟨hxy, _⟩
  rcases (mem_relRestrict_iff' f S hx' hy).mp hmem' with ⟨hxy', _⟩
  exact hinj hx hx' hy hxy hxy'

theorem isSurjectiveOnto_relRestrict {f X Y S : Class} (_hf : IsFunctionFrom f X Y)
    (_hdom : relationDomain f = X) :
    IsSurjectiveOnto (relRestrict f S) (relationImage f S) := by
  apply extensionality
  intro y
  constructor
  · intro hy
    rcases (mem_relationRange_iff' (relRestrict f S) y).mp hy with ⟨x, hx, hy', hxy⟩
    rcases (mem_relRestrict_iff' f S hx hy').mp hxy with ⟨hxy, hSx⟩
    rw [mem_relationImage_iff' f S y]
    exact ⟨x, hx, hy', hSx, hxy⟩
  · intro hy
    rw [mem_relationRange_iff']
    rcases (mem_relationImage_iff' f S y).mp hy with ⟨x, hx, hy', hSx, hxy⟩
    refine ⟨x, hx, hy', ?_⟩
    exact (mem_relRestrict_iff' f S hx hy').mpr ⟨hxy, hSx⟩

theorem isBijectiveFrom_relRestrict {f X Y S : Class} (hf : IsBijectiveFrom f X Y)
    (hdom : relationDomain f = X) (hS : S ⊆ X) :
    IsBijectiveFrom (relRestrict f S) S (relationImage f S) :=
  ⟨isFunctionFrom_relRestrict hf.1 hS hdom, isInjective_relRestrict hf.2.1,
    isSurjectiveOnto_relRestrict hf.1 hdom⟩

theorem functionValue_relRestrict_eq {f X Y S x : Class} (hf : IsFunctionFrom f X Y) (hS : S ⊆ X)
    (hdom : relationDomain f = X) (hxS : x ∈ S) :
    let hxS' := mem_implies_isElement x S hxS
    let hxX := mem_implies_isElement x X (hS x hxS)
    let hxdomR : x ∈ relationDomain (relRestrict f S) := (relationDomain_relRestrict hdom hS).symm ▸ hxS
    let hxdomF : x ∈ relationDomain f := hdom.symm ▸ hS x hxS
    functionValue (relRestrict f S) x hxS' (isFunctionFrom_relRestrict hf hS hdom).2 hxdomR =
      functionValue f x hxX hf.2 hxdomF := by
  intro hxS' hxX hxdomR hxdomF
  rcases mem_functionValue_iff (relRestrict f S) x hxS' (isFunctionFrom_relRestrict hf hS hdom).2 hxdomR
    with ⟨hy, hxy⟩
  rcases (mem_relRestrict_iff' f S _ _).mp hxy with ⟨hxyf, _⟩
  exact (functionValue_eq_of_mem f x _ hxX hy hf.2 hxdomF hxyf).symm

theorem properRestriction_orderIso {f X Y S R_X R_Y : Class}
    (hiso : IsOrderIsomorphismFrom f X Y R_X R_Y) (hS : S ⊊ X) :
    IsOrderIsomorphismFrom (relRestrict f S) S (relationImage f S) R_X R_Y := by
  rcases hiso with ⟨hf, hdom, hiff⟩
  refine ⟨isBijectiveFrom_relRestrict hf hdom hS.1, relationDomain_relRestrict hdom hS.1, ?_⟩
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
    (hdom : relationDomain f = X) (hS : S ⊊ X) :
    relationImage f S ⊊ Y := by
  refine ⟨?_, ?_⟩
  · intro y hy
    rcases (mem_relationImage_iff' f S y).mp hy with ⟨x, hx, hy', _, hxy⟩
    exact mem_isRelationFrom_right hx hy' hf.1.1 hxy
  · intro heq
    obtain ⟨x0, hx0X, hx0S⟩ := exists_mem_sdiff_of_ssubset hS
    have hx0 := mem_implies_isElement x0 X hx0X
    have hx0dom : x0 ∈ relationDomain f := hdom.symm ▸ hx0X
    obtain ⟨hy0, hxy0⟩ := mem_functionValue_iff f x0 hx0 hf.1.2 hx0dom
    have hy0Y : functionValue f x0 hx0 hf.1.2 hx0dom ∈ Y :=
      mem_isRelationFrom_right hx0 hy0 hf.1.1 hxy0
    have hy0img : functionValue f x0 hx0 hf.1.2 hx0dom ∈ relationImage f S := heq.symm ▸ hy0Y
    rcases (mem_relationImage_iff' f S _).mp hy0img with ⟨x1, hx1, hy1, hSx1, hxy1⟩
    have hx01 : x0 = x1 := hf.2.1 hx0 hx1 hy0 hxy0 hxy1
    exact hx0S (hx01.symm ▸ hSx1)

theorem properRestriction_orderIso_and_proper {f X Y S R_X R_Y : Class}
    (hiso : IsOrderIsomorphismFrom f X Y R_X R_Y) (hS : S ⊊ X) :
    IsOrderIsomorphismFrom (relRestrict f S) S (relationImage f S) R_X R_Y ∧
      relationImage f S ⊊ Y :=
  ⟨properRestriction_orderIso hiso hS,
    relationImage_relRestrict_ssubset hiso.1 hiso.2.1 hS⟩

end MkLib
