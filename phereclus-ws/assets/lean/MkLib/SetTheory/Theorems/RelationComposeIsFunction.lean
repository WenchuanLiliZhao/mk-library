/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/XRX79srisu9mGAU0qMWHp

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Functions.FunctionFrom
import MkLib.SetTheory.Definitions.Functions.FunctionValue
import MkLib.SetTheory.Definitions.Relations.RelationCompose
import MkLib.SetTheory.Definitions.Relations.RelationDomain
import MkLib.SetTheory.Axioms.Extensionality
import MkLib.SetTheory.Theorems.OrderedPairCharacterization

namespace MkLib

theorem mem_isRelationFrom_left {R X Y x y : Class} (hx : IsElement x) (hy : IsElement y)
    (h : IsRelationFrom R X Y) (hmem : orderedPair x y hx hy ∈ R) : x ∈ X := by
  rcases (mem_cartesianProduct_iff' X Y (orderedPair x y hx hy)).mp (h hmem) with
    ⟨x', y', hx', hy', heq, hxX, _⟩
  obtain ⟨rfl, _⟩ := (orderedPair_eq_iff hx' hy' hx hy).mp heq.symm
  exact hxX

theorem mem_isRelationFrom_right {R X Y x y : Class} (hx : IsElement x) (hy : IsElement y)
    (h : IsRelationFrom R X Y) (hmem : orderedPair x y hx hy ∈ R) : y ∈ Y := by
  rcases (mem_cartesianProduct_iff' X Y (orderedPair x y hx hy)).mp (h hmem) with
    ⟨x', y', hx', hy', heq, _, hyY⟩
  obtain ⟨_, rfl⟩ := (orderedPair_eq_iff hx' hy' hx hy).mp heq.symm
  exact hyY

theorem isRelationFrom_relationCompose {f g X Y Z : Class}
    (hf : IsRelationFrom f X Y) (hg : IsRelationFrom g Y Z) :
    IsRelationFrom (relationCompose f g) X Z := by
  intro p hp
  rcases (mem_relationCompose_iff' f g p).mp hp with
    ⟨x, z, hx, hz, rfl, y, hy, hxy, hyz⟩
  exact (mem_cartesianProduct_iff' X Z _).mpr
    ⟨x, z, hx, hz, rfl, mem_isRelationFrom_left hx hy hf hxy,
      mem_isRelationFrom_right hy hz hg hyz⟩

theorem isFunction_relationCompose {f g : Class} (hf : IsFunction f) (hg : IsFunction g) :
    IsFunction (relationCompose f g) := by
  intro x z z' hx hz hz' hxz hxz'
  rcases (mem_relationCompose_iff'' f g hx hz).mp hxz with ⟨y, hy, hxy, hyz⟩
  rcases (mem_relationCompose_iff'' f g hx hz').mp hxz' with ⟨y', hy', hxy', hyz'⟩
  have hyeq : y = y' := hf hx hy hy' hxy hxy'
  subst hyeq
  exact hg hy hz hz' hyz hyz'

theorem relationDomain_relationCompose {f g X Y Z : Class}
    (hf : IsFunctionFrom f X Y) (hg : IsFunctionFrom g Y Z) :
    relationDomain (relationCompose f g) = X := by
  apply extensionality
  intro x
  rw [mem_relationDomain_iff']
  constructor
  · rintro ⟨z, hx, hz, hxz⟩
    rcases (mem_relationCompose_iff'' f g hx hz).mp hxz with ⟨y, hy, hxy, _⟩
    exact mem_isRelationFrom_left hx hy hf.1 hxy
  · intro hxX
    have hx : IsElement x := mem_implies_isElement x X hxX
    have hxdom : x ∈ relationDomain f := hf.domain_eq.symm ▸ hxX
    rcases mem_functionValue_iff f x hx hf.2 hxdom with ⟨hy, hxy⟩
    let y := functionValue f x hx hf.2 hxdom
    have hyY : y ∈ Y := mem_isRelationFrom_right hx hy hf.1 hxy
    have hydom : y ∈ relationDomain g := hg.domain_eq.symm ▸ hyY
    rcases mem_functionValue_iff g y hy hg.2 hydom with ⟨hz, hyz⟩
    let z := functionValue g y hy hg.2 hydom
    refine ⟨z, hx, hz, (mem_relationCompose_iff'' f g hx hz).mpr ⟨y, hy, hxy, hyz⟩⟩

theorem isFunctionFrom_relationCompose {f g X Y Z : Class}
    (hf : IsFunctionFrom f X Y) (hg : IsFunctionFrom g Y Z) :
    IsFunctionFrom (relationCompose f g) X Z :=
  ⟨isRelationFrom_relationCompose hf.1 hg.1, isFunction_relationCompose hf.2 hg.2,
    relationDomain_relationCompose hf hg⟩

end MkLib
