/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/lsABlFYXlvXigV7lZfU-D

  Coverage failed. The preamble requires strict well-orderings. The isomorphism theorems assume
  only an ordering or IsOrderIsomorphismFrom. Clause (i) preserves the strict well-ordering,
  while orderIso_id concludes isomorphism for an ordering. The coverage review is stale: the
  statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Functions.Bijective
import MkLib.SetTheory.Definitions.PairsAndProducts.CartesianProduct
import MkLib.SetTheory.Definitions.Functions.Function
import MkLib.SetTheory.Definitions.Functions.FunctionFrom
import MkLib.SetTheory.Definitions.Functions.FunctionValue
import MkLib.SetTheory.Definitions.Orderings.Ordering
import MkLib.SetTheory.Definitions.Orderings.OrderIsomorphism
import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Definitions.Relations.RelationCompose
import MkLib.SetTheory.Definitions.Relations.RelationDomain
import MkLib.SetTheory.Theorems.RelationComposeInjective
import MkLib.SetTheory.Theorems.RelationComposeIsFunction
import MkLib.SetTheory.Definitions.Relations.RelationInverse
import MkLib.SetTheory.Definitions.Relations.RelationRange
import MkLib.MemImpliesIsElement
import MkLib.SetTheory.Axioms.SchemaOfClassComprehension
import MkLib.SetTheory.Axioms.Extensionality
import MkLib.SetTheory.Theorems.OrderedPairCharacterization
import MkLib.SetTheory.Theorems.InverseOfInjective
import MkLib.SetTheory.Theorems.OrderedPairIsElement

namespace MkLib

def identityRelationFormulaFor (X : Class) (v : Fin 1 → Class) : Prop :=
  ∃ x, ∃ (hx : IsElement x), v 0 = orderedPair x x hx hx ∧ x ∈ X

theorem identityRelationFormulaFor_iff (X p : Class) :
    identityRelationFormulaFor X (Fin.cases p Fin.elim0) ↔
      ∃ x, ∃ hxX : x ∈ X,
        p = orderedPair x x (mem_implies_isElement x X hxX) (mem_implies_isElement x X hxX) := by
  simp only [identityRelationFormulaFor, Fin.cases]
  constructor
  · rintro ⟨x, hx, hpx, hxX⟩
    exact ⟨x, hxX, hpx⟩
  · rintro ⟨x, hxX, hpx⟩
    exact ⟨x, mem_implies_isElement x X hxX, hpx, hxX⟩

noncomputable def identityRelation (X : Class) : Class :=
  Classical.choose
    (schemaOfClassComprehension (n := 0) (identityRelationFormulaFor X) Fin.elim0)

theorem mem_identityRelation_iff (X p : Class) :
    p ∈ identityRelation X ↔ identityRelationFormulaFor X (Fin.cases p Fin.elim0) ∧ IsElement p :=
  Classical.choose_spec (schemaOfClassComprehension (n := 0) (identityRelationFormulaFor X) Fin.elim0) p

theorem mem_identityRelation_iff' (X p : Class) :
    p ∈ identityRelation X ↔
      ∃ x, ∃ hxX : x ∈ X,
        p = orderedPair x x (mem_implies_isElement x X hxX) (mem_implies_isElement x X hxX) := by
  rw [mem_identityRelation_iff, identityRelationFormulaFor_iff]
  refine Iff.intro (fun h => h.1) (fun h => ⟨h, ?_⟩)
  obtain ⟨x, hxX, heq⟩ := h
  subst heq
  exact isElement_orderedPair _ _ _ _

theorem isFunction_identityRelation (X : Class) : IsFunction (identityRelation X) := by
  intro x y y' hx hy hy' hmem hmem'
  rcases (mem_identityRelation_iff' X (orderedPair x y hx hy)).mp hmem with ⟨_, _, heq⟩
  rcases (mem_identityRelation_iff' X (orderedPair x y' hx hy')).mp hmem' with ⟨_, _, heq'⟩
  rcases (orderedPair_eq_iff hx hy _ _).mp heq with ⟨rfl, heq_y⟩
  rcases (orderedPair_eq_iff hx hy' _ _).mp heq' with ⟨rfl, heq_y'⟩
  rw [heq_y, heq_y']

theorem relationDomain_identityRelation (X : Class) : relationDomain (identityRelation X) = X := by
  apply extensionality
  intro z
  constructor
  · intro hz
    rw [mem_relationDomain_iff'] at hz
    obtain ⟨y, hx, hy, hxy⟩ := hz
    rcases (mem_identityRelation_iff' X (orderedPair z y hx hy)).mp hxy with ⟨x', hxX', heq⟩
    rcases (orderedPair_eq_iff hx hy _ _).mp heq with ⟨rfl, rfl⟩
    exact hxX'
  · intro hz
    rw [mem_relationDomain_iff']
    let hz' := mem_implies_isElement z X hz
    refine ⟨z, hz', hz', (mem_identityRelation_iff' X (orderedPair z z hz' hz')).mpr ⟨z, hz, rfl⟩⟩

theorem isFunctionFrom_identityRelation (X : Class) : IsFunctionFrom (identityRelation X) X X := by
  refine ⟨fun p hp => ?_, isFunction_identityRelation X, relationDomain_identityRelation X⟩
  · rcases (mem_identityRelation_iff' X p).mp hp with ⟨x, hxX, heq⟩
    subst heq
    exact (mem_cartesianProduct_iff' X X _).mpr
      ⟨x, x, mem_implies_isElement x X hxX, mem_implies_isElement x X hxX, rfl, hxX, hxX⟩

theorem isInjective_identityRelation (X : Class) : IsInjective (identityRelation X) := by
  intro x x' y hx hx' hy hmem hmem'
  rcases (mem_identityRelation_iff' X (orderedPair x y hx hy)).mp hmem with ⟨x₁, _, heq⟩
  rcases (mem_identityRelation_iff' X (orderedPair x' y hx' hy)).mp hmem' with ⟨x₂, _, heq'⟩
  rcases (orderedPair_eq_iff hx hy _ _).mp heq with ⟨rfl, h₁⟩
  rcases (orderedPair_eq_iff hx' hy _ _).mp heq' with ⟨rfl, h₂⟩
  rw [← h₁, ← h₂]

theorem isSurjectiveOnto_identityRelation (X : Class) : IsSurjectiveOnto (identityRelation X) X := by
  apply extensionality
  intro z
  constructor
  · intro hz
    rcases (mem_relationRange_iff' (identityRelation X) z).mp hz with ⟨x, hx, hy, hxy⟩
    rcases (mem_identityRelation_iff' X (orderedPair x z hx hy)).mp hxy with ⟨x', hxX', heq⟩
    rcases (orderedPair_eq_iff hx hy _ _).mp heq with ⟨rfl, rfl⟩
    exact hxX'
  · intro hzX
    let hz' := mem_implies_isElement z X hzX
    rw [mem_relationRange_iff']
    exact ⟨z, hz', hz', (mem_identityRelation_iff' X (orderedPair z z hz' hz')).mpr ⟨z, hzX, rfl⟩⟩

theorem isBijectiveFrom_identityRelation (X : Class) :
    IsBijectiveFrom (identityRelation X) X X :=
  ⟨isFunctionFrom_identityRelation X, isInjective_identityRelation X, isSurjectiveOnto_identityRelation X⟩

theorem orderIso_id (X R : Class) (_hord : IsOrderingOn R X) :
    IsOrderIsomorphismFrom (identityRelation X) X X R R := by
  refine ⟨isBijectiveFrom_identityRelation X, relationDomain_identityRelation X, ?_⟩
  intro x y hxX hyX hx hy hxdom hydom fx fy hfx hfy
  have heqx : fx = x := functionValue_eq_of_mem _ _ _ hx hx (isFunctionFrom_identityRelation X).2 hxdom
    ((mem_identityRelation_iff' X (orderedPair x x hx hx)).mpr ⟨x, hxX, rfl⟩)
  have heqy : fy = y := functionValue_eq_of_mem _ _ _ hy hy (isFunctionFrom_identityRelation X).2 hydom
    ((mem_identityRelation_iff' X (orderedPair y y hy hy)).mpr ⟨y, hyX, rfl⟩)
  constructor
  · intro h
    simpa [heqx, heqy] using h
  · intro h
    simpa [heqx, heqy] using h

theorem relationRange_relationInverse_eq_domain {f X Y : Class} (_hf : IsBijectiveFrom f X Y)
    (hdom : relationDomain f = X) : relationRange (relationInverse f) = X := by
  apply extensionality
  intro z
  constructor
  · intro hz
    rcases (mem_relationRange_iff' (relationInverse f) z).mp hz with ⟨a, ha, hb, hab⟩
    have hxy : orderedPair z a hb ha ∈ f := (mem_relationInverse_iff'' f ha hb).mp hab
    have : z ∈ relationDomain f := by
      rw [mem_relationDomain_iff']
      exact ⟨a, hb, ha, hxy⟩
    exact hdom.symm ▸ this
  · intro hz
    rw [mem_relationRange_iff']
    rcases (mem_relationDomain_iff' f z).mp (hdom.symm ▸ hz) with ⟨y, hz', hy, hxy⟩
    refine ⟨y, hy, hz', (mem_relationInverse_iff'' f hy hz').mpr hxy⟩

theorem isBijectiveFrom_relationInverse {f X Y : Class} (hf : IsBijectiveFrom f X Y)
    (hdom : relationDomain f = X) :
    IsBijectiveFrom (relationInverse f) Y X := by
  refine ⟨hf.2.2 ▸ isFunctionFrom_relationInverse_of_injective hf.1 hf.2.1, ?_, ?_⟩
  · intro a b x ha hb hx hmem hmem'
    have hab : orderedPair x a hx ha ∈ f := (mem_relationInverse_iff'' f ha hx).mp hmem
    have hab' : orderedPair x b hx hb ∈ f := (mem_relationInverse_iff'' f hb hx).mp hmem'
    exact hf.1.2 hx ha hb hab hab'
  · exact relationRange_relationInverse_eq_domain hf hdom

theorem orderIso_inverse {f X Y R_X R_Y : Class}
    (hiso : IsOrderIsomorphismFrom f X Y R_X R_Y) :
    IsOrderIsomorphismFrom (relationInverse f) Y X R_Y R_X := by
  rcases hiso with ⟨hf, hdom, hiff⟩
  have hdominv : relationDomain (relationInverse f) = Y := by
    apply extensionality
    intro z
    constructor
    · intro hz
      rw [mem_relationDomain_iff'] at hz
      obtain ⟨a, ha, hb, hab⟩ := hz
      have hfz : orderedPair a z hb ha ∈ f := (mem_relationInverse_iff'' f ha hb).mp hab
      have : z ∈ relationRange f := by
        rw [mem_relationRange_iff']
        exact ⟨a, hb, ha, hfz⟩
      exact hf.2.2 ▸ this
    · intro hz
      rw [mem_relationDomain_iff']
      rcases (mem_relationRange_iff' f z).mp (hf.2.2 ▸ hz) with ⟨a, ha, hb, hab⟩
      refine ⟨a, hb, ha, (mem_relationInverse_iff'' f hb ha).mpr hab⟩
  refine ⟨isBijectiveFrom_relationInverse hf hdom, hdominv, ?_⟩
  intro u v huY hvY
  obtain ⟨xu, hxu, hyu, hxuy⟩ := (mem_relationRange_iff' f u).mp (hf.2.2 ▸ huY)
  obtain ⟨xv, hxv, hyv, hxvy⟩ := (mem_relationRange_iff' f v).mp (hf.2.2 ▸ hvY)
  have hxuX : xu ∈ X := hdom.symm ▸ (mem_relationDomain_iff' f xu).mpr ⟨u, hxu, hyu, hxuy⟩
  have hxvX : xv ∈ X := hdom.symm ▸ (mem_relationDomain_iff' f xv).mpr ⟨v, hxv, hyv, hxvy⟩
  have hfu := functionValue_eq_of_mem f xu u hxu hyu hf.1.2 (hdom.symm ▸ hxuX) hxuy
  have hfv := functionValue_eq_of_mem f xv v hxv hyv hf.1.2 (hdom.symm ▸ hxvX) hxvy
  have hinvu : orderedPair u xu hyu hxu ∈ relationInverse f := (mem_relationInverse_iff'' f hyu hxu).mpr hxuy
  have hinvv : orderedPair v xv hyv hxv ∈ relationInverse f := (mem_relationInverse_iff'' f hyv hxv).mpr hxvy
  have hgu := functionValue_eq_of_mem (relationInverse f) u xu hyu hxu
    (isBijectiveFrom_relationInverse hf hdom).1.2 (hdominv.symm ▸ huY) hinvu
  have hgv := functionValue_eq_of_mem (relationInverse f) v xv hyv hxv
    (isBijectiveFrom_relationInverse hf hdom).1.2 (hdominv.symm ▸ hvY) hinvv
  simpa [hgu, hgv, hfu, hfv] using (hiff hxuX hxvX).symm

theorem relationRange_relationCompose {f g X Y Z : Class}
    (hf : IsBijectiveFrom f X Y) (hg : IsBijectiveFrom g Y Z)
    (_hdomf : relationDomain f = X) (_hdomg : relationDomain g = Y) :
    relationRange (relationCompose f g) = Z := by
  apply extensionality
  intro z
  constructor
  · intro hz
    rcases (mem_relationRange_iff' (relationCompose f g) z).mp hz with ⟨x, hx, hz', hxz⟩
    rcases (mem_relationCompose_iff'' f g hx hz').mp hxz with ⟨y, hy, hxy, hyz⟩
    have : z ∈ relationRange g := by
      rw [mem_relationRange_iff']
      exact ⟨y, hy, hz', hyz⟩
    rwa [← hg.2.2]
  · intro hzZ
    rw [mem_relationRange_iff']
    rcases (mem_relationRange_iff' g z).mp (hg.2.2 ▸ hzZ) with ⟨y, hy, hz, hyz⟩
    have hyY : y ∈ Y := mem_isRelationFrom_left hy hz hg.1.1 hyz
    rcases (mem_relationRange_iff' f y).mp (hf.2.2 ▸ hyY) with ⟨x, hx, hy', hxy⟩
    refine ⟨x, hx, hz, (mem_relationCompose_iff'' f g hx hz).mpr ⟨y, hy', hxy, hyz⟩⟩

theorem isBijectiveFrom_relationCompose {f g X Y Z : Class}
    (hf : IsBijectiveFrom f X Y) (hg : IsBijectiveFrom g Y Z)
    (hdomf : relationDomain f = X) (hdomg : relationDomain g = Y) :
    IsBijectiveFrom (relationCompose f g) X Z :=
  ⟨isFunctionFrom_relationCompose hf.1 hg.1,
    isInjective_relationCompose hf.2.1 hg.2.1,
    relationRange_relationCompose hf hg hdomf hdomg⟩

theorem functionValue_relationCompose {f g X Y Z x : Class}
    (hf : IsFunctionFrom f X Y) (hg : IsFunctionFrom g Y Z)
    (hxX : x ∈ X) :
    functionValue (relationCompose f g) x (mem_implies_isElement x X hxX)
        (isFunctionFrom_relationCompose hf hg).2
        ((relationDomain_relationCompose hf hg).symm ▸ hxX) =
      functionValue g
        (functionValue f x (mem_implies_isElement x X hxX) hf.2 (hf.domain_eq.symm ▸ hxX))
        (mem_functionValue_iff f x (mem_implies_isElement x X hxX) hf.2 (hf.domain_eq.symm ▸ hxX)).1
        hg.2
        (hg.domain_eq.symm ▸ functionValue_mem_codomain hf hxX (mem_implies_isElement x X hxX) (hf.domain_eq.symm ▸ hxX)) := by
  let hx := mem_implies_isElement x X hxX
  let hxdom : x ∈ relationDomain f := hf.domain_eq.symm ▸ hxX
  let y := functionValue f x hx hf.2 hxdom
  let hy : IsElement y := (mem_functionValue_iff f x hx hf.2 hxdom).1
  let hydom : y ∈ relationDomain g := hg.domain_eq.symm ▸ (functionValue_mem_codomain hf hxX hx hxdom)
  let z := functionValue g y hy hg.2 hydom
  let hz : IsElement z := (mem_functionValue_iff g y hy hg.2 hydom).1
  have hxy : orderedPair x y hx hy ∈ f := (mem_functionValue_iff f x hx hf.2 hxdom).2
  have hyz : orderedPair y z hy hz ∈ g := (mem_functionValue_iff g y hy hg.2 hydom).2
  have hxdom' : x ∈ relationDomain (relationCompose f g) :=
    (relationDomain_relationCompose hf hg).symm ▸ hxX
  have hcomp : IsFunction (relationCompose f g) := (isFunctionFrom_relationCompose hf hg).2
  exact functionValue_eq_of_mem (relationCompose f g) x z hx hz hcomp hxdom'
    ((mem_relationCompose_iff'' f g hx hz).mpr ⟨y, hy, hxy, hyz⟩)

theorem orderIso_comp {f g X Y Z R_X R_Y R_Z : Class}
    (hf : IsOrderIsomorphismFrom f X Y R_X R_Y)
    (hg : IsOrderIsomorphismFrom g Y Z R_Y R_Z) :
    IsOrderIsomorphismFrom (relationCompose f g) X Z R_X R_Z := by
  rcases hf with ⟨hfBij, hdomf, hiff⟩
  rcases hg with ⟨hgBij, hdomg, hiff'⟩
  refine ⟨isBijectiveFrom_relationCompose hfBij hgBij hdomf hdomg,
    relationDomain_relationCompose hfBij.1 hgBij.1, ?_⟩
  intro x z hxX hzX
  let hx := mem_implies_isElement x X hxX
  let hz := mem_implies_isElement z X hzX
  let hxdom : x ∈ relationDomain f := hdomf.symm ▸ hxX
  let hzdom : z ∈ relationDomain f := hdomf.symm ▸ hzX
  let fx := functionValue f x hx hfBij.1.2 hxdom
  let fz := functionValue f z hz hfBij.1.2 hzdom
  let helfx : IsElement fx := (mem_functionValue_iff f x hx hfBij.1.2 hxdom).1
  let helfz : IsElement fz := (mem_functionValue_iff f z hz hfBij.1.2 hzdom).1
  let hfxY : fx ∈ Y := functionValue_mem_codomain hfBij.1 hxX hx hxdom
  let hfzY : fz ∈ Y := functionValue_mem_codomain hfBij.1 hzX hz hzdom
  let hfxdom : fx ∈ relationDomain g := hdomg.symm ▸ hfxY
  let hfzdom : fz ∈ relationDomain g := hdomg.symm ▸ hfzY
  let gfx := functionValue g fx helfx hgBij.1.2 hfxdom
  let gfz := functionValue g fz helfz hgBij.1.2 hfzdom
  let hgfx : IsElement gfx := (mem_functionValue_iff g fx helfx hgBij.1.2 hfxdom).1
  let hgfz : IsElement gfz := (mem_functionValue_iff g fz helfz hgBij.1.2 hfzdom).1
  have hfgx := functionValue_relationCompose hfBij.1 hgBij.1 hxX
  have hfgz := functionValue_relationCompose hfBij.1 hgBij.1 hzX
  constructor
  · intro hxy
    have hmid := (hiff hxX hzX).mp hxy
    have hzy := (hiff' hfxY hfzY).mp hmid
    simpa [hfgx, hfgz] using hzy
  · intro hgxy
    have hgxy' : orderedPair gfx gfz hgfx hgfz ∈ R_Z := by simpa [hfgx, hfgz] using hgxy
    exact (hiff hxX hzX).mpr ((hiff' hfxY hfzY).mpr hgxy')

end MkLib
