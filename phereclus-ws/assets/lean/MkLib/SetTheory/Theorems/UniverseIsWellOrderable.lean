/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/MwYk-HEVdDlKk2eYyLkhl
  Pull back ∈ on Ord along the LoS embedding V ↪ Ord.

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.RelationProperties.Asymmetric
import MkLib.SetTheory.Definitions.PairsAndProducts.CartesianProduct
import MkLib.SetTheory.Definitions.Functions.EmbedsInto
import MkLib.SetTheory.Definitions.Functions.Function
import MkLib.SetTheory.Definitions.Functions.FunctionFrom
import MkLib.SetTheory.Definitions.Functions.FunctionValue
import MkLib.SetTheory.Definitions.Functions.Injective
import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Definitions.Relations.RelationDomain
import MkLib.SetTheory.Definitions.Relations.RelationFrom
import MkLib.SetTheory.Definitions.Orderings.StrictOrdering
import MkLib.SetTheory.Definitions.Orderings.TotalOrdering
import MkLib.SetTheory.Definitions.RelationProperties.Transitive
import MkLib.SetTheory.Definitions.Orderings.TransitiveClass
import MkLib.SetTheory.Definitions.Classes.UniversalClass
import MkLib.SetTheory.Definitions.Orderings.WellFounded
import MkLib.MemImpliesIsElement
import MkLib.SetTheory.Axioms.LimitationOfSize
import MkLib.SetTheory.Axioms.SchemaOfClassComprehension
import MkLib.SetTheory.Definitions.Ordinals.OrdinalNumber
import MkLib.SetTheory.Theorems.BuraliForti
import MkLib.SetTheory.Theorems.NoOrdinalContainsItself
import MkLib.SetTheory.Theorems.OrderedPairCharacterization
import MkLib.SetTheory.Theorems.OrderedPairIsElement
import MkLib.SetTheory.Theorems.OrdinalMembershipHelpers
import MkLib.SetTheory.Theorems.OrdinalsAreComparable
import MkLib.SetTheory.Theorems.OrdinalsClassWellFounded

namespace MkLib

open Classical

/-! ### Embedding $V \hookrightarrow \mathrm{Ord}$ from LoS + Burali–Forti -/

theorem universe_embeds_into_ordinals : embedsInto universeClass ordinals :=
  embedsUniverseInto_of_not_isElement burali_forti

noncomputable def universeIntoOrdinalsEmbedding : Class :=
  Classical.choose universe_embeds_into_ordinals

theorem universeIntoOrdinalsEmbedding_spec :
    IsFunctionFrom universeIntoOrdinalsEmbedding universeClass ordinals ∧
      IsInjective universeIntoOrdinalsEmbedding :=
  Classical.choose_spec universe_embeds_into_ordinals

theorem isFunction_universeIntoOrdinalsEmbedding :
    IsFunction universeIntoOrdinalsEmbedding :=
  universeIntoOrdinalsEmbedding_spec.1.2

theorem mem_domain_universeIntoOrdinalsEmbedding {x : Class} (hx : x ∈ universeClass) :
    x ∈ relationDomain universeIntoOrdinalsEmbedding :=
  universeIntoOrdinalsEmbedding_spec.1.domain_eq.symm ▸ hx

noncomputable def embedOrd (x : Class) (hx : x ∈ universeClass) : Class :=
  functionValue universeIntoOrdinalsEmbedding x
    (mem_implies_isElement x universeClass hx)
    isFunction_universeIntoOrdinalsEmbedding
    (mem_domain_universeIntoOrdinalsEmbedding hx)

theorem isElement_embedOrd (x : Class) (hx : x ∈ universeClass) :
    IsElement (embedOrd x hx) :=
  (mem_functionValue_iff universeIntoOrdinalsEmbedding x
    (mem_implies_isElement x universeClass hx)
    isFunction_universeIntoOrdinalsEmbedding
    (mem_domain_universeIntoOrdinalsEmbedding hx)).1

theorem mem_pair_embedOrd (x : Class) (hx : x ∈ universeClass) :
    orderedPair x (embedOrd x hx)
      (mem_implies_isElement x universeClass hx)
      (isElement_embedOrd x hx) ∈ universeIntoOrdinalsEmbedding :=
  (mem_functionValue_iff universeIntoOrdinalsEmbedding x
    (mem_implies_isElement x universeClass hx)
    isFunction_universeIntoOrdinalsEmbedding
    (mem_domain_universeIntoOrdinalsEmbedding hx)).2

theorem embedOrd_mem_ordinals (x : Class) (hx : x ∈ universeClass) :
    embedOrd x hx ∈ ordinals := by
  have hpair := mem_pair_embedOrd x hx
  have hrel := universeIntoOrdinalsEmbedding_spec.1.1 hpair
  rcases (mem_cartesianProduct_iff' universeClass ordinals
      (orderedPair x (embedOrd x hx)
        (mem_implies_isElement x universeClass hx)
        (isElement_embedOrd x hx))).mp hrel with
    ⟨x', α, hx', hα, heq, _, hαOrd⟩
  have ⟨hxeq, hαeq⟩ :=
    (orderedPair_eq_iff
      (mem_implies_isElement x universeClass hx) (isElement_embedOrd x hx) hx' hα).mp heq
  exact hαeq ▸ hαOrd

theorem embedOrd_isOrdinal (x : Class) (hx : x ∈ universeClass) :
    IsOrdinal (embedOrd x hx) :=
  (mem_ordinals_iff' _).mp (embedOrd_mem_ordinals x hx)

theorem embedOrd_inj {x y : Class} (hx : x ∈ universeClass) (hy : y ∈ universeClass)
    (heq : embedOrd x hx = embedOrd y hy) : x = y := by
  have hxE := mem_implies_isElement x universeClass hx
  have hyE := mem_implies_isElement y universeClass hy
  have hxy := mem_pair_embedOrd x hx
  have hyx := mem_pair_embedOrd y hy
  have hyx' : orderedPair y (embedOrd x hx) hyE (isElement_embedOrd x hx) ∈
      universeIntoOrdinalsEmbedding := by
    have heqP :
        orderedPair y (embedOrd x hx) hyE (isElement_embedOrd x hx) =
          orderedPair y (embedOrd y hy) hyE (isElement_embedOrd y hy) := by
      simp only [orderedPair, heq]
    rwa [heqP]
  exact universeIntoOrdinalsEmbedding_spec.2 hxE hyE (isElement_embedOrd x hx) hxy hyx'

theorem embedOrd_eq_of_pair_mem {x α : Class} (hx : x ∈ universeClass) (hα : IsElement α)
    (hmem : orderedPair x α (mem_implies_isElement x universeClass hx) hα ∈
      universeIntoOrdinalsEmbedding) :
    embedOrd x hx = α :=
  functionValue_eq_of_mem universeIntoOrdinalsEmbedding x α
    (mem_implies_isElement x universeClass hx) hα
    isFunction_universeIntoOrdinalsEmbedding
    (mem_domain_universeIntoOrdinalsEmbedding hx) hmem

theorem embedOrd_eq_of_pair_mem' {x α : Class} (hx : x ∈ universeClass) (hα : IsElement α)
    {hx' : IsElement x}
    (hmem : orderedPair x α hx' hα ∈ universeIntoOrdinalsEmbedding) :
    embedOrd x hx = α := by
  have hmem' :
      orderedPair x α (mem_implies_isElement x universeClass hx) hα ∈
        universeIntoOrdinalsEmbedding := by
    have heqP :
        orderedPair x α (mem_implies_isElement x universeClass hx) hα =
          orderedPair x α hx' hα := by
      simp only [orderedPair]
    rwa [heqP]
  exact embedOrd_eq_of_pair_mem hx hα hmem'

/-! ### Pullback relation on $\universe$ -/

def universeWellOrderFormula (v : Fin 1 → Class) : Prop :=
  ∃ x y, ∃ (hx : IsElement x) (hy : IsElement y),
    v 0 = orderedPair x y hx hy ∧
      x ∈ universeClass ∧ y ∈ universeClass ∧
      ∃ α β, ∃ (hα : IsElement α) (hβ : IsElement β),
        orderedPair x α hx hα ∈ universeIntoOrdinalsEmbedding ∧
          orderedPair y β hy hβ ∈ universeIntoOrdinalsEmbedding ∧
          α ∈ β

theorem universeWellOrderFormula_iff (p : Class) :
    universeWellOrderFormula (Fin.cases p Fin.elim0) ↔
      ∃ x y, ∃ (hx : IsElement x) (hy : IsElement y),
        p = orderedPair x y hx hy ∧
          x ∈ universeClass ∧ y ∈ universeClass ∧
          ∃ α β, ∃ (hα : IsElement α) (hβ : IsElement β),
            orderedPair x α hx hα ∈ universeIntoOrdinalsEmbedding ∧
              orderedPair y β hy hβ ∈ universeIntoOrdinalsEmbedding ∧
              α ∈ β := by
  simp [universeWellOrderFormula]

noncomputable def universeWellOrder : Class :=
  Classical.choose
    (schemaOfClassComprehension (n := 0) universeWellOrderFormula Fin.elim0)

theorem mem_universeWellOrder_iff (p : Class) :
    p ∈ universeWellOrder ↔
      universeWellOrderFormula (Fin.cases p Fin.elim0) ∧ IsElement p :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0) universeWellOrderFormula Fin.elim0) p

theorem mem_universeWellOrder_iff' {x y : Class}
    (hx : x ∈ universeClass) (hy : y ∈ universeClass) :
    let hxE := mem_implies_isElement x universeClass hx
    let hyE := mem_implies_isElement y universeClass hy
    orderedPair x y hxE hyE ∈ universeWellOrder ↔ embedOrd x hx ∈ embedOrd y hy := by
  intro hxE hyE
  rw [mem_universeWellOrder_iff, universeWellOrderFormula_iff]
  constructor
  · rintro ⟨⟨x', y', hx', hy', heq, hxU, hyU, α, β, hα, hβ, hxα, hyβ, hαβ⟩, _⟩
    obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hxE hyE hx' hy').mp heq
    have hIx : embedOrd x hx = α := embedOrd_eq_of_pair_mem hx hα hxα
    have hIy : embedOrd y hy = β := embedOrd_eq_of_pair_mem hy hβ hyβ
    exact hIx ▸ hIy ▸ hαβ
  · intro hmem
    refine ⟨⟨x, y, hxE, hyE, rfl, hx, hy,
      embedOrd x hx, embedOrd y hy, isElement_embedOrd x hx, isElement_embedOrd y hy,
      mem_pair_embedOrd x hx, mem_pair_embedOrd y hy, hmem⟩,
      isElement_orderedPair x y hxE hyE⟩

/-! ### Strict ordering / connected / well-founded -/

theorem isRelationFrom_universeWellOrder :
    IsRelationFrom universeWellOrder universeClass universeClass := by
  intro p hp
  rcases (mem_universeWellOrder_iff p).mp hp with ⟨hform, _⟩
  rcases (universeWellOrderFormula_iff p).mp hform with
    ⟨x, y, hx, hy, rfl, hxU, hyU, _⟩
  exact (mem_cartesianProduct_iff' universeClass universeClass
      (orderedPair x y hx hy)).mpr ⟨x, y, hx, hy, rfl, hxU, hyU⟩

theorem isAsymmetricOn_universeWellOrder :
    IsAsymmetricOn universeWellOrder universeClass := by
  intro x y hxU hyU hx hy hxy hyx
  have hxy' := (mem_universeWellOrder_iff' hxU hyU).mp hxy
  have hyx' := (mem_universeWellOrder_iff' hyU hxU).mp hyx
  have hyOrd := embedOrd_isOrdinal y hyU
  exact absurd hyx' (not_mem_of_mem_isOrdinal hyOrd hxy')

theorem isTransitive_universeWellOrder : IsTransitive universeWellOrder := by
  intro x y z hx hy hz hxy hyz
  -- recover universe membership from the pairs being in a relation from V to V
  have hxyU := isRelationFrom_universeWellOrder hxy
  have hyzU := isRelationFrom_universeWellOrder hyz
  rcases (mem_cartesianProduct_iff' universeClass universeClass
      (orderedPair x y hx hy)).mp hxyU with ⟨x', y', hx', hy', heq, hxU, hyU⟩
  obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hx hy hx' hy').mp heq
  rcases (mem_cartesianProduct_iff' universeClass universeClass
      (orderedPair y z hy hz)).mp hyzU with ⟨y'', z', hy'', hz', heq', _, hzU⟩
  obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hy hz hy'' hz').mp heq'
  have hxy' := (mem_universeWellOrder_iff' hxU hyU).mp hxy
  have hyz' := (mem_universeWellOrder_iff' hyU hzU).mp hyz
  have hzOrd := embedOrd_isOrdinal z hzU
  -- I(x) ∈ I(y) ∈ I(z) and I(z) transitive ⇒ I(x) ∈ I(z)
  have hxInz : embedOrd x hxU ∈ embedOrd z hzU :=
    hzOrd.2.1 (embedOrd y hyU) hyz' (embedOrd x hxU) hxy'
  exact (mem_universeWellOrder_iff' hxU hzU).mpr hxInz

theorem isStrictOrderingOn_universeWellOrder :
    IsStrictOrderingOn universeWellOrder universeClass :=
  ⟨isRelationFrom_universeWellOrder, isAsymmetricOn_universeWellOrder,
    isTransitive_universeWellOrder⟩

theorem isConnectedOn_universeWellOrder :
    IsConnectedOn universeWellOrder universeClass := by
  intro x y hxU hyU hne hx hy
  have hxOrd := embedOrd_isOrdinal x hxU
  have hyOrd := embedOrd_isOrdinal y hyU
  rcases ordinals_are_comparable (embedOrd x hxU) hxOrd (embedOrd y hyU) hyOrd with
    h | h | h
  · left
    exact (mem_universeWellOrder_iff' hxU hyU).mpr h
  · exact absurd (embedOrd_inj hxU hyU h) hne
  · right
    exact (mem_universeWellOrder_iff' hyU hxU).mpr h

/-! ### Image of a subclass under the embedding (for well-foundedness) -/

def embedImageFormula (Y : Class) (v : Fin 1 → Class) : Prop :=
  ∃ y, y ∈ Y ∧ y ∈ universeClass ∧
    ∃ (hy : IsElement y) (hα : IsElement (v 0)),
      orderedPair y (v 0) hy hα ∈ universeIntoOrdinalsEmbedding

theorem embedImageFormula_iff (Y α : Class) :
    embedImageFormula Y (Fin.cases α Fin.elim0) ↔
      ∃ y, y ∈ Y ∧ y ∈ universeClass ∧
        ∃ (hy : IsElement y) (hα : IsElement α),
          orderedPair y α hy hα ∈ universeIntoOrdinalsEmbedding := by
  simp [embedImageFormula]

noncomputable def embedImage (Y : Class) : Class :=
  Classical.choose
    (schemaOfClassComprehension (n := 0) (embedImageFormula Y) Fin.elim0)

theorem mem_embedImage_iff (Y α : Class) :
    α ∈ embedImage Y ↔
      embedImageFormula Y (Fin.cases α Fin.elim0) ∧ IsElement α :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0) (embedImageFormula Y) Fin.elim0) α

theorem mem_embedImage_iff' (Y : Class) {α : Class} :
    α ∈ embedImage Y ↔
      ∃ y, y ∈ Y ∧ ∃ (hyU : y ∈ universeClass), embedOrd y hyU = α := by
  rw [mem_embedImage_iff, embedImageFormula_iff]
  constructor
  · rintro ⟨⟨y, hyY, hyU, hy, hα, hpair⟩, _⟩
    exact ⟨y, hyY, hyU, embedOrd_eq_of_pair_mem' hyU hα hpair⟩
  · rintro ⟨y, hyY, hyU, rfl⟩
    exact ⟨⟨y, hyY, hyU, mem_implies_isElement y universeClass hyU,
      isElement_embedOrd y hyU, mem_pair_embedOrd y hyU⟩,
      isElement_embedOrd y hyU⟩

theorem embedImage_subset_ordinals (Y : Class) : embedImage Y ⊆ ordinals := by
  intro α hα
  rcases (mem_embedImage_iff' Y).mp hα with ⟨y, _, hyU, rfl⟩
  exact embedOrd_mem_ordinals y hyU

theorem isWellFoundedOn_universeWellOrder :
    IsWellFoundedOn universeWellOrder universeClass := by
  refine ⟨isRelationFrom_universeWellOrder, ?_⟩
  intro Y hY hne
  rcases hne with ⟨y0, hy0Y⟩
  have hy0U : y0 ∈ universeClass := hY y0 hy0Y
  have hneImg : ∃ α, α ∈ embedImage Y :=
    ⟨embedOrd y0 hy0U, (mem_embedImage_iff' Y).mpr ⟨y0, hy0Y, hy0U, rfl⟩⟩
  rcases ordinals_class_wellFounded (embedImage_subset_ordinals Y) hneImg with
    ⟨α, hαS, hmin⟩
  rcases (mem_embedImage_iff' Y).mp hαS with ⟨x, hxY, hxU, rfl⟩
  refine ⟨x, hxY, ?_⟩
  intro z hzY
  have hzU : z ∈ universeClass := hY z hzY
  have hzImg : embedOrd z hzU ∈ embedImage Y :=
    (mem_embedImage_iff' Y).mpr ⟨z, hzY, hzU, rfl⟩
  rcases hmin hzImg with hmem | heq
  · left
    exact (mem_universeWellOrder_iff' hxU hzU).mpr hmem
  · right
    exact embedOrd_inj hxU hzU heq

/-- Main theorem: $\universe$ has a strict well-ordering. -/
theorem universe_is_well_orderable :
    IsStrictOrderingOn universeWellOrder universeClass ∧
      IsConnectedOn universeWellOrder universeClass ∧
      IsWellFoundedOn universeWellOrder universeClass :=
  ⟨isStrictOrderingOn_universeWellOrder, isConnectedOn_universeWellOrder,
    isWellFoundedOn_universeWellOrder⟩

end MkLib
