/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/sy3zXmakiZ9ad3CRf1nqe

  Coverage failed. The node concludes that alpha is not order-isomorphic to the initial segment
  of beta. The main declaration concludes there is no order isomorphism from alpha onto beta.
  The identification of the segment with beta is a helper. The coverage review is stale: the
  statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Functions.FunctionFrom
import MkLib.SetTheory.Definitions.Functions.FunctionValue
import MkLib.SetTheory.Definitions.Orderings.OrderIsomorphism
import MkLib.SetTheory.Definitions.Orderings.InitialSegment
import MkLib.SetTheory.Definitions.Relations.RelationDomain
import MkLib.SetTheory.Definitions.Relations.RelationImage
import MkLib.SetTheory.Definitions.Relations.RelationRange
import MkLib.MemImpliesIsElement
import MkLib.SetTheory.Axioms.Extensionality
import MkLib.SetTheory.Axioms.SchemaOfClassComprehension
import MkLib.SetTheory.Definitions.Ordinals.OrdinalNumber
import MkLib.SetTheory.Theorems.ClassOfOrdinalsIsTransitive
import MkLib.SetTheory.Theorems.CorollaryProperRestrictionOrderIsomorphism
import MkLib.SetTheory.Theorems.NoOrdinalContainsItself
import MkLib.SetTheory.Theorems.OrdinalMembershipHelpers
import MkLib.SetTheory.Theorems.OrderIsomorphismProperties
import MkLib.SetTheory.Theorems.OrdinalsAreComparable
import MkLib.SetTheory.Theorems.OrdinalsClassWellFounded
import MkLib.SetTheory.Theorems.SubsetOfElement

namespace MkLib

private theorem mem_initialSegment_membership_iff {α β x : Class}
    (hα : IsOrdinal α) (hβα : β ∈ α) :
    x ∈ initialSegment (membershipRelationOn α) α β ↔ x ∈ β := by
  rw [mem_initialSegment_iff, initialSegmentFormulaFor_iff]
  constructor
  · intro ⟨⟨hxα, ⟨hx, ha, hpair⟩⟩, _⟩
    exact (mem_membershipRelationOn_iff' α hxα hβα).mp hpair
  · intro hxβ
    have hxα := hα.2.1 β hβα x hxβ
    refine ⟨⟨hxα, ⟨mem_implies_isElement x α hxα, mem_implies_isElement β α hβα, ?_⟩⟩,
      mem_implies_isElement x α hxα⟩
    exact (mem_membershipRelationOn_iff' α hxα hβα).mpr hxβ

theorem initialSegment_membership_eq {α β : Class}
    (hα : IsOrdinal α) (hβα : β ∈ α) :
    initialSegment (membershipRelationOn α) α β = β := by
  apply extensionality
  intro x
  constructor
  · intro hx
    exact (mem_initialSegment_membership_iff hα hβα).mp hx
  · intro hxβ
    exact (mem_initialSegment_membership_iff hα hβα).mpr hxβ

private def ordinalIsoToMemberFormula (v : Fin 1 → Class) : Prop :=
  let α := v 0
  α ∈ ordinals ∧
    ∃ β, β ∈ α ∧ ∃ f, IsOrderIsomorphismFrom f α β (membershipRelationOn α) (membershipRelationOn β)

private theorem ordinalIsoToMemberFormula_iff (α : Class) :
    ordinalIsoToMemberFormula (Fin.cases α Fin.elim0) ↔
      α ∈ ordinals ∧
        ∃ β, β ∈ α ∧ ∃ f, IsOrderIsomorphismFrom f α β (membershipRelationOn α) (membershipRelationOn β) := by
  simp [ordinalIsoToMemberFormula]

private noncomputable def ordinalsIsoToMember : Class :=
  Classical.choose (schemaOfClassComprehension (n := 0) ordinalIsoToMemberFormula Fin.elim0)

private theorem mem_ordinalsIsoToMember_iff (α : Class) :
    α ∈ ordinalsIsoToMember ↔
      ordinalIsoToMemberFormula (Fin.cases α Fin.elim0) ∧ IsElement α :=
  Classical.choose_spec (schemaOfClassComprehension (n := 0) ordinalIsoToMemberFormula Fin.elim0) α

private theorem mem_ordinalsIsoToMember_iff' (α : Class) :
    α ∈ ordinalsIsoToMember ↔
      α ∈ ordinals ∧
        ∃ β, β ∈ α ∧ ∃ f, IsOrderIsomorphismFrom f α β (membershipRelationOn α) (membershipRelationOn β) := by
  rw [mem_ordinalsIsoToMember_iff, ordinalIsoToMemberFormula_iff]
  refine Iff.intro (fun ⟨⟨hOrd, hiso⟩, _⟩ => ⟨hOrd, hiso⟩) (fun ⟨hOrd, hiso⟩ => ?_)
  exact ⟨⟨hOrd, hiso⟩, (mem_ordinals_iff' α).mp hOrd |>.1⟩

private theorem ordinalsIsoToMember_subset_ordinals : ordinalsIsoToMember ⊆ ordinals :=
  fun α hα => (mem_ordinalsIsoToMember_iff' α).mp hα |>.1

private theorem ordinal_ssubset_of_mem {α β : Class} (hα : IsOrdinal α) (hβα : β ∈ α) :
    β ⊊ α := by
  refine ⟨subset_of_mem_isTransitiveClass hβα hα.2.1, ?_⟩
  intro heq
  rw [heq] at hβα
  exact not_mem_self_of_isOrdinal hα hβα

private theorem relationImage_subset_codomain_of_orderIso {f X Y R_X R_Y S : Class}
    (hiso : IsOrderIsomorphismFrom f X Y R_X R_Y) (hS : S ⊆ X) :
    relationImage f S ⊆ Y := by
  rcases hiso with ⟨hf, hdom, _⟩
  intro y hy
  rcases (mem_relationImage_iff' f S y).mp hy with ⟨x, hx, hy', hSx, hxy⟩
  have hxX := hS x hSx
  have hxdom : x ∈ relationDomain f := hdom.symm ▸ hxX
  have hyY := functionValue_mem_codomain hf.1 hxX hx hxdom
  exact functionValue_eq_of_mem f x y hx hy' hf.1.2 hxdom hxy ▸ hyY

private theorem membershipRelationOn_agree_of_subset {X S x y : Class}
    (hSsub : S ⊆ X) (hxS : x ∈ S) (hyS : y ∈ S) :
    let hx := mem_implies_isElement x S hxS
    let hy := mem_implies_isElement y S hyS
    orderedPair x y hx hy ∈ membershipRelationOn S ↔
      orderedPair x y (mem_implies_isElement x X (hSsub x hxS))
        (mem_implies_isElement y X (hSsub y hyS)) ∈ membershipRelationOn X := by
  intro hx hy
  constructor
  · intro h
    exact (mem_membershipRelationOn_iff' X (hSsub x hxS) (hSsub y hyS)).mpr
      ((mem_membershipRelationOn_iff' S hxS hyS).mp h)
  · intro h
    exact (mem_membershipRelationOn_iff' S hxS hyS).mpr
      ((mem_membershipRelationOn_iff' X (hSsub x hxS) (hSsub y hyS)).mp h)

private theorem orderIso_relRestrict_membershipOn_delta {f γ δ : Class}
    (hδsub : δ ⊆ γ) (hδssub : δ ⊊ γ)
    (hgiso : IsOrderIsomorphismFrom f γ δ (membershipRelationOn γ) (membershipRelationOn δ)) :
    IsOrderIsomorphismFrom (relRestrict f δ) δ (relationImage f δ)
      (membershipRelationOn δ) (membershipRelationOn (relationImage f δ)) := by
  rcases properRestriction_orderIso hgiso hδssub with ⟨hf, hdom, hiff⟩
  refine ⟨hf, hdom, ?_⟩
  intro x y hxδ hyδ
  let hxδ' := mem_implies_isElement x δ hxδ
  let hyδ' := mem_implies_isElement y δ hyδ
  let hxdom := hdom.symm ▸ hxδ
  let hydom := hdom.symm ▸ hyδ
  let fx := functionValue (relRestrict f δ) x hxδ' hf.1.2 hxdom
  let fy := functionValue (relRestrict f δ) y hyδ' hf.1.2 hydom
  let hfx := (mem_functionValue_iff (relRestrict f δ) x hxδ' hf.1.2 hxdom).1
  let hfy := (mem_functionValue_iff (relRestrict f δ) y hyδ' hf.1.2 hydom).1
  have hpairf : orderedPair x fx hxδ' hfx ∈ f :=
    (mem_relRestrict_iff' f δ hxδ' hfx).mp (mem_functionValue_iff (relRestrict f δ) x hxδ' hf.1.2 hxdom).2 |>.1
  have hfximg : fx ∈ relationImage f δ := by
    rw [mem_relationImage_iff' f δ fx]
    exact ⟨x, hxδ', hfx, hxδ, hpairf⟩
  have hpairfy : orderedPair y fy hyδ' hfy ∈ f :=
    (mem_relRestrict_iff' f δ hyδ' hfy).mp (mem_functionValue_iff (relRestrict f δ) y hyδ' hf.1.2 hydom).2 |>.1
  have hfyimg : fy ∈ relationImage f δ := by
    rw [mem_relationImage_iff' f δ fy]
    exact ⟨y, hyδ', hfy, hyδ, hpairfy⟩
  have himgSubδ : relationImage f δ ⊆ δ :=
    relationImage_subset_codomain_of_orderIso hgiso hδsub
  have hiffδ :
      orderedPair x y hxδ' hyδ' ∈ membershipRelationOn δ ↔
        orderedPair fx fy hfx hfy ∈ membershipRelationOn (relationImage f δ) := by
    constructor
    · intro hxyδ
      have hxyγ := (membershipRelationOn_agree_of_subset hδsub hxδ hyδ).mp hxyδ
      have hxycod := (hiff hxδ hyδ).mp hxyγ
      exact (membershipRelationOn_agree_of_subset (fun _ hx => himgSubδ _ hx) hfximg hfyimg).mpr hxycod
    · intro hxyimg
      have hxyδcod := (membershipRelationOn_agree_of_subset (fun _ hx => himgSubδ _ hx) hfximg hfyimg).mp hxyimg
      have hxyγ := (hiff hxδ hyδ).mpr hxyδcod
      exact (membershipRelationOn_agree_of_subset hδsub hxδ hyδ).mpr hxyγ
  exact hiffδ

private theorem exists_preimage_mem_relationImage {f X Y δ η : Class}
    (_hf : IsFunctionFrom f X Y) (_hdom : relationDomain f = X) (_hδsub : δ ⊆ X)
    (hη : η ∈ relationImage f δ) :
    ∃ a ∈ δ, ∃ (hael : IsElement a) (hηel : IsElement η),
      orderedPair a η hael hηel ∈ relRestrict f δ := by
  rcases (mem_relationImage_iff' f δ η).mp hη with ⟨a, hael, hηel, haδ, hpair⟩
  refine ⟨a, haδ, hael, hηel, ?_⟩
  exact (mem_relRestrict_iff' f δ hael hηel).mpr ⟨hpair, haδ⟩

private theorem exists_mem_pair_preimage {f α β y : Class}
    (hiso : IsOrderIsomorphismFrom f α β (membershipRelationOn α) (membershipRelationOn β))
    (hyβ : y ∈ β) :
    ∃ w, w ∈ α ∧ ∃ (hx : IsElement w) (hy : IsElement y), orderedPair w y hx hy ∈ f := by
  rcases hiso with ⟨hf, hdom, _⟩
  have hyran : y ∈ relationRange f := hf.2.2 ▸ hyβ
  rcases (mem_relationRange_iff' f y).mp hyran with ⟨w, hw, hy', hfw⟩
  have hwdom : w ∈ relationDomain f := (mem_relationDomain_iff' f w).mpr ⟨y, hw, hy', hfw⟩
  have hwα : w ∈ α := hdom.symm ▸ hwdom
  exact ⟨w, hwα, hw, hy', hfw⟩

private theorem mem_relationImage_of_functionValue {f X Y δ b : Class}
    (hf : IsFunctionFrom f X Y) (hdom : relationDomain f = X) (hδsub : δ ⊆ X)
    (hbδ : b ∈ δ) :
    functionValue (relRestrict f δ) b (mem_implies_isElement b δ hbδ)
      (isFunctionFrom_relRestrict hf hδsub hdom).2
      ((relationDomain_relRestrict hdom hδsub).symm ▸ hbδ) ∈ relationImage f δ := by
  let hael := mem_implies_isElement b δ hbδ
  let hdomδ := relationDomain_relRestrict hdom hδsub
  let hfb := functionValue (relRestrict f δ) b hael (isFunctionFrom_relRestrict hf hδsub hdom).2
    (hdomδ.symm ▸ hbδ)
  let hfbel := (mem_functionValue_iff (relRestrict f δ) b hael (isFunctionFrom_relRestrict hf hδsub hdom).2
    (hdomδ.symm ▸ hbδ)).1
  have hpair : orderedPair b hfb hael hfbel ∈ f :=
    (mem_relRestrict_iff' f δ hael hfbel).mp (mem_functionValue_iff (relRestrict f δ) b hael
      (isFunctionFrom_relRestrict hf hδsub hdom).2 (hdomδ.symm ▸ hbδ)).2 |>.1
  rw [mem_relationImage_iff' f δ hfb]
  exact ⟨b, hael, hfbel, hbδ, hpair⟩

private theorem mem_relationImage_of_mem_via_orderIso {f γ δ η ζ : Class}
    (hgiso : IsOrderIsomorphismFrom f γ δ (membershipRelationOn γ) (membershipRelationOn δ))
    (hδsub : δ ⊆ γ) (hδ : IsOrdinal δ) (hη : η ∈ relationImage f δ) (hζη : ζ ∈ η) :
    ζ ∈ relationImage f δ := by
  rcases exists_preimage_mem_relationImage hgiso.1.1 hgiso.2.1 hδsub hη with
    ⟨z, hzδ, hzel, hηel, hpairδ⟩
  have hηδ : η ∈ δ := relationImage_subset_codomain_of_orderIso hgiso hδsub η hη
  have hζδ : ζ ∈ δ := hδ.2.1 η hηδ ζ hζη
  obtain ⟨w, hwγ, hwel, hζel', hfwζ⟩ := exists_mem_pair_preimage hgiso hζδ
  have hgz : functionValue f w hwel hgiso.1.1.2 (hgiso.2.1.symm ▸ hwγ) = ζ :=
    functionValue_eq_of_mem f w ζ hwel hζel' hgiso.1.1.2 (hgiso.2.1.symm ▸ hwγ) hfwζ
  have hzγ : z ∈ γ := hδsub z hzδ
  let hzdom := hgiso.2.1.symm ▸ hδsub z hzδ
  have hfz : functionValue f z hzel hgiso.1.1.2 hzdom = η :=
    functionValue_eq_of_mem f z η hzel hηel hgiso.1.1.2 hzdom
      ((mem_relRestrict_iff' f δ hzel hηel).mp hpairδ).1
  have hpairζη : orderedPair ζ η (mem_implies_isElement ζ δ hζδ) (mem_implies_isElement η δ hηδ) ∈
      membershipRelationOn δ :=
    (mem_membershipRelationOn_iff' δ hζδ hηδ).mpr hζη
  let hfwel := (mem_functionValue_iff f w hwel hgiso.1.1.2 (hgiso.2.1.symm ▸ hwγ)).1
  have hpairfwfz : orderedPair (functionValue f w hwel hgiso.1.1.2 (hgiso.2.1.symm ▸ hwγ))
      (functionValue f z hzel hgiso.1.1.2 hzdom) hfwel
      (mem_functionValue_iff f z hzel hgiso.1.1.2 hzdom).1 ∈ membershipRelationOn δ := by
    simpa [hgz, hfz] using hpairζη
  have hwz : w ∈ z :=
    (mem_membershipRelationOn_iff' γ hwγ hzγ).mp ((hgiso.2.2 hwγ hzγ).mpr hpairfwfz)
  have hwδ : w ∈ δ := hδ.2.1 z hzδ w hwz
  have hfw : functionValue (relRestrict f δ) w (mem_implies_isElement w δ hwδ)
      (isFunctionFrom_relRestrict hgiso.1.1 hδsub hgiso.2.1).2
      ((relationDomain_relRestrict hgiso.2.1 hδsub).symm ▸ hwδ) = ζ :=
    (functionValue_relRestrict_eq hgiso.1.1 hδsub hgiso.2.1 hwδ).trans hgz
  rw [← hfw]
  exact mem_relationImage_of_functionValue hgiso.1.1 hgiso.2.1 hδsub hwδ

private theorem isTransitiveClass_relationImage_restrict {f γ δ : Class}
    (hδ : IsOrdinal δ) (hδsub : δ ⊆ γ) (_hδssub : δ ⊊ γ)
    (hgiso : IsOrderIsomorphismFrom f γ δ (membershipRelationOn γ) (membershipRelationOn δ)) :
    IsTransitiveClass (relationImage f δ) := by
  intro η hη ζ hζ
  exact mem_relationImage_of_mem_via_orderIso hgiso hδsub hδ hη hζ

private theorem isOrdinal_relationImage_restrict {f γ δ : Class}
    (hδ : IsOrdinal δ) (hδsub : δ ⊆ γ) (hδssub : δ ⊊ γ)
    (hgiso : IsOrderIsomorphismFrom f γ δ (membershipRelationOn γ) (membershipRelationOn δ)) :
    IsOrdinal (relationImage f δ) := by
  have himgSubδ : relationImage f δ ⊆ δ :=
    relationImage_subset_codomain_of_orderIso hgiso hδsub
  refine ⟨subset_of_element hδ.1 himgSubδ,
    isTransitiveClass_relationImage_restrict hδ hδsub hδssub hgiso,
    isWellOrderedByMembershipOn_of_subset himgSubδ hδ.2.2⟩

theorem no_ordinal_isomorphic_to_initial_segment (α β : Class) (hα : IsOrdinal α) (hβα : β ∈ α) :
    ¬ ∃ f, IsOrderIsomorphismFrom f α β (membershipRelationOn α) (membershipRelationOn β) := by
  rintro ⟨f, hfiso⟩
  have hαmem : α ∈ ordinals := (mem_ordinals_iff' α).mpr hα
  have hαinS : α ∈ ordinalsIsoToMember := by
    rw [mem_ordinalsIsoToMember_iff']
    exact ⟨hαmem, β, hβα, f, hfiso⟩
  rcases ordinals_class_wellFounded ordinalsIsoToMember_subset_ordinals ⟨α, hαinS⟩ with
    ⟨γ, hγmem, hγmin⟩
  rcases (mem_ordinalsIsoToMember_iff' γ).mp hγmem with ⟨hγOrd, δ, hδγ, g, hgiso⟩
  have hγ : IsOrdinal γ := (mem_ordinals_iff' γ).mp hγOrd
  have hδOrd : IsOrdinal δ :=
    (mem_ordinals_iff' δ).mp (ordinals_isTransitiveClass γ hγOrd δ hδγ)
  have hδsubγ : δ ⊆ γ := subset_of_mem_isTransitiveClass hδγ hγ.2.1
  have hδsub : δ ⊊ γ := ordinal_ssubset_of_mem hγ hδγ
  rcases properRestriction_orderIso_and_proper hgiso hδsub with ⟨_, hδimgSub⟩
  have hδimgOrd : IsOrdinal (relationImage g δ) :=
    isOrdinal_relationImage_restrict hδOrd hδsubγ hδsub hgiso
  have hδimgMem : relationImage g δ ∈ δ :=
    mem_of_proper_subset_isOrdinal hδOrd hδimgOrd hδimgSub.1
      (exists_mem_sdiff_of_ssubset hδimgSub)
  have hδinS : δ ∈ ordinalsIsoToMember := by
    rw [mem_ordinalsIsoToMember_iff']
    have hδmem : δ ∈ ordinals := (mem_ordinals_iff' δ).mpr hδOrd
    refine ⟨hδmem, relationImage g δ, hδimgMem, relRestrict g δ, ?_⟩
    exact orderIso_relRestrict_membershipOn_delta hδsubγ hδsub hgiso
  rcases hγmin hδinS with hγδ | hγeq
  · exact not_mem_of_mem_isOrdinal hγ hδγ hγδ
  · subst hγeq
    exact not_mem_self_of_isOrdinal hδOrd hδγ

end MkLib
