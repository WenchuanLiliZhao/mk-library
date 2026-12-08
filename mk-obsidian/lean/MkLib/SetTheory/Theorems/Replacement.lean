/-
  mklib:link node=wiki-nodes/set-theory/replacement.md
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.CartesianProduct
import MkLib.SetTheory.Definitions.Functions.EmbedsInto
import MkLib.SetTheory.Definitions.Functions.Function
import MkLib.SetTheory.Definitions.Functions.FunctionFrom
import MkLib.SetTheory.Definitions.Functions.FunctionValue
import MkLib.SetTheory.Definitions.Functions.Injective
import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Definitions.Relations.RelationDomain
import MkLib.SetTheory.Definitions.Relations.RelationRange
import MkLib.SetTheory.Definitions.Classes.UniversalClass
import MkLib.SetTheory.Axioms.Extensionality
import MkLib.SetTheory.Axioms.LimitationOfSize
import MkLib.SetTheory.Axioms.SchemaOfClassComprehension
import MkLib.SetTheory.Theorems.OrderedPairCharacterization
import MkLib.SetTheory.Theorems.OrderedPairIsElement

namespace MkLib

theorem exists_preimage_along_injection {F I v : Class} (hF : ∃ X Y, IsRelationFrom F X Y) (hv : v ∈ universeClass)
    (hIfrom : IsFunctionFrom I universeClass (relationRange F hF))
    (hIdom : relationDomain I (isRelation I universeClass (relationRange F hF) hIfrom.1) = universeClass) :
    ∃ a, ∃ (ha : IsElement a) (hy : IsElement (functionValue I (isRelation I universeClass (relationRange F hF) hIfrom.1) v
      ((mem_universeClass_iff_isElement v).mp hv) hIfrom.2 (hIdom.symm ▸ hv))),
      orderedPair a (functionValue I (isRelation I universeClass (relationRange F hF) hIfrom.1) v ((mem_universeClass_iff_isElement v).mp hv) hIfrom.2
        (hIdom.symm ▸ hv)) ha hy ∈ F := by
  let hvElem := (mem_universeClass_iff_isElement v).mp hv
  let hvDom := hIdom.symm ▸ hv
  let y := functionValue I (isRelation I universeClass (relationRange F hF) hIfrom.1) v hvElem hIfrom.2 hvDom
  obtain ⟨hy, hIy⟩ := mem_functionValue_iff I (isRelation I universeClass (relationRange F hF) hIfrom.1) v hvElem hIfrom.2 hvDom
  have hyRan : y ∈ relationRange F hF := by
    rcases (mem_cartesianProduct_iff' universeClass (relationRange F hF)
        (orderedPair v y hvElem hy)).mp (hIfrom.1 hIy) with
      ⟨_, y', hv', hy', heq, _, hyY⟩
    obtain ⟨_, rfl⟩ := (orderedPair_eq_iff hvElem hy hv' hy').mp heq
    exact hyY
  obtain ⟨a, ha, _, hFa⟩ := (mem_relationRange_iff' F hF y).mp hyRan
  exact ⟨a, ha, hy, hFa⟩

noncomputable def sectionPreimage (F I : Class) (hF : ∃ X Y, IsRelationFrom F X Y) (v : Class) (hv : v ∈ universeClass)
    (hIfrom : IsFunctionFrom I universeClass (relationRange F hF))
    (hIdom : relationDomain I (isRelation I universeClass (relationRange F hF) hIfrom.1) = universeClass) : Class :=
  Classical.choose (exists_preimage_along_injection (F := F) (I := I) (hF := hF) (v := v) hv hIfrom hIdom)

theorem sectionPreimage_spec {F I v : Class} (hF : ∃ X Y, IsRelationFrom F X Y) (hv : v ∈ universeClass)
    (hIfrom : IsFunctionFrom I universeClass (relationRange F hF))
    (hIdom : relationDomain I (isRelation I universeClass (relationRange F hF) hIfrom.1) = universeClass) :
    ∃ (ha : IsElement (sectionPreimage F I hF v hv hIfrom hIdom))
      (hy : IsElement (functionValue I (isRelation I universeClass (relationRange F hF) hIfrom.1) v ((mem_universeClass_iff_isElement v).mp hv) hIfrom.2
        (hIdom.symm ▸ hv))),
      orderedPair (sectionPreimage F I hF v hv hIfrom hIdom)
        (functionValue I (isRelation I universeClass (relationRange F hF) hIfrom.1) v ((mem_universeClass_iff_isElement v).mp hv) hIfrom.2 (hIdom.symm ▸ hv))
        ha hy ∈ F :=
  Classical.choose_spec (exists_preimage_along_injection (F := F) (I := I) (hF := hF) (v := v) hv hIfrom hIdom)

private theorem sectionPreimage_univ_mem_eq {F I v : Class} (hF : ∃ X Y, IsRelationFrom F X Y)
    (hIfrom : IsFunctionFrom I universeClass (relationRange F hF))
    (hIdom : relationDomain I (isRelation I universeClass (relationRange F hF) hIfrom.1) = universeClass) {hv hv' : v ∈ universeClass} :
    sectionPreimage F I hF v hv hIfrom hIdom = sectionPreimage F I hF v hv' hIfrom hIdom := by
  rfl

def chosenSectionFormula (F I : Class) (hF : ∃ X Y, IsRelationFrom F X Y) (v : Fin 1 → Class) : Prop :=
  ∃ v₀ a, ∃ (hv₀ : v₀ ∈ universeClass) (ha : IsElement a),
    let hv₀Elem := (mem_universeClass_iff_isElement v₀).mp hv₀
    v 0 = orderedPair v₀ a hv₀Elem ha ∧
      (∃ (hIfrom : IsFunctionFrom I universeClass (relationRange F hF))
          (hIdom : relationDomain I (isRelation I universeClass (relationRange F hF) hIfrom.1) = universeClass),
        a = sectionPreimage F I hF v₀ hv₀ hIfrom hIdom)

theorem chosenSectionFormula_iff (F I p : Class) (hF : ∃ X Y, IsRelationFrom F X Y) :
    chosenSectionFormula F I hF (Fin.cases p Fin.elim0) ↔
      ∃ v₀ a, ∃ (hv₀ : v₀ ∈ universeClass) (ha : IsElement a),
        let hv₀Elem := (mem_universeClass_iff_isElement v₀).mp hv₀
        p = orderedPair v₀ a hv₀Elem ha ∧
          (∃ (hIfrom : IsFunctionFrom I universeClass (relationRange F hF))
              (hIdom : relationDomain I (isRelation I universeClass (relationRange F hF) hIfrom.1) = universeClass),
            a = sectionPreimage F I hF v₀ hv₀ hIfrom hIdom) := by
  simp [chosenSectionFormula, Fin.cases]

noncomputable def chosenSectionGraph (F I : Class) (hF : ∃ X Y, IsRelationFrom F X Y) : Class :=
  Classical.choose
    (schemaOfClassComprehension (n := 0) (chosenSectionFormula F I hF) Fin.elim0)

theorem mem_chosenSectionGraph_iff (F I p : Class) (hF : ∃ X Y, IsRelationFrom F X Y) :
    p ∈ chosenSectionGraph F I hF ↔
      chosenSectionFormula F I hF (Fin.cases p Fin.elim0) ∧ IsElement p :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0) (chosenSectionFormula F I hF) Fin.elim0) p

theorem mem_chosenSectionGraph_iff' (F I p : Class) (hF : ∃ X Y, IsRelationFrom F X Y) :
    p ∈ chosenSectionGraph F I hF ↔
      ∃ v₀ a, ∃ (hv₀ : v₀ ∈ universeClass) (ha : IsElement a),
        let hv₀Elem := (mem_universeClass_iff_isElement v₀).mp hv₀
        p = orderedPair v₀ a hv₀Elem ha ∧
          (∃ (hIfrom : IsFunctionFrom I universeClass (relationRange F hF))
              (hIdom : relationDomain I (isRelation I universeClass (relationRange F hF) hIfrom.1) = universeClass),
            a = sectionPreimage F I hF v₀ hv₀ hIfrom hIdom) := by
  rw [mem_chosenSectionGraph_iff, chosenSectionFormula_iff]
  refine Iff.intro (fun ⟨h, _⟩ => h) (fun ⟨v₀, a, hv₀, ha, heq, hch⟩ =>
    let hv₀Elem := (mem_universeClass_iff_isElement v₀).mp hv₀
    ⟨⟨v₀, a, hv₀, ha, heq, hch⟩, heq ▸ isElement_orderedPair v₀ a hv₀Elem ha⟩)

theorem mem_chosenSectionGraph_pair {F I v₀ : Class} (hF : ∃ X Y, IsRelationFrom F X Y) (hv₀ : v₀ ∈ universeClass)
    (hIfrom : IsFunctionFrom I universeClass (relationRange F hF))
    (hIdom : relationDomain I (isRelation I universeClass (relationRange F hF) hIfrom.1) = universeClass) :
    ∃ (ha : IsElement (sectionPreimage F I hF v₀ hv₀ hIfrom hIdom)),
      orderedPair v₀ (sectionPreimage F I hF v₀ hv₀ hIfrom hIdom)
        ((mem_universeClass_iff_isElement v₀).mp hv₀) ha ∈ chosenSectionGraph F I hF := by
  obtain ⟨ha, _, _⟩ := sectionPreimage_spec (F := F) (I := I) (hF := hF) (v := v₀) hv₀ hIfrom hIdom
  refine ⟨ha, ?_⟩
  rw [mem_chosenSectionGraph_iff']
  exact ⟨v₀, sectionPreimage F I hF v₀ hv₀ hIfrom hIdom, hv₀, ha, rfl, ⟨hIfrom, hIdom, rfl⟩⟩

theorem isFunction_chosenSectionGraph {F I : Class} (hF : ∃ X Y, IsRelationFrom F X Y)
    (hIfrom : IsFunctionFrom I universeClass (relationRange F hF))
    (hIdom : relationDomain I (isRelation I universeClass (relationRange F hF) hIfrom.1) = universeClass) :
    IsFunction (chosenSectionGraph F I hF) := by
  refine ⟨⟨universeClass, universeClass, ?_⟩, ?_⟩
  · intro p hp
    rcases (mem_chosenSectionGraph_iff' F I p hF).mp hp with ⟨v₀, a, hv₀, ha, heq, _⟩
    subst heq
    exact (mem_cartesianProduct_iff' universeClass universeClass _).mpr
      ⟨v₀, a, (mem_universeClass_iff_isElement v₀).mp hv₀, ha, rfl, hv₀,
        (mem_universeClass_iff_isElement a).mpr ha⟩
  intro v₀ a a' hv₀Elem ha ha' hmem hmem'
  let hv₀ := (mem_universeClass_iff_isElement v₀).mpr hv₀Elem
  obtain ⟨v₁, a₁, hv₁, ha₁, heq1, ⟨_, _, hch1⟩⟩ :=
    (mem_chosenSectionGraph_iff' F I (orderedPair v₀ a hv₀Elem ha) hF).mp hmem
  obtain ⟨v₂, a₂, hv₂, ha₂, heq2, ⟨_, _, hch2⟩⟩ :=
    (mem_chosenSectionGraph_iff' F I (orderedPair v₀ a' hv₀Elem ha') hF).mp hmem'
  let hv₁Elem := (mem_universeClass_iff_isElement v₁).mp hv₁
  let hv₂Elem := (mem_universeClass_iff_isElement v₂).mp hv₂
  obtain ⟨rfl, haa₁⟩ := (orderedPair_eq_iff hv₀Elem ha hv₁Elem ha₁).mp heq1
  obtain ⟨rfl, haa₂⟩ := (orderedPair_eq_iff hv₀Elem ha' hv₂Elem ha₂).mp heq2
  have hsect_eq :
      sectionPreimage F I hF v₀ hv₁ hIfrom hIdom = sectionPreimage F I hF v₀ hv₂ hIfrom hIdom :=
    sectionPreimage_univ_mem_eq (F := F) (I := I) (hF := hF) (v := v₀) hIfrom hIdom
  exact haa₁.trans hch1 |>.trans hsect_eq |>.trans hch2.symm |>.trans haa₂.symm

theorem relationDomain_chosenSectionGraph_eq {F I : Class} (hF : ∃ X Y, IsRelationFrom F X Y)
    (hIfrom : IsFunctionFrom I universeClass (relationRange F hF))
    (hIdom : relationDomain I (isRelation I universeClass (relationRange F hF) hIfrom.1) = universeClass) :
    relationDomain (chosenSectionGraph F I hF) (isFunction_chosenSectionGraph hF hIfrom hIdom).1 = universeClass := by
  apply extensionality
  intro v₀
  rw [mem_relationDomain_iff' (chosenSectionGraph F I hF) (isFunction_chosenSectionGraph hF hIfrom hIdom).1, mem_universeClass_iff_isElement]
  constructor
  · rintro ⟨a, hv₀Elem, ha, hmem⟩
    let hv₀ := (mem_universeClass_iff_isElement v₀).mpr hv₀Elem
    obtain ⟨v₁, _, hv₁, ha₁, heq, _⟩ :=
      (mem_chosenSectionGraph_iff' F I (orderedPair v₀ a hv₀Elem ha) hF).mp hmem
    let hv₁Elem := (mem_universeClass_iff_isElement v₁).mp hv₁
    obtain ⟨rfl, _⟩ := (orderedPair_eq_iff hv₀Elem ha hv₁Elem ha₁).mp heq
    exact hv₁Elem
  · intro hv₀Elem
    let hv₀ := (mem_universeClass_iff_isElement v₀).mpr hv₀Elem
    obtain ⟨ha, hmem⟩ :=
      mem_chosenSectionGraph_pair (F := F) (I := I) (hF := hF) (v₀ := v₀) hv₀ hIfrom hIdom
    exact ⟨sectionPreimage F I hF v₀ hv₀ hIfrom hIdom, hv₀Elem, ha, hmem⟩

theorem isInjective_chosenSectionGraph {F I : Class} (hF : ∃ X Y, IsRelationFrom F X Y)
    (hf : IsFunction F) (hIfrom : IsFunctionFrom I universeClass (relationRange F hF))
    (hIdom : relationDomain I (isRelation I universeClass (relationRange F hF) hIfrom.1) = universeClass) (hIinj : IsInjective I) :
    IsInjective (chosenSectionGraph F I hF) := by
  have hG : IsFunction (chosenSectionGraph F I hF) :=
    isFunction_chosenSectionGraph hF hIfrom hIdom
  refine ⟨hG, ?_⟩
  intro _ v₀ v₀' hv₀Elem hv₀'Elem hv₀dom hv₀'dom hval
  obtain ⟨ha, hmem⟩ :=
    mem_functionValue_iff (chosenSectionGraph F I hF) hG.1 v₀ hv₀Elem hG hv₀dom
  obtain ⟨ha', hmem'⟩ :=
    mem_functionValue_iff (chosenSectionGraph F I hF) hG.1 v₀' hv₀'Elem hG hv₀'dom
  have hmem' :=
    orderedPair_mem_right (x := v₀')
      (y := functionValue (chosenSectionGraph F I hF) hG.1 v₀' hv₀'Elem hG hv₀'dom)
      (y' := functionValue (chosenSectionGraph F I hF) hG.1 v₀ hv₀Elem hG hv₀dom)
      hv₀'Elem ha' ha hval.symm hmem'
  let a := functionValue (chosenSectionGraph F I hF) hG.1 v₀ hv₀Elem hG hv₀dom
  let hv₀ := (mem_universeClass_iff_isElement v₀).mpr hv₀Elem
  let hv₀' := (mem_universeClass_iff_isElement v₀').mpr hv₀'Elem
  let a₀ := sectionPreimage F I hF v₀ hv₀ hIfrom hIdom
  let a₀' := sectionPreimage F I hF v₀' hv₀' hIfrom hIdom
  obtain ⟨v₁, a₁, hv₁, ha₁, heq1, ⟨_, _, hch1⟩⟩ :=
    (mem_chosenSectionGraph_iff' F I (orderedPair v₀ a hv₀Elem ha) hF).mp hmem
  obtain ⟨v₂, a₂, hv₂, ha₂, heq2, ⟨_, _, hch2⟩⟩ :=
    (mem_chosenSectionGraph_iff' F I (orderedPair v₀' a hv₀'Elem ha) hF).mp hmem'
  let hv₁Elem := (mem_universeClass_iff_isElement v₁).mp hv₁
  let hv₂Elem := (mem_universeClass_iff_isElement v₂).mp hv₂
  obtain ⟨rfl, ha_eq⟩ := (orderedPair_eq_iff hv₀Elem ha hv₁Elem ha₁).mp heq1
  obtain ⟨rfl, ha₂_eq⟩ := (orderedPair_eq_iff hv₀'Elem ha hv₂Elem ha₂).mp heq2
  have ha₀_eq : a = a₀ := ha_eq.trans (hch1.trans (sectionPreimage_univ_mem_eq (F := F) (I := I) (hF := hF) (v := v₀) hIfrom hIdom))
  have ha₀'_eq : a = a₀' := ha₂_eq.trans (hch2.trans (sectionPreimage_univ_mem_eq (F := F) (I := I) (hF := hF) (v := v₀') hIfrom hIdom))
  have ha₀_eq' : a₀ = a₀' := ha₀_eq.symm.trans ha₀'_eq
  rcases sectionPreimage_spec (F := F) (I := I) (hF := hF) (v := v₀) hv₀ hIfrom hIdom with ⟨ha₁', hy₁, hFa₁⟩
  rcases sectionPreimage_spec (F := F) (I := I) (hF := hF) (v := v₀') hv₀' hIfrom hIdom with ⟨ha₂', hy₂, hFa₂⟩
  let hv₀Dom := hIdom.symm ▸ hv₀
  let hv₀'Dom := hIdom.symm ▸ hv₀'
  let y₁ := functionValue I (isRelation I universeClass (relationRange F hF) hIfrom.1) v₀ hv₀Elem hIfrom.2 hv₀Dom
  let y₂ := functionValue I (isRelation I universeClass (relationRange F hF) hIfrom.1) v₀' hv₀'Elem hIfrom.2 hv₀'Dom
  have hFa₂' : orderedPair a₀ y₂ ha₁' hy₂ ∈ F := by simpa [ha₀_eq'] using hFa₂
  have hyeq : y₁ = y₂ :=
    hf.2 (x := a₀) (y := y₁) (y' := y₂) ha₁' hy₁ hy₂ hFa₁ hFa₂'
  exact hIinj.2 hIfrom.2 hv₀Elem hv₀'Elem hv₀Dom hv₀'Dom (by simpa [y₁, y₂] using hyeq)

theorem embedsUniverseInto_relationDomain_of_embedsUniverseInto_relationRange {F I : Class} (hF : ∃ X Y, IsRelationFrom F X Y)
    (hf : IsFunction F) (hIfrom : IsFunctionFrom I universeClass (relationRange F hF))
    (hIdom : relationDomain I (isRelation I universeClass (relationRange F hF) hIfrom.1) = universeClass) (hIinj : IsInjective I) :
    embedsInto universeClass (relationDomain F hF) := by
  let G := chosenSectionGraph F I hF
  refine ⟨G, ⟨fun p hp => ?_, isFunction_chosenSectionGraph (F := F) (I := I) hF hIfrom hIdom,
      relationDomain_chosenSectionGraph_eq (F := F) (I := I) hF hIfrom hIdom⟩,
    isInjective_chosenSectionGraph (F := F) (I := I) hF hf hIfrom hIdom hIinj⟩
  obtain ⟨v₀, a, hv₀, ha, heq, ⟨_, _, hch⟩⟩ :=
    (mem_chosenSectionGraph_iff' F I p hF).mp hp
  subst heq
  rcases sectionPreimage_spec (F := F) (I := I) (hF := hF) (v := v₀) hv₀ hIfrom hIdom with ⟨_, hy, hFa⟩
  let hv₀Elem := (mem_universeClass_iff_isElement v₀).mp hv₀
  have hFa' : orderedPair a (functionValue I (isRelation I universeClass (relationRange F hF) hIfrom.1) v₀ hv₀Elem hIfrom.2 (hIdom.symm ▸ hv₀)) ha hy ∈ F :=
    hch ▸ hFa
  exact (mem_cartesianProduct_iff' universeClass (relationDomain F hF) _).mpr
    ⟨v₀, a, hv₀Elem, ha, rfl, hv₀,
      (mem_relationDomain_iff' F hF a).mpr ⟨functionValue I (isRelation I universeClass (relationRange F hF) hIfrom.1) v₀ hv₀Elem hIfrom.2
        (hIdom.symm ▸ hv₀), ha, hy, hFa'⟩⟩

/--
  Replacement: the range of a function with set domain is a set.
-/
theorem replacement {F : Class} (hf : IsFunction F) (hdom : IsElement (relationDomain F hf.1)) :
    IsElement (relationRange F hf.1) := by
  rcases Classical.em (IsElement (relationRange F hf.1)) with hran | hranNot
  · exact hran
  · rcases embedsUniverseInto_of_not_isElement (C := relationRange F hf.1) hranNot with
      ⟨I, hIfrom, hIinj⟩
    have hEmb :
        embedsInto universeClass (relationDomain F hf.1) :=
      embedsUniverseInto_relationDomain_of_embedsUniverseInto_relationRange hf.1 hf hIfrom
        hIfrom.domain_eq hIinj
    exact absurd hdom (not_isElement_of_embedsUniverseInto (C := relationDomain F hf.1) hEmb)

end MkLib
