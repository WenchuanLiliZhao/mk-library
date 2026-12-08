/-
  mklib:companion of=assets/lean/MkLib/SetTheory/Definitions/Classes/Complement.lean
-/
import MkLib.SetTheory.Definitions.Classes.Complement
import MkLib.SetTheory.Definitions.Classes.EmptyClass
import MkLib.SetTheory.Definitions.Classes.ArbitraryIntersection
import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.MemImpliesIsElement
import MkLib.SetTheory.Definitions.Numbers.NaturalNumber
import MkLib.SetTheory.Definitions.Ordinals.OrdinalNumber
import MkLib.SetTheory.Definitions.Recursion.SuccessorFunction
import MkLib.SetTheory.Theorems.NoOrdinalContainsItself
import MkLib.SetTheory.Theorems.OrderedPairCharacterization
import MkLib.SetTheory.Theorems.OrderedPairIsElement
import MkLib.SetTheory.Theorems.SubsetOfElement

namespace MkLib

private theorem mem_left_of_pair_mem_membershipRelationOn {X x y : Class}
    (hx : IsElement x) (hy : IsElement y)
    (hxy : orderedPair x y hx hy ∈ membershipRelationOn X) : x ∈ X := by
  rcases (mem_cartesianProduct_iff' X X (orderedPair x y hx hy)).mp
      (isRelationFrom_membershipRelationOn X hxy) with
    ⟨x', y', hx', hy', heq, hxX, _⟩
  obtain ⟨rfl, _⟩ := (orderedPair_eq_iff hx hy hx' hy').mp heq
  exact hxX

private theorem mem_right_of_pair_mem_membershipRelationOn {X x y : Class}
    (hx : IsElement x) (hy : IsElement y)
    (hxy : orderedPair x y hx hy ∈ membershipRelationOn X) : y ∈ X := by
  rcases (mem_cartesianProduct_iff' X X (orderedPair x y hx hy)).mp
      (isRelationFrom_membershipRelationOn X hxy) with
    ⟨x', y', hx', hy', heq, _, hyX⟩
  obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hx hy hx' hy').mp heq
  exact hyX

theorem subset_of_mem_isTransitiveClass {α β : Class} (hβ : β ∈ α) (hαTr : IsTransitiveClass α) :
    β ⊆ α :=
  fun x hx => hαTr β hβ x hx

theorem mem_or_eq_or_mem_of_isStrictTotalOrderingOn {α x y : Class}
    (hα : IsStrictTotalOrderingOn (membershipRelationOn α) α) (hx : x ∈ α) (hy : y ∈ α) :
    x ∈ y ∨ x = y ∨ y ∈ x := by
  by_cases heq : x = y
  · exact Or.inr (Or.inl heq)
  · rcases hα.2 hx hy heq with h | h
    · exact Or.inl ((mem_membershipRelationOn_iff' α hx hy).mp h)
    · exact Or.inr (Or.inr ((mem_membershipRelationOn_iff' α hy hx).mp h))

theorem isWellFoundedOn_membershipRelationOn_of_subset {α β : Class} (hβ : β ⊆ α)
    (hαWF : IsWellFoundedOn (membershipRelationOn α) α) :
    IsWellFoundedOn (membershipRelationOn β) β := by
  rcases hαWF with ⟨_, hmin⟩
  refine ⟨isRelationFrom_membershipRelationOn β, ?_⟩
  intro Z hZβ hne
  have hZα : Z ⊆ α := fun z hz => hβ z (hZβ z hz)
  obtain ⟨x, hxZ, hminα⟩ := hmin hZα hne
  refine ⟨x, hxZ, fun w hw => ?_⟩
  rcases hminα hw with h | h
  · left
    exact (mem_membershipRelationOn_iff' β (hZβ x hxZ) (hZβ w hw)).mpr
      ((mem_membershipRelationOn_iff' α (hβ x (hZβ x hxZ)) (hβ w (hZβ w hw))).mp h)
  · right
    exact h

theorem isStrictOrderingOn_membershipRelationOn_of_subset {α β : Class} (hβ : β ⊆ α)
    (hαStrict : IsStrictOrderingOn (membershipRelationOn α) α) :
    IsStrictOrderingOn (membershipRelationOn β) β := by
  rcases hαStrict with ⟨_, hasymmα, htransα⟩
  refine ⟨isRelationFrom_membershipRelationOn β, ?_, ?_⟩
  · intro x y hxβ hyβ _ _
    intro hxyβ hyxβ
    have hxα : x ∈ α := hβ x hxβ
    have hyα : y ∈ α := hβ y hyβ
    have hxyα := (mem_membershipRelationOn_iff' α hxα hyα).mpr
      ((mem_membershipRelationOn_iff' β hxβ hyβ).mp hxyβ)
    have hyxα := (mem_membershipRelationOn_iff' α hyα hxα).mpr
      ((mem_membershipRelationOn_iff' β hyβ hxβ).mp hyxβ)
    exact hasymmα hxα hyα hxyα hyxα
  · intro x y z hx hy hz hxy hyz
    have hxβ := mem_left_of_pair_mem_membershipRelationOn hx hy hxy
    have hyβ := mem_right_of_pair_mem_membershipRelationOn hx hy hxy
    have hzβ := mem_right_of_pair_mem_membershipRelationOn hy hz hyz
    have hxα := hβ x hxβ
    have hyα := hβ y hyβ
    have hzα := hβ z hzβ
    have hxyα := (mem_membershipRelationOn_iff' α hxα hyα).mpr
      ((mem_membershipRelationOn_iff' β hxβ hyβ).mp hxy)
    have hyzα := (mem_membershipRelationOn_iff' α hyα hzα).mpr
      ((mem_membershipRelationOn_iff' β hyβ hzβ).mp hyz)
    have hxzα := htransα hx hy hz hxyα hyzα
    exact (mem_membershipRelationOn_iff' β hxβ hzβ).mpr
      ((mem_membershipRelationOn_iff' α hxα hzα).mp hxzα)

theorem isStrictTotalOrderingOn_membershipRelationOn_of_subset {α β : Class} (hβ : β ⊆ α)
    (hαTotal : IsStrictTotalOrderingOn (membershipRelationOn α) α) :
    IsStrictTotalOrderingOn (membershipRelationOn β) β := by
  refine ⟨isStrictOrderingOn_membershipRelationOn_of_subset hβ hαTotal.1, ?_⟩
  intro x y hxβ hyβ heq
  have hxα : x ∈ α := hβ x hxβ
  have hyα : y ∈ α := hβ y hyβ
  rcases hαTotal.2 hxα hyα heq with h | h
  · left
    exact (mem_membershipRelationOn_iff' β hxβ hyβ).mpr
      ((mem_membershipRelationOn_iff' α hxα hyα).mp h)
  · right
    exact (mem_membershipRelationOn_iff' β hyβ hxβ).mpr
      ((mem_membershipRelationOn_iff' α hyα hxα).mp h)

theorem isWellOrderedByMembershipOn_of_subset {α β : Class} (hβ : β ⊆ α)
    (hαWO : IsWellOrderedByMembershipOn α) :
    IsWellOrderedByMembershipOn β := by
  rcases hαWO with ⟨hαStrict, hαTotal, hαWF⟩
  refine ⟨isStrictOrderingOn_membershipRelationOn_of_subset hβ hαStrict,
    isStrictTotalOrderingOn_membershipRelationOn_of_subset hβ hαTotal,
    isWellFoundedOn_membershipRelationOn_of_subset hβ hαWF⟩

theorem not_mem_of_mem_isOrdinal {α β : Class} (hα : IsOrdinal α) (hβ : β ∈ α) :
    α ∉ β :=
  fun hαβ =>
    not_mem_self_of_isOrdinal hα (hα.2.1 β hβ α hαβ)

theorem mem_trans_of_isOrdinal {α x y z : Class} (hα : IsOrdinal α) (hxα : x ∈ α) (hyα : y ∈ α)
    (hzα : z ∈ α) (hxy : x ∈ y) (hyz : y ∈ z) : x ∈ z :=
  (mem_membershipRelationOn_iff' α hxα hzα).mp <|
    hα.2.2.1.2.2 (mem_implies_isElement x α hxα) (mem_implies_isElement y α hyα)
      (mem_implies_isElement z α hzα)
      ((mem_membershipRelationOn_iff' α hxα hyα).mpr hxy)
      ((mem_membershipRelationOn_iff' α hyα hzα).mpr hyz)

theorem succMk_isTransitiveClass_of_isOrdinal {m : Class} (hm : IsOrdinal m) :
    IsTransitiveClass (succMk m hm.1) := by
  intro y hy z hz
  rcases (mem_succMk_iff m y hm.1).mp hy with hy_m | hy_eq
  · have hz_m : z ∈ m := hm.2.1 y hy_m z hz
    exact (mem_succMk_iff m z hm.1).mpr (Or.inl hz_m)
  · exact (mem_succMk_iff m z hm.1).mpr (Or.inl (hy_eq ▸ hz))

private theorem succMk_mem_succMk_self {m : Class} (hmel : IsElement m) :
    m ∈ succMk m hmel :=
  (mem_succMk_iff m m hmel).mpr (Or.inr rfl)

private theorem mem_succMk_imp_mem_or_eq {m x : Class} (hmel : IsElement m) (hx : x ∈ succMk m hmel) :
    x ∈ m ∨ x = m :=
  (mem_succMk_iff m x hmel).mp hx

theorem succMk_isStrictOrderingOn_of_isOrdinal {m : Class} (hm : IsOrdinal m) :
    IsStrictOrderingOn (membershipRelationOn (succMk m hm.1)) (succMk m hm.1) := by
  let s := succMk m hm.1
  let hmStrict := hm.2.2.1
  refine ⟨isRelationFrom_membershipRelationOn s, ?_, ?_⟩
  · intro x y hxs hys _ _
    intro hxy hyx
    rcases mem_succMk_imp_mem_or_eq hm.1 hxs with hx_m | hx_eq
    · rcases mem_succMk_imp_mem_or_eq hm.1 hys with hy_m | hy_eq
      · have hxy_m := (mem_membershipRelationOn_iff' m hx_m hy_m).mpr
          ((mem_membershipRelationOn_iff' s hxs hys).mp hxy)
        have hyx_m := (mem_membershipRelationOn_iff' m hy_m hx_m).mpr
          ((mem_membershipRelationOn_iff' s hys hxs).mp hyx)
        exact hmStrict.2.1 hx_m hy_m hxy_m hyx_m
      · have hx_m : x ∈ m := hy_eq ▸ (mem_membershipRelationOn_iff' s hxs hys).mp hxy
        have hmx : m ∈ x := hy_eq ▸ (mem_membershipRelationOn_iff' s hys hxs).mp hyx
        have hmm : m ∈ m := subset_of_mem_isTransitiveClass hx_m hm.2.1 m hmx
        exact not_mem_self_of_isOrdinal hm hmm
    · rcases mem_succMk_imp_mem_or_eq hm.1 hys with hy_m | hy_eq
      · have hmx : m ∈ y := hx_eq ▸ (mem_membershipRelationOn_iff' s hxs hys).mp hxy
        have hmm := subset_of_mem_isTransitiveClass hy_m hm.2.1 m hmx
        exact not_mem_self_of_isOrdinal hm hmm
      · have hxy_mem := (mem_membershipRelationOn_iff' s hxs hys).mp hxy
        subst hx_eq hy_eq
        exact not_mem_self_of_isOrdinal hm hxy_mem
  · intro x y z hxs hys hzs hxy hyz
    have hxs_mem := mem_left_of_pair_mem_membershipRelationOn hxs hys hxy
    have hys_mem := mem_right_of_pair_mem_membershipRelationOn hxs hys hxy
    have hzs_mem := mem_right_of_pair_mem_membershipRelationOn hys hzs hyz
    have hxy_mem := (mem_membershipRelationOn_iff' s hxs_mem hys_mem).mp hxy
    have hyz_mem := (mem_membershipRelationOn_iff' s hys_mem hzs_mem).mp hyz
    rcases mem_succMk_imp_mem_or_eq hm.1 hxs_mem with hx_m | hx_eq
    · rcases mem_succMk_imp_mem_or_eq hm.1 hys_mem with hy_m | hy_eq
      · rcases mem_succMk_imp_mem_or_eq hm.1 hzs_mem with hz_m | hz_eq
        · have hxy_m := (mem_membershipRelationOn_iff' m hx_m hy_m).mpr hxy_mem
          have hyz_m := (mem_membershipRelationOn_iff' m hy_m hz_m).mpr hyz_mem
          have hxz_m := hmStrict.2.2 (mem_implies_isElement x m hx_m) (mem_implies_isElement y m hy_m)
              (mem_implies_isElement z m hz_m) hxy_m hyz_m
          exact (mem_membershipRelationOn_iff' s hxs_mem hzs_mem).mpr
            ((mem_membershipRelationOn_iff' m hx_m hz_m).mp hxz_m)
        · have hxz_mem := hm.2.1 y hy_m x hxy_mem
          exact (mem_membershipRelationOn_iff' s hxs_mem hzs_mem).mpr (hz_eq ▸ hxz_mem)
      · have hyz_mem' : m ∈ z := hy_eq ▸ hyz_mem
        rcases mem_succMk_imp_mem_or_eq hm.1 hzs_mem with hz_m | hz_eq
        · exact absurd (hm.2.1 z hz_m m hyz_mem') (not_mem_self_of_isOrdinal hm)
        · subst hz_eq
          exact absurd hyz_mem' (not_mem_self_of_isOrdinal hm)
    · rcases mem_succMk_imp_mem_or_eq hm.1 hys_mem with hy_m | hy_eq
      · exact absurd (hm.2.1 y hy_m m (hx_eq ▸ hxy_mem)) (not_mem_self_of_isOrdinal hm)
      · subst hy_eq
        exact absurd (hx_eq ▸ hxy_mem) (not_mem_self_of_isOrdinal hm)

theorem succMk_isStrictTotalOrderingOn_of_isOrdinal {m : Class} (hm : IsOrdinal m) :
    IsStrictTotalOrderingOn (membershipRelationOn (succMk m hm.1)) (succMk m hm.1) := by
  let s := succMk m hm.1
  let hmTotal := hm.2.2.2.1
  refine ⟨succMk_isStrictOrderingOn_of_isOrdinal hm, ?_⟩
  intro x y hxs hys heq
  rcases mem_succMk_imp_mem_or_eq hm.1 hxs with hx_m | hx_eq
  · rcases mem_succMk_imp_mem_or_eq hm.1 hys with hy_m | hy_eq
    · rcases hmTotal.2 hx_m hy_m heq with h | h
      · left
        exact (mem_membershipRelationOn_iff' s hxs hys).mpr
          ((mem_membershipRelationOn_iff' m hx_m hy_m).mp h)
      · right
        exact (mem_membershipRelationOn_iff' s hys hxs).mpr
          ((mem_membershipRelationOn_iff' m hy_m hx_m).mp h)
    · left
      have hx_m : x ∈ m := by
        rcases mem_succMk_imp_mem_or_eq hm.1 hxs with h | h
        · exact h
        · exact absurd h (fun heq' => heq (heq'.trans hy_eq.symm))
      exact (mem_membershipRelationOn_iff' s hxs hys).mpr (hy_eq ▸ hx_m)
  · rcases mem_succMk_imp_mem_or_eq hm.1 hys with hy_m | hy_eq
    · right
      exact (mem_membershipRelationOn_iff' s hys hxs).mpr (hx_eq ▸ hy_m)
    · rcases mem_succMk_imp_mem_or_eq hm.1 hxs with hx_m | hx_eq
      · left
        exact (mem_membershipRelationOn_iff' s hxs hys).mpr (hy_eq ▸ hx_m)
      · exfalso
        exact heq (hx_eq.trans hy_eq.symm)

theorem succMk_isWellFoundedOn_of_isOrdinal {m : Class} (hm : IsOrdinal m) :
    IsWellFoundedOn (membershipRelationOn (succMk m hm.1)) (succMk m hm.1) := by
  let s := succMk m hm.1
  let hmWF := hm.2.2.2.2
  let hse : IsElement s := isElement_succMk m hm.1
  refine ⟨isRelationFrom_membershipRelationOn s, ?_⟩
  intro Y hYS hne
  by_cases hmY : m ∈ Y
  · by_cases hYm : ∃ y, y ∈ Y ∧ y ∈ m
    · obtain ⟨y, hyY, hy_m⟩ := hYm
      let hYe : IsElement Y := subset_of_element hse hYS
      have hY_m : binaryIntersection Y m ⊆ m := fun z hz =>
        (mem_binaryIntersection_iff Y m z hYe hm.1).mp hz |>.2
      have hne_m : ∃ z, z ∈ binaryIntersection Y m :=
        ⟨y, (mem_binaryIntersection_iff Y m y hYe hm.1).mpr ⟨hyY, hy_m⟩⟩
      obtain ⟨x, hx_int, hmin_m⟩ := hmWF.2 hY_m hne_m
      have hxY : x ∈ Y := (mem_binaryIntersection_iff Y m x hYe hm.1).mp hx_int |>.1
      refine ⟨x, hxY, fun w hw => ?_⟩
      by_cases heq : w = m
      · cases heq
        left
        have hm_s : m ∈ s := hYS m hmY
        exact (mem_membershipRelationOn_iff' s (hYS x hxY) hm_s).mpr
          ((mem_binaryIntersection_iff Y m x hYe hm.1).mp hx_int |>.2)
      · have hw' : w ∈ succMk m hm.1 := hYS w hw
        have hw_m : w ∈ m := by
          rcases mem_succMk_imp_mem_or_eq hm.1 hw' with hw_m | hw_eq
          · exact hw_m
          · subst hw_eq
            exact absurd rfl heq
        have hw_int : w ∈ binaryIntersection Y m :=
          (mem_binaryIntersection_iff Y m w hYe hm.1).mpr ⟨hw, hw_m⟩
        rcases hmin_m hw_int with h | h
        · left
          exact (mem_membershipRelationOn_iff' s (hYS x hxY) hw').mpr
            ((mem_membershipRelationOn_iff' m
              ((mem_binaryIntersection_iff Y m x hYe hm.1).mp hx_int |>.2)
              hw_m).mp h)
        · right
          exact h
    · refine ⟨m, hmY, fun z hz => ?_⟩
      have hz' : z ∈ succMk m hm.1 := hYS z hz
      rcases mem_succMk_imp_mem_or_eq hm.1 hz' with hz_m | hz_eq
      · exact absurd hz_m (fun hy_m => hYm ⟨z, hz, hy_m⟩)
      · right
        exact hz_eq.symm
  · have hY_m : Y ⊆ m := fun y hy =>
      (mem_succMk_iff m y hm.1).mp (hYS y hy) |>.resolve_right fun heq => absurd (heq ▸ hy) hmY
    obtain ⟨x, hxY, hmin_m⟩ := hmWF.2 hY_m hne
    refine ⟨x, hxY, fun w hw => ?_⟩
    rcases hmin_m hw with h | h
    · left
      have hxs_mem := hYS x hxY
      have hws_mem := hYS w hw
      exact (mem_membershipRelationOn_iff' s hxs_mem hws_mem).mpr
        ((mem_membershipRelationOn_iff' m (hY_m x hxY) (hY_m w hw)).mp h)
    · right
      exact h

theorem emptyClass_isOrdinal : IsOrdinal ∅ := by
  refine ⟨isElement_emptyClass, ?_, ?_⟩
  · intro x hx
    exact absurd hx (not_mem_emptyClass x)
  · refine ⟨?_, ?_, ?_⟩
    · refine ⟨isRelationFrom_membershipRelationOn ∅, ?_, ?_⟩
      · intro x y hxX hyX _ _
        intro hxy hyx
        exact absurd hxX (not_mem_emptyClass x)
      · intro x y z hx hy hz hxy hyz
        exact absurd (mem_left_of_pair_mem_membershipRelationOn hx hy hxy) (not_mem_emptyClass x)
    · refine ⟨?_, ?_⟩
      · refine ⟨isRelationFrom_membershipRelationOn ∅, ?_, ?_⟩
        · intro x y hxX hyX _ _
          intro hxy hyx
          exact absurd hxX (not_mem_emptyClass x)
        · intro x y z hx hy hz hxy hyz
          exact absurd (mem_left_of_pair_mem_membershipRelationOn hx hy hxy) (not_mem_emptyClass x)
      · intro x y hxX hyX hne
        exact absurd hxX (not_mem_emptyClass x)
    · refine ⟨isRelationFrom_membershipRelationOn ∅, ?_⟩
      intro Y hY hne
      obtain ⟨y, hy⟩ := hne
      exact absurd (hY y hy) (not_mem_emptyClass y)

theorem succMk_isOrdinal_of_isOrdinal {m : Class} (hm : IsOrdinal m) :
    IsOrdinal (succMk m hm.1) :=
  ⟨isElement_succMk m hm.1, succMk_isTransitiveClass_of_isOrdinal hm,
    ⟨succMk_isStrictOrderingOn_of_isOrdinal hm, succMk_isStrictTotalOrderingOn_of_isOrdinal hm,
      succMk_isWellFoundedOn_of_isOrdinal hm⟩⟩

end MkLib
