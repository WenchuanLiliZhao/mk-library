/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/soH3xM9X-8yA2DAqieTKj
  Via `theorem: three-clause transfinite recursion` with
  * base `c := x`
  * successor step `h := g`
  * limit combiner `f(y) := ⋃ y` as `classUnionStep : V → V`
  * `transfiniteIterateFn g x … := threeClauseRecUnion x g classUnionStep …`
  * `transfiniteIterate g x … α := threeClauseRecVal x g classUnionStep … α`

  Coverage failed. The body states that F of a limit ordinal is the union of F of earlier
  ordinals. transfiniteIterate_limit states the class-union of the range of the iterate
  restricted to the initial segment. The coverage review is stale: the statement changed since
  the review.
-/

import MkLib.SetTheory.Definitions.Classes.ClassUnion
import MkLib.SetTheory.Definitions.Classes.EmptyClass
import MkLib.SetTheory.Definitions.Functions.Function
import MkLib.SetTheory.Definitions.Functions.FunctionFrom
import MkLib.SetTheory.Definitions.Functions.FunctionFromInto
import MkLib.SetTheory.Definitions.Functions.FunctionValue
import MkLib.SetTheory.Definitions.Orderings.InitialSegment
import MkLib.SetTheory.Definitions.PairsAndProducts.CartesianProduct
import MkLib.SetTheory.Definitions.PairsAndProducts.MemRelPair
import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Definitions.Relations.MembershipRelationOn
import MkLib.SetTheory.Definitions.Relations.RelationDomain
import MkLib.SetTheory.Definitions.Relations.RelationRange
import MkLib.SetTheory.Definitions.Classes.UniversalClass
import MkLib.MemImpliesIsElement
import MkLib.SetTheory.Axioms.Extensionality
import MkLib.SetTheory.Axioms.SchemaOfClassComprehension
import MkLib.SetTheory.Axioms.Union
import MkLib.SetTheory.Definitions.Ordinals.OrdinalNumber
import MkLib.SetTheory.Definitions.Ordinals.SuccessorAndLimitOrdinal
import MkLib.SetTheory.Definitions.Recursion.SuccessorFunction
import MkLib.SetTheory.Theorems.OrderedPairCharacterization
import MkLib.SetTheory.Theorems.OrderedPairIsElement
import MkLib.SetTheory.Theorems.DedekindInfiniteIffCountableEmbedding
import MkLib.SetTheory.Theorems.ThreeClauseTransfiniteRecursion
import MkLib.SetTheory.Theorems.UnionFormTransfiniteRecursion

namespace MkLib

open Classical

/-! ### Limit combiner $y \mapsto \bigcup y$ as a total class function `V → V` -/

def classUnionStepFormula (v : Fin 1 → Class) : Prop :=
  ∃ x, ∃ (hx : IsElement x),
    ∃ (hs : IsElement (classUnion x)),
      v 0 = orderedPair x (classUnion x) hx hs

theorem classUnionStepFormula_iff (q : Class) :
    classUnionStepFormula (Fin.cases q Fin.elim0) ↔
      ∃ x, ∃ (hx : IsElement x),
        ∃ (hs : IsElement (classUnion x)),
          q = orderedPair x (classUnion x) hx hs := by
  simp [classUnionStepFormula]

/-- Graph of $x \mapsto \bigcup x$ on the universe. -/
noncomputable def classUnionStep : Class :=
  Classical.choose (schemaOfClassComprehension (n := 0) classUnionStepFormula Fin.elim0)

theorem mem_classUnionStep_iff (q : Class) :
    q ∈ classUnionStep ↔ classUnionStepFormula (Fin.cases q Fin.elim0) ∧ IsElement q :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0) classUnionStepFormula Fin.elim0) q

theorem mem_classUnionStep_iff' (q : Class) :
    q ∈ classUnionStep ↔
      ∃ x, ∃ (hx : IsElement x),
        ∃ (hs : IsElement (classUnion x)),
          q = orderedPair x (classUnion x) hx hs ∧ IsElement q := by
  rw [mem_classUnionStep_iff, classUnionStepFormula_iff]
  constructor
  · rintro ⟨⟨x, hx, hs, heq⟩, hq⟩
    exact ⟨x, hx, hs, heq, hq⟩
  · rintro ⟨x, hx, hs, heq, hq⟩
    exact ⟨⟨x, hx, hs, heq⟩, hq⟩

theorem isFunctionFrom_classUnionStep :
    IsFunctionFrom classUnionStep universeClass universeClass := by
  constructor
  · intro q hq
    rcases (mem_classUnionStep_iff' q).mp hq with ⟨x, hx, hs, heq, _⟩
    subst heq
    rw [mem_cartesianProduct_iff']
    refine ⟨x, classUnion x, hx, hs, rfl, ?_, ?_⟩
    · exact (mem_universeClass_iff_isElement x).2 hx
    · exact (mem_universeClass_iff_isElement (classUnion x)).2 hs
  · intro x y y' hx hy hy' hxy hxy'
    rcases (mem_classUnionStep_iff' (orderedPair x y hx hy)).mp hxy with
      ⟨x₁, hx₁, hs₁, heqy, _⟩
    rcases (mem_classUnionStep_iff' (orderedPair x y' hx hy')).mp hxy' with
      ⟨x₂, hx₂, hs₂, heqy', _⟩
    have ⟨hxeq₁, ey⟩ := orderedPair_eq_components hx hy hx₁ hs₁ heqy
    have ⟨hxeq₂, ey'⟩ := orderedPair_eq_components hx hy' hx₂ hs₂ heqy'
    rw [ey, ey']
    have hx₁₂ : x₁ = x₂ := hxeq₁.symm.trans hxeq₂
    subst hx₁₂
    rfl
  · apply extensionality
    intro x
    constructor
    · intro hxdom
      rcases (mem_relationDomain_iff' classUnionStep x).mp hxdom with ⟨y, hx, hy, hxy⟩
      rcases (mem_classUnionStep_iff' (orderedPair x y hx hy)).mp hxy with
        ⟨x', hx', hs, heq, _⟩
      have ⟨rfl, _⟩ := (orderedPair_eq_iff hx hy hx' hs).mp heq
      exact (mem_universeClass_iff_isElement x).2 hx'
    · intro hxU
      have hx : IsElement x := (mem_universeClass_iff_isElement x).1 hxU
      have hs := isElement_classUnion x hx
      have hmem :
          orderedPair x (classUnion x) hx hs ∈ classUnionStep := by
        refine (mem_classUnionStep_iff' _).mpr
          ⟨x, hx, hs, rfl, isElement_orderedPair x (classUnion x) hx hs⟩
      exact (mem_relationDomain_iff' classUnionStep x).mpr ⟨classUnion x, hx, hs, hmem⟩

theorem isFunctionFromInto_classUnionStep :
    IsFunctionFromInto classUnionStep universeClass universeClass :=
  isFunctionFromInto_of_isFunctionFrom isFunctionFrom_classUnionStep

theorem applyUniverseFn_classUnionStep (x : Class) (hx : x ∈ universeClass) :
    applyUniverseFn classUnionStep x isFunctionFromInto_classUnionStep hx =
      classUnion x := by
  have hxEl : IsElement x := (mem_universeClass_iff_isElement x).1 hx
  have hs := isElement_classUnion x hxEl
  have hyU : classUnion x ∈ universeClass :=
    (mem_universeClass_iff_isElement _).2 hs
  have hmem :
      memRelPair classUnionStep x (classUnion x) hxEl hs := by
    refine (mem_classUnionStep_iff' _).mpr
      ⟨x, hxEl, hs, rfl, isElement_orderedPair x (classUnion x) hxEl hs⟩
  exact applyUniverseFn_eq_of_mem classUnionStep x (classUnion x)
    isFunctionFromInto_classUnionStep hx hyU hmem

/-!
  Transfinite iteration via three-clause recursion
  (`definition: transfinite iteration of a class function`).
-/

/-- The iterate map $\alpha \mapsto g^\alpha(x)$ as a function $\ordinals \to \universe$. -/
noncomputable def transfiniteIterateFn (g x : Class)
    (hg : IsFunctionFromInto g universeClass universeClass)
    (hx : IsElement x) : Class :=
  threeClauseRecUnion x g classUnionStep hx hg isFunctionFromInto_classUnionStep

theorem transfiniteIterateFn_spec (g x : Class)
    (hg : IsFunctionFromInto g universeClass universeClass)
    (hx : IsElement x) :
    IsFunctionFrom (transfiniteIterateFn g x hg hx) ordinals universeClass ∧
      relationDomain (transfiniteIterateFn g x hg hx) = ordinals :=
  threeClauseRecUnion_spec x g classUnionStep hx hg isFunctionFromInto_classUnionStep

theorem isFunction_transfiniteIterateFn (g x : Class)
    (hg : IsFunctionFromInto g universeClass universeClass)
    (hx : IsElement x) :
    IsFunction (transfiniteIterateFn g x hg hx) :=
  (transfiniteIterateFn_spec g x hg hx).1.2

theorem mem_domain_transfiniteIterateFn (g x : Class)
    (hg : IsFunctionFromInto g universeClass universeClass)
    (hx : IsElement x) {α : Class} (hα : α ∈ ordinals) :
    α ∈ relationDomain (transfiniteIterateFn g x hg hx) :=
  (transfiniteIterateFn_spec g x hg hx).2.symm ▸ hα

/-- Value $g^\alpha(x)$ for $\alpha \in \ordinals$. -/
noncomputable def transfiniteIterate (g x : Class)
    (hg : IsFunctionFromInto g universeClass universeClass)
    (hx : IsElement x) (α : Class) (hα : α ∈ ordinals) : Class :=
  threeClauseRecVal x g classUnionStep hx hg isFunctionFromInto_classUnionStep α hα

theorem isElement_transfiniteIterate (g x : Class)
    (hg : IsFunctionFromInto g universeClass universeClass)
    (hx : IsElement x) (α : Class) (hα : α ∈ ordinals) :
    IsElement (transfiniteIterate g x hg hx α hα) :=
  isElement_threeClauseRecVal x g classUnionStep hx hg
    isFunctionFromInto_classUnionStep α hα

theorem mem_transfiniteIterateFn_level (g x : Class)
    (hg : IsFunctionFromInto g universeClass universeClass)
    (hx : IsElement x) (α : Class) (hα : α ∈ ordinals) :
    orderedPair α (transfiniteIterate g x hg hx α hα)
      (mem_implies_isElement α ordinals hα)
      (isElement_transfiniteIterate g x hg hx α hα) ∈
        transfiniteIterateFn g x hg hx :=
  (mem_functionValue_iff (transfiniteIterateFn g x hg hx) α
    (mem_implies_isElement α ordinals hα)
    (isFunction_transfiniteIterateFn g x hg hx)
    (mem_domain_transfiniteIterateFn g x hg hx hα)).2

/-! ### The three clauses for $g^\alpha(x)$ -/

theorem transfiniteIterate_zero (g x : Class)
    (hg : IsFunctionFromInto g universeClass universeClass)
    (hx : IsElement x) :
    transfiniteIterate g x hg hx (∅ : Class)
        ((mem_ordinals_iff' ∅).mpr emptyClass_isOrdinal) = x :=
  threeClause_zero x g classUnionStep hx hg isFunctionFromInto_classUnionStep

theorem transfiniteIterate_succ (g x : Class)
    (hg : IsFunctionFromInto g universeClass universeClass)
    (hx : IsElement x) (β : Class) (hβ : β ∈ ordinals) :
    transfiniteIterate g x hg hx
        (succMk β (mem_implies_isElement β ordinals hβ))
        ((mem_ordinals_iff' _).mpr
          (succMk_isOrdinal_of_isOrdinal ((mem_ordinals_iff' β).mp hβ))) =
      applyUniverseFn g (transfiniteIterate g x hg hx β hβ) hg
        ((mem_universeClass_iff_isElement _).mpr
          (isElement_transfiniteIterate g x hg hx β hβ)) :=
  threeClause_succ x g classUnionStep hx hg isFunctionFromInto_classUnionStep β hβ

theorem transfiniteIterate_limit (g x : Class)
    (hg : IsFunctionFromInto g universeClass universeClass)
    (hx : IsElement x) (ell : Class) (hLim : IsLimitOrdinal ell) :
    transfiniteIterate g x hg hx ell hLim.1 =
      classUnion
        (relationRange
          (relRestrict (transfiniteIterateFn g x hg hx)
            (initialSegment (membershipRelationOn ordinals) ordinals ell))) := by
  have h :=
    threeClause_limit x g classUnionStep hx hg isFunctionFromInto_classUnionStep ell hLim
  have hyU :
      relationRange
          (relRestrict (transfiniteIterateFn g x hg hx)
            (initialSegment (membershipRelationOn ordinals) ordinals ell)) ∈
        universeClass :=
    (mem_universeClass_iff_isElement _).mpr
      (isElement_relationRange_of_isElement
        (isElement_threeClauseRestrict x g classUnionStep hx hg
          isFunctionFromInto_classUnionStep ell hLim.1))
  exact h.trans (applyUniverseFn_classUnionStep _ hyU)

end MkLib
