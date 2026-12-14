/-
  mklib:link node=wiki-nodes/set-theory/inverse-of-an-injective-function.md

  The statement, the plan of the proof, and the narrative were supplied by the author
  on 2026-12-11.
-/

import MkLib.SetTheory.Axioms.Extensionality
import MkLib.SetTheory.Definitions.Functions.FunctionFrom
import MkLib.SetTheory.Definitions.Functions.Injective
import MkLib.SetTheory.Definitions.PairsAndProducts.CartesianProduct
import MkLib.SetTheory.Definitions.Relations.RelationDomain
import MkLib.SetTheory.Definitions.Relations.RelationInverse
import MkLib.SetTheory.Theorems.RelationInverseCharacterization
import MkLib.SetTheory.Definitions.Relations.RelationRange
import MkLib.SetTheory.Theorems.OrderedPairCharacterization

namespace MkLib

/-- The inverse lies in `Y × X`, because `f` lies in `X × Y`. -/
theorem isRelationFrom_relationInverse_of_injective {f X Y : Class}
    (hf : IsFunctionFrom f X Y) (_hinj : IsInjective f) :
    IsRelationFrom (relationInverse f X Y hf.toRelationFrom) Y X := by
  intro p hp
  obtain ⟨x, y, hx, hy, rfl, hxy⟩ :=
    (mem_relationInverse_iff' f X Y hf.toRelationFrom p).mp hp
  obtain ⟨x', y', hx', hy', heq, hxX, hyY⟩ :=
    (mem_cartesianProduct_iff' X Y (orderedPair x y hx hy)).mp (hf.toRelationFrom hxy)
  obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hx hy hx' hy').mp heq
  exact (mem_cartesianProduct_iff' Y X _).mpr ⟨y, x, hy, hx, rfl, hyY, hxX⟩

/-- The inverse is a relation. -/
theorem isRelation_relationInverse_of_injective {f X Y : Class}
    (hf : IsFunctionFrom f X Y) (hinj : IsInjective f) :
    IsRelation (relationInverse f X Y hf.toRelationFrom) :=
  ⟨Y, X, isRelationFrom_relationInverse_of_injective hf hinj⟩

/-- `dom(f⁻¹) = ran(f)`. -/
theorem relationDomain_relationInverse_eq_relationRange {f X Y : Class}
    (hf : IsFunctionFrom f X Y) (hinj : IsInjective f) :
    relationDomain (relationInverse f X Y hf.toRelationFrom)
        (isRelation (relationInverse f X Y hf.toRelationFrom) Y X (isRelationFrom_relationInverse_of_injective hf hinj)) =
      relationRange f (isRelation f X Y hf.toRelationFrom) := by
  apply extensionality
  intro y
  constructor
  · intro hydom
    rcases (mem_relationDomain_iff' (relationInverse f X Y hf.toRelationFrom)
        (isRelation (relationInverse f X Y hf.toRelationFrom) Y X (isRelationFrom_relationInverse_of_injective hf hinj)) y).mp hydom
      with ⟨x, hy, hx, hinv⟩
    exact (mem_relationRange_iff' f (isRelation f X Y hf.toRelationFrom) y).mpr
      ⟨x, hx, hy, (mem_relationInverse_iff'' f X Y hf.toRelationFrom hy hx).mp hinv⟩
  · intro hyran
    rcases (mem_relationRange_iff' f (isRelation f X Y hf.toRelationFrom) y).mp hyran
      with ⟨x, hx, hy, hxy⟩
    exact (mem_relationDomain_iff' (relationInverse f X Y hf.toRelationFrom)
        (isRelation (relationInverse f X Y hf.toRelationFrom) Y X (isRelationFrom_relationInverse_of_injective hf hinj)) y).mpr
      ⟨x, hy, hx, (mem_relationInverse_iff'' f X Y hf.toRelationFrom hy hx).mpr hxy⟩

/-- `dom(f) = ran(f⁻¹)`. -/
theorem relationRange_relationInverse_eq_relationDomain {f X Y : Class}
    (hf : IsFunctionFrom f X Y) (hinj : IsInjective f) :
    relationRange (relationInverse f X Y hf.toRelationFrom)
        (isRelation (relationInverse f X Y hf.toRelationFrom) Y X (isRelationFrom_relationInverse_of_injective hf hinj)) =
      relationDomain f (isRelation f X Y hf.toRelationFrom) := by
  apply extensionality
  intro x
  constructor
  · intro hxran
    rcases (mem_relationRange_iff' (relationInverse f X Y hf.toRelationFrom)
        (isRelation (relationInverse f X Y hf.toRelationFrom) Y X (isRelationFrom_relationInverse_of_injective hf hinj)) x).mp hxran
      with ⟨y, hy, hx, hinv⟩
    exact (mem_relationDomain_iff' f (isRelation f X Y hf.toRelationFrom) x).mpr
      ⟨y, hx, hy, (mem_relationInverse_iff'' f X Y hf.toRelationFrom hy hx).mp hinv⟩
  · intro hxdom
    rcases (mem_relationDomain_iff' f (isRelation f X Y hf.toRelationFrom) x).mp hxdom
      with ⟨y, hx, hy, hxy⟩
    exact (mem_relationRange_iff' (relationInverse f X Y hf.toRelationFrom)
        (isRelation (relationInverse f X Y hf.toRelationFrom) Y X (isRelationFrom_relationInverse_of_injective hf hinj)) x).mpr
      ⟨y, hy, hx, (mem_relationInverse_iff'' f X Y hf.toRelationFrom hy hx).mpr hxy⟩

/-- The inverse is single-valued because `f` is injective. -/
theorem isFunction_relationInverse_of_injective {f X Y : Class}
    (hf : IsFunctionFrom f X Y) (hinj : IsInjective f) :
    IsFunction (relationInverse f X Y hf.toRelationFrom) := by
  refine ⟨isRelation (relationInverse f X Y hf.toRelationFrom) Y X (isRelationFrom_relationInverse_of_injective hf hinj), ?_⟩
  intro x y y' hx hy hy' hxy hxy'
  have h1 : orderedPair y x hy hx ∈ f :=
    (mem_relationInverse_iff'' f X Y hf.toRelationFrom hx hy).mp hxy
  have h2 : orderedPair y' x hy' hx ∈ f :=
    (mem_relationInverse_iff'' f X Y hf.toRelationFrom hx hy').mp hxy'
  exact IsInjective.eq_of_mem hinj hy hy' hx h1 h2

/-- The inverse is injective because `f` is single-valued, compared on pairs. -/
theorem isInjective_relationInverse_of_injective {f X Y : Class}
    (hf : IsFunctionFrom f X Y) (hinj : IsInjective f) :
    IsInjective (relationInverse f X Y hf.toRelationFrom) := by
  have hfun : IsFunction (relationInverse f X Y hf.toRelationFrom) :=
    isFunction_relationInverse_of_injective hf hinj
  refine ⟨hfun, ?_⟩
  intro _ y y' hy hy' hydom hy'dom hval
  obtain ⟨hx, hyx⟩ :=
    mem_functionValue_iff (relationInverse f X Y hf.toRelationFrom) hfun.1 y hy hfun hydom
  obtain ⟨hx', hyx'⟩ :=
    mem_functionValue_iff (relationInverse f X Y hf.toRelationFrom) hfun.1 y' hy' hfun hy'dom
  have hyx'' :
      orderedPair y'
          (functionValue (relationInverse f X Y hf.toRelationFrom) hfun.1 y hy hfun hydom)
          hy' hx ∈
        relationInverse f X Y hf.toRelationFrom :=
    orderedPair_mem_right hy' hx' hx hval.symm hyx'
  have hfy :
      orderedPair
          (functionValue (relationInverse f X Y hf.toRelationFrom) hfun.1 y hy hfun hydom)
          y hx hy ∈ f :=
    (mem_relationInverse_iff'' f X Y hf.toRelationFrom hy hx).mp hyx
  have hfy' :
      orderedPair
          (functionValue (relationInverse f X Y hf.toRelationFrom) hfun.1 y hy hfun hydom)
          y' hx hy' ∈ f :=
    (mem_relationInverse_iff'' f X Y hf.toRelationFrom hy' hx).mp hyx''
  exact hf.isFunction.2 hx hy hy' hfy hfy'

/--
  The inverse is a function between `ran(f)` and `X` whose domain is `ran(f)`. Later modules apply this packaging.
  It follows from the claims of the note and is not a further item of the statement.
-/
theorem isFunctionFrom_relationInverse_of_injective {f X Y : Class}
    (hf : IsFunctionFrom f X Y) (hinj : IsInjective f) :
    IsFunctionFrom (relationInverse f X Y hf.toRelationFrom)
      (relationRange f (isRelation f X Y hf.toRelationFrom)) X := by
  have hFromYX : IsRelationFrom (relationInverse f X Y hf.toRelationFrom) Y X :=
    isRelationFrom_relationInverse_of_injective hf hinj
  have hFun : IsFunction (relationInverse f X Y hf.toRelationFrom) :=
    isFunction_relationInverse_of_injective hf hinj
  have hDom : relationDomain (relationInverse f X Y hf.toRelationFrom)
        (isRelation (relationInverse f X Y hf.toRelationFrom) Y X hFromYX) =
      relationRange f (isRelation f X Y hf.toRelationFrom) :=
    relationDomain_relationInverse_eq_relationRange hf hinj
  have hInvFrom : IsRelationFrom (relationInverse f X Y hf.toRelationFrom)
      (relationRange f (isRelation f X Y hf.toRelationFrom)) X := by
    intro p hp
    obtain ⟨x, y, hx, hy, rfl, hxy⟩ :=
      (mem_relationInverse_iff' f X Y hf.toRelationFrom p).mp hp
    have hyRan : y ∈ relationRange f (isRelation f X Y hf.toRelationFrom) :=
      (mem_relationRange_iff' f (isRelation f X Y hf.toRelationFrom) y).mpr ⟨x, hx, hy, hxy⟩
    obtain ⟨x', y', hx', hy', heq, hxX, _hyY⟩ :=
      (mem_cartesianProduct_iff' X Y (orderedPair x y hx hy)).mp (hf.toRelationFrom hxy)
    obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hx hy hx' hy').mp heq
    exact (mem_cartesianProduct_iff' (relationRange f (isRelation f X Y hf.toRelationFrom)) X _).mpr
      ⟨y, x, hy, hx, rfl, hyRan, hxX⟩
  refine ⟨hInvFrom, hFun, ?_⟩
  apply extensionality
  intro z
  constructor
  · intro hz
    have hz' : z ∈ relationDomain (relationInverse f X Y hf.toRelationFrom)
        (isRelation (relationInverse f X Y hf.toRelationFrom) Y X hFromYX) := by
      rcases (mem_relationDomain_iff' (relationInverse f X Y hf.toRelationFrom)
          ⟨relationRange f (isRelation f X Y hf.toRelationFrom), X, hInvFrom⟩ z).mp hz
        with ⟨x, hzEl, hx, hinv⟩
      exact (mem_relationDomain_iff' (relationInverse f X Y hf.toRelationFrom)
          (isRelation (relationInverse f X Y hf.toRelationFrom) Y X hFromYX) z).mpr ⟨x, hzEl, hx, hinv⟩
    rw [hDom] at hz'
    exact hz'
  · intro hz
    have hz' : z ∈ relationDomain (relationInverse f X Y hf.toRelationFrom)
        (isRelation (relationInverse f X Y hf.toRelationFrom) Y X hFromYX) := by
      rw [hDom]
      exact hz
    rcases (mem_relationDomain_iff' (relationInverse f X Y hf.toRelationFrom)
        (isRelation (relationInverse f X Y hf.toRelationFrom) Y X hFromYX) z).mp hz' with ⟨x, hzEl, hx, hinv⟩
    exact (mem_relationDomain_iff' (relationInverse f X Y hf.toRelationFrom)
        ⟨relationRange f (isRelation f X Y hf.toRelationFrom), X, hInvFrom⟩ z).mpr
      ⟨x, hzEl, hx, hinv⟩

end MkLib
