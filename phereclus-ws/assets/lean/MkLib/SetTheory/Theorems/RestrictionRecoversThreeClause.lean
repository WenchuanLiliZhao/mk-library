/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/unDvYzI9YQHTkZ5VXFsof
  Packaging $(c,h,f)$ (resp. union-form $g$) into a total restriction step $G$, then
  applying `transfiniteRecursion`, recovers the three-clause and union-form schemas.

  Coverage failed. The specialization sentence claims the full union-form theorem, including
  uniqueness. restriction_recovers_union_form states totality of the packaged step and the three
  clauses for the constructed solution. The body states the case laws of the packaged step.
  Neither main declaration states those laws. The coverage review is stale: the statement
  changed since the review.
-/

import MkLib.SetTheory.Definitions.Functions.FunctionFromInto
import MkLib.SetTheory.Definitions.Classes.UniversalClass
import MkLib.SetTheory.Theorems.ThreeClauseTransfiniteRecursion
import MkLib.SetTheory.Theorems.TransfiniteRecursion
import MkLib.SetTheory.Theorems.UnionFormTransfiniteRecursion

namespace MkLib

/--
  Restriction-form recovers three-clause: the packaged step is total on $\universe$,
  the restriction-form solution equals `threeClauseRecUnion`, and that solution
  satisfies the three-clause equations.
-/
theorem restriction_recovers_three_clause (c h f : Class)
    (hc : IsElement c)
    (hh : IsFunctionFromInto h universeClass universeClass)
    (hf : IsFunctionFromInto f universeClass universeClass) :
    IsFunctionFromInto (threeClauseStepGraph c h f hc hh hf)
        universeClass universeClass ∧
      threeClauseRecUnion c h f hc hh hf =
        transfiniteRecUnion (threeClauseStepGraph c h f hc hh hf) ∧
      (IsFunctionFrom (threeClauseRecUnion c h f hc hh hf) ordinals universeClass ∧
        relationDomain (threeClauseRecUnion c h f hc hh hf) = ordinals ∧
        threeClauseRecVal c h f hc hh hf (∅ : Class)
            ((mem_ordinals_iff' ∅).mpr emptyClass_isOrdinal) = c ∧
        (∀ (β : Class) (hβ : β ∈ ordinals),
          threeClauseRecVal c h f hc hh hf
              (succMk β (mem_implies_isElement β ordinals hβ))
              ((mem_ordinals_iff' _).mpr
                (succMk_isOrdinal_of_isOrdinal ((mem_ordinals_iff' β).mp hβ))) =
            applyUniverseFn h (threeClauseRecVal c h f hc hh hf β hβ) hh
              ((mem_universeClass_iff_isElement _).mpr
                (isElement_threeClauseRecVal c h f hc hh hf β hβ))) ∧
        (∀ (ell : Class) (hLim : IsLimitOrdinal ell),
          threeClauseRecVal c h f hc hh hf ell hLim.1 =
            applyUniverseFn f
              (relationRange
                (relRestrict (threeClauseRecUnion c h f hc hh hf)
                  (initialSegment (membershipRelationOn ordinals) ordinals ell)))
              hf
              ((mem_universeClass_iff_isElement _).mpr
                (isElement_relationRange_of_isElement
                  (isElement_threeClauseRestrict c h f hc hh hf ell hLim.1))))) :=
  ⟨isFunctionFromInto_threeClauseStepGraph c h f hc hh hf, rfl,
    threeClauseTransfiniteRecursion c h f hc hh hf⟩

/--
  Restriction-form recovers union-form (the specialization $c=\emptyset$, $h=g$,
  $f=\bigcup$ of three-clause packaging): the packaged step is total, and the
  restriction-form solution satisfies the union-form clauses.
-/
theorem restriction_recovers_union_form (g : Class)
    (hg : IsFunctionFromInto g universeClass universeClass) :
    IsFunctionFromInto (unionFormStepGraph g hg) universeClass universeClass ∧
      unionFormRecUnion g hg = transfiniteRecUnion (unionFormStepGraph g hg) ∧
      (IsFunctionFrom (unionFormRecUnion g hg) ordinals universeClass ∧
        relationDomain (unionFormRecUnion g hg) = ordinals ∧
        unionFormRecVal g hg (∅ : Class)
            ((mem_ordinals_iff' ∅).mpr emptyClass_isOrdinal) = (∅ : Class) ∧
        (∀ (β : Class) (hβ : β ∈ ordinals),
          let hβEl := mem_implies_isElement β ordinals hβ
          let hsuccOrd : succMk β hβEl ∈ ordinals :=
            (mem_ordinals_iff' _).mpr
              (succMk_isOrdinal_of_isOrdinal ((mem_ordinals_iff' β).mp hβ))
          unionFormRecVal g hg (succMk β hβEl) hsuccOrd =
            applyUniverseFn g (unionFormRecVal g hg β hβ) hg
              ((mem_universeClass_iff_isElement _).mpr
                (isElement_unionFormRecVal g hg β hβ))) ∧
        (∀ (ell : Class) (hLim : IsLimitOrdinal ell),
          unionFormRecVal g hg ell hLim.1 =
            classUnion
              (relationRange
                (relRestrict (unionFormRecUnion g hg)
                  (initialSegment (membershipRelationOn ordinals) ordinals ell))))) :=
  ⟨isFunctionFromInto_unionFormStepGraph g hg, rfl,
    unionFormTransfiniteRecursion g hg⟩

end MkLib
