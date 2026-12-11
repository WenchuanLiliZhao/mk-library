/-
  mklib:link node=wiki-nodes/set-theory/inverse-of-an-injective-function.md
-/

import MkLib.SetTheory.Axioms.Extensionality
import MkLib.SetTheory.Definitions.Functions.Bijective
import MkLib.SetTheory.Definitions.PairsAndProducts.CartesianProduct
import MkLib.SetTheory.Definitions.Relations.RelationDomain
import MkLib.SetTheory.Definitions.Relations.RelationInverse
import MkLib.SetTheory.Definitions.Relations.RelationRange
import MkLib.SetTheory.Theorems.OrderedPairCharacterization

namespace MkLib

/--
  If `f` is a function from `X` to `Y` and `f` is injective, then `f⁻¹` is a function
  from `ran(f)` to `X`. Surjectivity is not needed for this: it only makes
  `ran(f) = Y`, so that `f⁻¹` is a function from `Y` to `X`.

  Matches: if $f : X \to Y$ and $f$ is injective, then $f^{-1} : \ran(f) \to X$
  in `the theory-node`.
-/
theorem isFunctionFrom_relationInverse_of_injective {f X Y : Class}
    (hf : IsFunctionFrom f X Y) (hinj : IsInjective f) :
    IsFunctionFrom (relationInverse f X Y hf.toRelationFrom)
      (relationRange f (isRelation f X Y hf.toRelationFrom)) X := by
  have hR : IsRelationFrom f X Y := hf.toRelationFrom
  have hRan : ∃ A B, IsRelationFrom f A B := isRelation f X Y hR
  -- mklib:note human 2026-12-11: the first step is cumbersome, and f ⊆ X × Y already yields an inverse contained in Y × X
  have hInvRel : IsRelationFrom (relationInverse f X Y hR) (relationRange f hRan) X := by
    intro p hp
    obtain ⟨x, y, hx, hy, rfl, hxy⟩ := (mem_relationInverse_iff' f X Y hR p).mp hp
    obtain ⟨x', y', hx', hy', heq, hxX, _hyY⟩ := (mem_cartesianProduct_iff' X Y _).mp (hf.1 hxy)
    obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hx hy hx' hy').mp heq
    have hyran : y ∈ relationRange f hRan :=
      (mem_relationRange_iff' f hRan y).mpr ⟨x, hx, hy, hxy⟩
    exact (mem_cartesianProduct_iff' (relationRange f hRan) X _).mpr
      ⟨y, x, hy, hx, rfl, hyran, hxX⟩
  refine ⟨hInvRel, ⟨isRelation _ _ _ hInvRel, ?_⟩, ?_⟩
  · intro a b b' ha hb hb' hmem hmem'
    have h1 : orderedPair b a hb ha ∈ f := (mem_relationInverse_iff'' f X Y hR ha hb).mp hmem
    have h2 : orderedPair b' a hb' ha ∈ f := (mem_relationInverse_iff'' f X Y hR ha hb').mp hmem'
    exact IsInjective.eq_of_mem hinj hb hb' ha h1 h2
  · apply extensionality
    intro y
    constructor
    · intro hydom
      rcases (mem_relationDomain_iff' (relationInverse f X Y hR) (isRelation _ _ _ hInvRel) y).mp hydom with ⟨x, hy, hx, hinv⟩
      exact (mem_relationRange_iff' f hRan y).mpr
        ⟨x, hx, hy, (mem_relationInverse_iff'' f X Y hR hy hx).mp hinv⟩
    · intro hyran
      rcases (mem_relationRange_iff' f hRan y).mp hyran with ⟨x, hx, hy, hxy⟩
      exact (mem_relationDomain_iff' (relationInverse f X Y hR) (isRelation _ _ _ hInvRel) y).mpr
        ⟨x, hy, hx, (mem_relationInverse_iff'' f X Y hR hy hx).mpr hxy⟩

end MkLib
