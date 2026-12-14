/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/jqri5jdL8X1HCaJGPFwiw

  The coverage review is stale: the statement changed since the review.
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
    IsFunctionFrom (relationInverse f) (relationRange f) X := by
  refine ⟨fun p hp => ?_, fun {a b b'} ha hb hb' hmem hmem' => ?_, ?_⟩
  · obtain ⟨x, y, hx, hy, rfl, hxy⟩ := (mem_relationInverse_iff' f p).mp hp
    obtain ⟨x', y', hx', hy', heq, hxX, _hyY⟩ := (mem_cartesianProduct_iff' X Y _).mp (hf.1 hxy)
    obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hx hy hx' hy').mp heq
    have hyran : y ∈ relationRange f :=
      (mem_relationRange_iff' f y).mpr ⟨x, hx, hy, hxy⟩
    exact (mem_cartesianProduct_iff' (relationRange f) X _).mpr
      ⟨y, x, hy, hx, rfl, hyran, hxX⟩
  · have h1 : orderedPair b a hb ha ∈ f := (mem_relationInverse_iff'' f ha hb).mp hmem
    have h2 : orderedPair b' a hb' ha ∈ f := (mem_relationInverse_iff'' f ha hb').mp hmem'
    exact hinj hb hb' ha h1 h2
  · apply extensionality
    intro y
    constructor
    · intro hydom
      rcases (mem_relationDomain_iff' (relationInverse f) y).mp hydom with ⟨x, hy, hx, hinv⟩
      exact (mem_relationRange_iff' f y).mpr
        ⟨x, hx, hy, (mem_relationInverse_iff'' f hy hx).mp hinv⟩
    · intro hyran
      rcases (mem_relationRange_iff' f y).mp hyran with ⟨x, hx, hy, hxy⟩
      exact (mem_relationDomain_iff' (relationInverse f) y).mpr
        ⟨x, hy, hx, (mem_relationInverse_iff'' f hy hx).mpr hxy⟩

end MkLib
