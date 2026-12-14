/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/TKaAxgcKp3BEq3pEiKZB_

  Coverage failed. The body supposes that the two relations are orderings.
  IsOrderIsomorphismFrom is the bijection-and-preservation condition for arbitrary classes, so
  the prose adds hypotheses the declaration does not have. The displayed preservation formula is
  stated for the induced strict orderings. IsOrderIsomorphismFrom states preservation of the
  given relations only. The sentence that the two structures are order isomorphic when such an f
  exists is not stated by a main declaration of the linked module. The coverage review is stale:
  the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Functions.Bijective
import MkLib.SetTheory.Definitions.PairsAndProducts.CartesianProduct
import MkLib.SetTheory.Definitions.Functions.FunctionFrom
import MkLib.SetTheory.Definitions.Functions.FunctionValue
import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Definitions.Relations.RelationDomain
import MkLib.SetTheory.Theorems.OrderedPairCharacterization
import MkLib.MemImpliesIsElement

namespace MkLib

theorem functionValue_mem_codomain {f X Y x : Class} (hf : IsFunctionFrom f X Y)
    (_hxX : x ∈ X) (hx : IsElement x) (hxdom : x ∈ relationDomain f) :
    functionValue f x hx hf.2 hxdom ∈ Y := by
  obtain ⟨hy, hxy⟩ := mem_functionValue_iff f x hx hf.2 hxdom
  rcases (mem_cartesianProduct_iff' X Y
      (orderedPair x (functionValue f x hx hf.2 hxdom) hx hy)).mp (hf.1 hxy) with
    ⟨x', y', hx', hy', heq, _, hyY⟩
  obtain ⟨_, rfl⟩ := (orderedPair_eq_iff hx hy hx' hy').mp heq
  exact hyY

/--
  `f` is an order isomorphism from `(X, R_X)` to `(Y, R_Y)` iff `f` is a bijection from `X` to `Y`
  with domain `X` and preserves the order relation on pairs.
-/
def IsOrderIsomorphismFrom (f X Y R_X R_Y : Class) : Prop :=
  ∃ (hf : IsBijectiveFrom f X Y) (hdom : relationDomain f = X),
    ∀ ⦃x y⦄ (hxX : x ∈ X) (hyX : y ∈ X),
      let hx := mem_implies_isElement x X hxX
      let hy := mem_implies_isElement y X hyX
      let hxdom : x ∈ relationDomain f := hdom.symm ▸ hxX
      let hydom : y ∈ relationDomain f := hdom.symm ▸ hyX
      let fx := functionValue f x hx hf.1.2 hxdom
      let fy := functionValue f y hy hf.1.2 hydom
      let hfx : IsElement fx := (mem_functionValue_iff f x hx hf.1.2 hxdom).1
      let hfy : IsElement fy := (mem_functionValue_iff f y hy hf.1.2 hydom).1
      orderedPair x y hx hy ∈ R_X ↔ orderedPair fx fy hfx hfy ∈ R_Y

end MkLib
