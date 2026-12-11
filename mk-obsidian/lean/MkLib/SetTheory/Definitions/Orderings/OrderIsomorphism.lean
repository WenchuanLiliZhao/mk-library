/-
  mklib:link node=wiki-nodes/set-theory/order-isomorphism.md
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
    (_hxX : x ∈ X) (hx : IsElement x) (hxdom : x ∈ relationDomain f (isRelation f X Y hf.1)) :
    functionValue f (isRelation f X Y hf.1) x hx hf.2 hxdom ∈ Y := by
  obtain ⟨hy, hxy⟩ := mem_functionValue_iff f (isRelation f X Y hf.1) x hx hf.2 hxdom
  rcases (mem_cartesianProduct_iff' X Y
      (orderedPair x (functionValue f (isRelation f X Y hf.1) x hx hf.2 hxdom) hx hy)).mp (hf.1 hxy) with
    ⟨x', y', hx', hy', heq, _, hyY⟩
  obtain ⟨_, rfl⟩ := (orderedPair_eq_iff hx hy hx' hy').mp heq
  exact hyY

/--
  `f` is an order isomorphism between `(X, R_X)` and `(Y, R_Y)` iff `f` is a bijection between `X` and `Y`
  with domain `X` and preserves the order relation on pairs.
-/
def IsOrderIsomorphismFrom (f X Y R_X R_Y : Class) : Prop :=
  ∃ (hf : IsBijectiveFrom f X Y) (hdom : relationDomain f (isRelation f X Y hf.1.1) = X),
    ∀ ⦃x y⦄ (hxX : x ∈ X) (hyX : y ∈ X),
      let hx := mem_implies_isElement x X hxX
      let hy := mem_implies_isElement y X hyX
      let hxdom : x ∈ relationDomain f (isRelation f X Y hf.1.1) := hdom.symm ▸ hxX
      let hydom : y ∈ relationDomain f (isRelation f X Y hf.1.1) := hdom.symm ▸ hyX
      let fx := functionValue f (isRelation f X Y hf.1.1) x hx hf.1.2 hxdom
      let fy := functionValue f (isRelation f X Y hf.1.1) y hy hf.1.2 hydom
      let hfx : IsElement fx := (mem_functionValue_iff f (isRelation f X Y hf.1.1) x hx hf.1.2 hxdom).1
      let hfy : IsElement fy := (mem_functionValue_iff f (isRelation f X Y hf.1.1) y hy hf.1.2 hydom).1
      orderedPair x y hx hy ∈ R_X ↔ orderedPair fx fy hfx hfy ∈ R_Y

end MkLib
