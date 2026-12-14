/-
  mklib:link node=wiki-nodes/set-theory/function.md
-/

import MkLib.SetTheory.Definitions.Functions.Function
import MkLib.SetTheory.Definitions.Relations.RelationDomain
import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair

namespace MkLib

theorem exists_output_of_mem_relationDomain (f : Class) (hR : ∃ X Y, IsRelationFrom f X Y)
    (x : Class) (hx : IsElement x) (hxdom : x ∈ relationDomain f hR) :
    ∃ y, ∃ (hy : IsElement y), orderedPair x y hx hy ∈ f := by
  rcases (mem_relationDomain_iff' f hR x).mp hxdom with ⟨y, _, hy, hxy⟩
  exact ⟨y, hy, hxy⟩

/--
  The value of a function `f` at `x ∈ dom(f)`: the unique second component of a pair in `f` whose first component is `x`.
-/
noncomputable def functionValue (f : Class) (hR : ∃ X Y, IsRelationFrom f X Y)
    (x : Class) (hx : IsElement x) (_hf : IsFunction f)
    (hxdom : x ∈ relationDomain f hR) : Class :=
  Classical.choose (exists_output_of_mem_relationDomain f hR x hx hxdom)

theorem mem_functionValue_iff (f : Class) (hR : ∃ X Y, IsRelationFrom f X Y)
    (x : Class) (hx : IsElement x) (hf : IsFunction f)
    (hxdom : x ∈ relationDomain f hR) :
    ∃ (hy : IsElement (functionValue f hR x hx hf hxdom)),
      orderedPair x (functionValue f hR x hx hf hxdom) hx hy ∈ f := by
  obtain ⟨hy, hxy⟩ := Classical.choose_spec (exists_output_of_mem_relationDomain f hR x hx hxdom)
  exact ⟨hy, hxy⟩

theorem functionValue_eq_of_mem (f x y : Class) (hx : IsElement x) (hy : IsElement y)
    (hR : ∃ X Y, IsRelationFrom f X Y) (hf : IsFunction f) (hxdom : x ∈ relationDomain f hR)
    (hxy : orderedPair x y hx hy ∈ f) :
    functionValue f hR x hx hf hxdom = y := by
  obtain ⟨hz, hxy'⟩ := mem_functionValue_iff f hR x hx hf hxdom
  exact (hf.2 (y := y) (y' := functionValue f hR x hx hf hxdom) hx hy hz hxy hxy').symm

end MkLib
