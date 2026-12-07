/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/MNE4cr6fJuhC6PZCXqEXd

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Functions.Function
import MkLib.SetTheory.Definitions.Relations.RelationDomain
import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair

namespace MkLib

theorem exists_output_of_mem_relationDomain (f x : Class) (hx : IsElement x)
    (hxdom : x ∈ relationDomain f) :
    ∃ y, ∃ (hy : IsElement y), orderedPair x y hx hy ∈ f := by
  rcases (mem_relationDomain_iff' f x).mp hxdom with ⟨y, _, hy, hxy⟩
  exact ⟨y, hy, hxy⟩

/--
  The value of a function `f` at `x ∈ dom(f)`, via `Classical.choose`.
-/
noncomputable def functionValue (f : Class) (x : Class) (hx : IsElement x) (_hf : IsFunction f)
    (hxdom : x ∈ relationDomain f) : Class :=
  Classical.choose (exists_output_of_mem_relationDomain f x hx hxdom)

theorem mem_functionValue_iff (f x : Class) (hx : IsElement x) (hf : IsFunction f)
    (hxdom : x ∈ relationDomain f) :
    ∃ (hy : IsElement (functionValue f x hx hf hxdom)),
      orderedPair x (functionValue f x hx hf hxdom) hx hy ∈ f := by
  obtain ⟨hy, hxy⟩ := Classical.choose_spec (exists_output_of_mem_relationDomain f x hx hxdom)
  exact ⟨hy, hxy⟩

theorem functionValue_eq_of_mem (f x y : Class) (hx : IsElement x) (hy : IsElement y)
    (hf : IsFunction f) (hxdom : x ∈ relationDomain f)
    (hxy : orderedPair x y hx hy ∈ f) :
    functionValue f x hx hf hxdom = y := by
  obtain ⟨hz, hxy'⟩ := mem_functionValue_iff f x hx hf hxdom
  exact (hf (y := y) (y' := functionValue f x hx hf hxdom) hx hy hz hxy hxy').symm

end MkLib
