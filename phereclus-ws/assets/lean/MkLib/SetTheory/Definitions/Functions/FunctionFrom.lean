/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/xb7TC0zg412LM4xFAO0pa

  The coverage review is stale: the statement, the linked module changed since the review.
-/

import MkLib.SetTheory.Definitions.Functions.Function
import MkLib.SetTheory.Definitions.Relations.RelationFrom
import MkLib.SetTheory.Definitions.Relations.RelationDomain

namespace MkLib

/--
  `f ⊆ X × Y` is a function; `dom(f)` may be a proper subclass of `X`.
  This is the TeX wording “function and a relation from `X` to `Y`” (no colon).
-/
def IsFunctionInto (f X Y : Class) : Prop :=
  IsRelationFrom f X Y ∧ IsFunction f

/--
  `f` is a function from `X` to `Y` iff `f` is a relation from `X` to `Y`,
  `f` is a function, and `dom(f) = X`.

  Matches the condition that `f` is a function from `X` to `Y` in
  `the theory-node`. The second field remains `IsFunction`, so existing
  `hf.1` / `hf.2` projections stay a relation and a function.
-/
structure IsFunctionFrom (f X Y : Class) : Prop where
  toRelationFrom : IsRelationFrom f X Y
  isFunction : IsFunction f
  domain_eq : relationDomain f = X

theorem IsFunctionFrom.toInto {f X Y : Class} (hf : IsFunctionFrom f X Y) :
    IsFunctionInto f X Y :=
  ⟨hf.1, hf.2⟩

end MkLib
