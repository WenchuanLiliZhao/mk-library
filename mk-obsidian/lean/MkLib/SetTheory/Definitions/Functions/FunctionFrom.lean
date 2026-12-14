/-
  mklib:link node=wiki-nodes/set-theory/function.md
-/

import MkLib.SetTheory.Definitions.Functions.Function
import MkLib.SetTheory.Definitions.Relations.RelationFrom
import MkLib.SetTheory.Definitions.Relations.RelationDomain

namespace MkLib

/--
  `f` is a function between `X` and `Y`: `f` is a function and a relation between `X` and `Y`.
  `dom(f)` may be a proper subclass of `X`.
-/
def IsFunctionInto (f X Y : Class) : Prop :=
  IsRelationFrom f X Y ∧ IsFunction f

/--
  `f` is a function between `X` and `Y` whose domain is `X`: `f` is a relation between `X` and `Y`,
  `f` is a function, and `dom(f) = X`. The note has no shorter name for this conjunction.
  The second field remains `IsFunction`, so existing `hf.1` / `hf.2` projections stay a relation
  and a function.
-/
structure IsFunctionFrom (f X Y : Class) : Prop where
  toRelationFrom : IsRelationFrom f X Y
  isFunction : IsFunction f
  domain_eq : relationDomain f ⟨X, Y, toRelationFrom⟩ = X

theorem IsFunctionFrom.toInto {f X Y : Class} (hf : IsFunctionFrom f X Y) :
    IsFunctionInto f X Y :=
  ⟨hf.1, hf.2⟩

end MkLib
