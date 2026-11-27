/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/9SuRS5Es5hz4pVDYb7me6
-/

import MkLib.SetTheory.Definitions.Functions.FunctionFrom
import MkLib.SetTheory.Definitions.Orderings.InitialSegment
import MkLib.SetTheory.Definitions.PairsAndProducts.MemRelPair
import MkLib.SetTheory.Definitions.Relations.RelationDomain
import MkLib.SetTheory.Definitions.Classes.UniversalClass
import MkLib.SetTheory.Theorems.CorollaryProperRestrictionOrderIsomorphism

namespace MkLib

/-- Every initial segment of `(X, prec)` is a set (needed for restrictions to be sets). -/
def IsSetLikeWellOrder (prec X : Class) : Prop :=
  ∀ (a : Class) (_ha : a ∈ X), IsElement (initialSegment prec X a)

/-- `dom h` is downward closed in `(X, prec)`. -/
def IsDownwardClosedDomain (prec X h : Class) : Prop :=
  ∀ (b : Class) (_hb : b ∈ relationDomain h) (c : Class) (_hc : c ∈ initialSegment prec X b),
    c ∈ relationDomain h

/--
  An approximation `h` along `(X, prec)` with step class `G : V → V`:
	`h` is a function and a relation from `X` to `V`, its domain is downward closed,
  and at each `a ∈ dom h` we have `⟨a, G(h ↾ seg_a)⟩ ∈ h`.
-/
def IsWellOrderRecursionApproximation (prec X G h : Class) : Prop :=
  IsFunctionInto h X universeClass ∧
  IsDownwardClosedDomain prec X h ∧
  (∀ (a : Class) (_ha : a ∈ relationDomain h) (haX : a ∈ X),
    ∃ (y : Class) (hy : y ∈ universeClass)
      (hRel : IsElement (relRestrict h (initialSegment prec X a))),
      memRelPair G (relRestrict h (initialSegment prec X a)) y hRel
        (mem_implies_isElement y universeClass hy) ∧
      memRelPair h a y (mem_implies_isElement a X haX)
        (mem_implies_isElement y universeClass hy))

end MkLib
