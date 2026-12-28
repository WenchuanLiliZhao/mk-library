/-
  mklib:link node=wiki-nodes/set-theory/equivalence-relation.md

  In the note, for an equivalence relation `R` on `X`, the equivalence class of `x` under `R`,
  written `[x]_R`, is the image of the singleton `{x}` under `R`.
  The phrase is not defined here. For `hR : IsEquivalenceOn R X` it is read as
  `relationImage R X X hR.1 (pairClass x x)`.
-/

import MkLib.SetTheory.Definitions.Relations.RelationFrom
import MkLib.SetTheory.Definitions.RelationProperties.Reflexive
import MkLib.SetTheory.Definitions.RelationProperties.Symmetric
import MkLib.SetTheory.Definitions.RelationProperties.Transitive

namespace MkLib

/--
  `R` is an equivalence relation on `X` iff `R` is a relation on `X`
  (i.e. between `X` and `X`) that is reflexive on `X`, symmetric, and transitive.

  Matches Definition ``equivalence relation'' in `the theory-node`.
-/
def IsEquivalenceOn (R X : Class) : Prop :=
  IsRelationFrom R X X ∧ IsReflexiveOn R X ∧ IsSymmetric R X ∧ IsTransitive R X

end MkLib
