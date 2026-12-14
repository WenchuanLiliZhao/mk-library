/-
  mklib:link node=wiki-nodes/set-theory/relation.md
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.CartesianProduct

namespace MkLib

/--
  `R` is a relation between `X` and `Y` iff `R ⊆ X × Y`.
  `R` is a relation on `X` iff `IsRelationFrom R X X`.
-/
def IsRelationFrom (R X Y : Class) : Prop :=
  ∀ ⦃p⦄, p ∈ R → p ∈ X × Y

/--
  `R` is a relation iff there are classes `X` and `Y` such that `R ⊆ X × Y`.

  Matches: $R$ is a relation iff $\exists X\, \exists Y\,(R \subseteq X \times Y)$.
-/
abbrev IsRelation (R : Class) : Prop :=
  ∃ X Y, IsRelationFrom R X Y

abbrev isRelation (R X Y : Class) (h : IsRelationFrom R X Y) : IsRelation R :=
  ⟨X, Y, h⟩

end MkLib
