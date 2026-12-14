/-
  mklib:link node=wiki-nodes/set-theory/union-of-bijections-is-bijective.md
-/

import MkLib.SetTheory.Definitions.Functions.Bijective
import MkLib.SetTheory.Theorems.UnionOfInjectionsIsInjective
import MkLib.SetTheory.Theorems.UnionOfSurjectionsIsSurjective

namespace MkLib

/-- A union of bijections on disjoint classes, onto disjoint classes, is a bijection of the unions. -/
theorem isBijectiveFrom_binaryUnion {f g X X' Y Y' : Class}
    (hf : IsBijectiveFrom f X Y) (hg : IsBijectiveFrom g X' Y')
    (hX : ∀ x, x ∈ X → x ∉ X')
    (hY : ∀ y, y ∈ Y → y ∉ Y') :
    IsBijectiveFrom (f ∪ g) (X ∪ X') (Y ∪ Y') := by
  have hInj := isFunctionFrom_union_of_injective hf.1 hf.2.1 hg.1 hg.2.1 hX hY
  have hSurj := isFunctionFrom_union_of_surjective hf.1 hf.2.2 hg.1 hg.2.2 hX
  exact ⟨hInj.1, hInj.2, hSurj.2⟩

end MkLib
