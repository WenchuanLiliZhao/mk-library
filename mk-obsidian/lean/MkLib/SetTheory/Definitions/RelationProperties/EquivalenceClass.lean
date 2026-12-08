/-
  mklib:link node=wiki-nodes/set-theory/equivalence-class.md
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Definitions.Relations.RelationImage
import MkLib.SetTheory.Definitions.RelationProperties.EquivalenceRelation

namespace MkLib

/--
  Equivalence class of `x` under an equivalence relation `R` on `X`: the image of `{x}` under `R`.

  Matches $\eqclass{x}{R} := R[\class{x}]$ in its theory-node.
-/
noncomputable def equivClass (R X : Class) (hR : IsEquivalenceOn R X) (x : Class) : Class :=
  relationImage R X X hR.1 (pairClass x x)

theorem mem_equivClass_iff' (R X : Class) (hR : IsEquivalenceOn R X) (x y : Class) :
    y ∈ equivClass R X hR x ↔ ∃ (hx : IsElement x) (hy : IsElement y), orderedPair x y hx hy ∈ R := by
  unfold equivClass
  rw [mem_relationImage_iff']
  constructor
  · rintro ⟨x', hx', hy, hmem, hxy⟩
    obtain ⟨hor, _⟩ := (mem_pairClass_iff' x x x').mp hmem
    have hx'x : x' = x := hor.elim id id
    subst hx'x
    exact ⟨hx', hy, hxy⟩
  · rintro ⟨hx, hy, hxy⟩
    exact ⟨x, hx, hy, mem_pairClass_left x x hx, hxy⟩

end MkLib
