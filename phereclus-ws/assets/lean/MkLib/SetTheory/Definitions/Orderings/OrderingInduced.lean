/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/crLklbCGxxRJSASvwsxMX

  Coverage failed. IsOrderingInducedBy requires that R is a relation on X. The body states only
  the biconditional for members of X, which leaves pairs outside X times X unconstrained. The
  body supposes that the strict relation is a strict ordering on X. IsOrderingInducedBy requires
  only that it is a relation on X, together with the pair biconditional. The coverage review is
  stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Definitions.Relations.RelationFrom
import MkLib.MemImpliesIsElement
import MkLib.SetTheory.Axioms.SchemaOfClassComprehension
import MkLib.SetTheory.Theorems.OrderedPairIsElement
import MkLib.SetTheory.Theorems.OrderedPairCharacterization

namespace MkLib

def IsOrderingInducedBy (R X prec : Class) : Prop :=
  IsRelationFrom R X X ∧ IsRelationFrom prec X X ∧
  ∀ ⦃x y⦄ (hxX : x ∈ X) (hyX : y ∈ X),
    let hx := mem_implies_isElement x X hxX
    let hy := mem_implies_isElement y X hyX
    orderedPair x y hx hy ∈ R ↔ orderedPair x y hx hy ∈ prec ∨ x = y

def orderingStrictPartFormulaFor (R X : Class) (v : Fin 1 → Class) : Prop :=
  ∃ x y, ∃ (hx : IsElement x) (hy : IsElement y),
    v 0 = orderedPair x y hx hy ∧ x ∈ X ∧ y ∈ X ∧ x ≠ y ∧
      orderedPair x y hx hy ∈ R

theorem orderingStrictPartFormulaFor_iff (R X p : Class) :
    orderingStrictPartFormulaFor R X (Fin.cases p Fin.elim0) ↔
      ∃ x y, ∃ (hx : IsElement x) (hy : IsElement y),
        p = orderedPair x y hx hy ∧ x ∈ X ∧ y ∈ X ∧ x ≠ y ∧
          orderedPair x y hx hy ∈ R := by
  simp [orderingStrictPartFormulaFor]

noncomputable def orderingStrictPart (R X : Class) : Class :=
  Classical.choose
    (schemaOfClassComprehension (n := 0) (orderingStrictPartFormulaFor R X) Fin.elim0)

theorem mem_orderingStrictPart_iff (R X p : Class) :
    p ∈ orderingStrictPart R X ↔
      orderingStrictPartFormulaFor R X (Fin.cases p Fin.elim0) ∧ IsElement p :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0) (orderingStrictPartFormulaFor R X) Fin.elim0) p

theorem mem_orderingStrictPart_iff' (R X : Class) {x y : Class} (hxX : x ∈ X) (hyX : y ∈ X) :
    let hx := mem_implies_isElement x X hxX
    let hy := mem_implies_isElement y X hyX
    orderedPair x y hx hy ∈ orderingStrictPart R X ↔
      orderedPair x y hx hy ∈ R ∧ x ≠ y := by
  intro hx hy
  rw [mem_orderingStrictPart_iff, orderingStrictPartFormulaFor_iff]
  refine Iff.intro (fun h => ?_) (fun h => ?_)
  · obtain ⟨x', y', hx', hy', heq, _, _, hne, hxy⟩ := h.1
    obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hx hy hx' hy').mp heq
    exact ⟨hxy, hne⟩
  · obtain ⟨hxy, hne⟩ := h
    exact ⟨⟨_, _, _, _, rfl, hxX, hyX, hne, hxy⟩, isElement_orderedPair _ _ _ _⟩

end MkLib

