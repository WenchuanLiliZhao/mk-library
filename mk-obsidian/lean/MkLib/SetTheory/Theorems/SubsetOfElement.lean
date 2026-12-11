/-
  mklib:link node=wiki-nodes/set-theory/subset-of-a-set.md
-/

import MkLib.SetTheory.Definitions.Functions.FunctionFrom
import MkLib.SetTheory.Definitions.Functions.Injective
import MkLib.SetTheory.Definitions.PairsAndProducts.CartesianProduct
import MkLib.SetTheory.Definitions.Relations.RelationFrom
import MkLib.SetTheory.Definitions.Classes.UniversalClass
import MkLib.SetTheory.Axioms.LimitationOfSize

namespace MkLib

/-- A relation between `A` and `B` remains a relation between `A` and any superclass of `B`. -/
theorem isRelationFrom_of_codomain_subset {R A B C : Class}
    (hR : IsRelationFrom R A B) (hBC : B ⊆ C) : IsRelationFrom R A C := by
  intro p hp
  obtain ⟨x, y, hx, hy, heq, hxA, hyB⟩ := (mem_cartesianProduct_iff' A B p).mp (hR hp)
  exact (mem_cartesianProduct_iff' A C p).mpr ⟨x, y, hx, hy, heq, hxA, hBC y hyB⟩

/-- Widening the codomain leaves the function and its domain unchanged. -/
theorem isFunctionFrom_of_codomain_subset {f A B C : Class}
    (hf : IsFunctionFrom f A B) (hBC : B ⊆ C) : IsFunctionFrom f A C :=
  ⟨isRelationFrom_of_codomain_subset hf.toRelationFrom hBC, hf.isFunction, hf.domain_eq⟩

/-- If there is an injection between `A` and `Y` whose domain is `A` and `Y ⊆ X`, the same injection is an injection between `A` and `X` whose domain is `A`. In the note, `A` embeds into `Y`. -/
theorem injection_of_codomain_subset {A Y X : Class} (hYX : Y ⊆ X)
    (h : ∃ f, IsFunctionFrom f A Y ∧ IsInjective f) :
    ∃ f, IsFunctionFrom f A X ∧ IsInjective f := by
  obtain ⟨I, hI, hInj⟩ := h
  exact ⟨I, isFunctionFrom_of_codomain_subset hI hYX, hInj⟩

/--
  Subset theorem (separation): every subclass of a set is a set.
-/
theorem subset_of_element {X Y : Class} (hX : IsElement X) (hY : Y ⊆ X) : IsElement Y := by
  apply Classical.byContradiction
  intro hYnot
  exact not_isElement_of_injection_from_universe
      (injection_of_codomain_subset hY (injection_from_universe_of_not_isElement hYnot)) hX

end MkLib
