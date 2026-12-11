/-
  mklib:link node=wiki-nodes/set-theory/injective.md

  In the note, a class `X` embeds into a class `Y`, written `X ↪ Y`,
  when there is an injection between `X` and `Y` whose domain is `X`.
  The phrase is not defined here. It is read as
  `∃ f, IsFunctionFrom f X Y ∧ IsInjective f`.
-/

import MkLib.SetTheory.Definitions.Functions.FunctionValue
import MkLib.SetTheory.Definitions.Relations.RelationDomain

namespace MkLib

/-- A function `f` is injective iff `f(x) = f(x')` implies `x = x'` for elements of the domain. -/
def IsInjective (f : Class) : Prop :=
  IsFunction f ∧
    ∀ (hf : IsFunction f) ⦃x x' : Class⦄ (hx : IsElement x) (hx' : IsElement x')
      (hxdom : x ∈ relationDomain f hf.1) (hx'dom : x' ∈ relationDomain f hf.1),
      functionValue f hf.1 x hx hf hxdom = functionValue f hf.1 x' hx' hf hx'dom → x = x'

/-- Transport membership of a pair along equality of its second entry. -/
theorem orderedPair_mem_right {R x y y' : Class} (hx : IsElement x) (hy : IsElement y)
    (hy' : IsElement y') (h : y = y') (hmem : orderedPair x y hx hy ∈ R) :
    orderedPair x y' hx hy' ∈ R := by
  have heq : orderedPair x y hx hy = orderedPair x y' hx hy' := by
    cases h
    rfl
  exact heq ▸ hmem

/-- Pair form of injectivity, for a step that cites a relation defined by membership of pairs. -/
theorem IsInjective.eq_of_mem {f x x' y : Class} (h : IsInjective f)
    (hx : IsElement x) (hx' : IsElement x') (hy : IsElement y)
    (hxy : orderedPair x y hx hy ∈ f) (hx'y : orderedPair x' y hx' hy ∈ f) : x = x' := by
  have hxdom : x ∈ relationDomain f h.1.1 :=
    (mem_relationDomain_iff' f h.1.1 x).mpr ⟨y, hx, hy, hxy⟩
  have hx'dom : x' ∈ relationDomain f h.1.1 :=
    (mem_relationDomain_iff' f h.1.1 x').mpr ⟨y, hx', hy, hx'y⟩
  have hvx : functionValue f h.1.1 x hx h.1 hxdom = y :=
    functionValue_eq_of_mem f x y hx hy h.1.1 h.1 hxdom hxy
  have hvx' : functionValue f h.1.1 x' hx' h.1 hx'dom = y :=
    functionValue_eq_of_mem f x' y hx' hy h.1.1 h.1 hx'dom hx'y
  exact h.2 h.1 hx hx' hxdom hx'dom (hvx.trans hvx'.symm)

end MkLib
