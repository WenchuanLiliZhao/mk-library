/-
  mklib:link node=wiki-nodes/set-theory/relation-composition.md
-/

import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Definitions.Relations.RelationFrom
import MkLib.MemImpliesIsElement
import MkLib.SetTheory.Axioms.SchemaOfClassComprehension
import MkLib.SetTheory.Theorems.OrderedPairIsElement
import MkLib.SetTheory.Theorems.OrderedPairCharacterization

namespace MkLib

def relationComposeFormulaFor (f g : Class) (v : Fin 1 → Class) : Prop :=
  ∃ x z, ∃ (hx : IsElement x) (hz : IsElement z),
    v 0 = orderedPair x z hx hz ∧
      ∃ y, ∃ (hy : IsElement y),
        orderedPair x y hx hy ∈ f ∧ orderedPair y z hy hz ∈ g

theorem relationComposeFormulaFor_iff (f g p : Class) :
    relationComposeFormulaFor f g (Fin.cases p Fin.elim0) ↔
      ∃ x z, ∃ (hx : IsElement x) (hz : IsElement z),
        p = orderedPair x z hx hz ∧
          ∃ y, ∃ (hy : IsElement y),
            orderedPair x y hx hy ∈ f ∧ orderedPair y z hy hz ∈ g := by
  simp [relationComposeFormulaFor]

/--
  Composition: comprehension for
  $\psi(p) := \exists x\,\exists z\,(p = \tuple{x,z} \land \exists y\,(\tuple{x,y}\in f \land \tuple{y,z}\in g))$.

  Matches $g \circ f := \class{\tuple{x,z} : \exists y\,(\tuple{x,y}\in f \land \tuple{y,z}\in g)}$
  in `the theory-node`.
-/
noncomputable def relationCompose (f g : Class)
    (_hf : ∃ X Y, IsRelationFrom f X Y) (_hg : ∃ X Y, IsRelationFrom g X Y) : Class :=
  Classical.choose
    (schemaOfClassComprehension (n := 0) (relationComposeFormulaFor f g) Fin.elim0)

theorem mem_relationCompose_iff (f g : Class)
    (hf : ∃ X Y, IsRelationFrom f X Y) (hg : ∃ X Y, IsRelationFrom g X Y) (p : Class) :
    p ∈ relationCompose f g hf hg ↔
      relationComposeFormulaFor f g (Fin.cases p Fin.elim0) ∧ IsElement p :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0) (relationComposeFormulaFor f g) Fin.elim0) p

theorem mem_relationCompose_iff' (f g : Class)
    (hf : ∃ X Y, IsRelationFrom f X Y) (hg : ∃ X Y, IsRelationFrom g X Y) (p : Class) :
    p ∈ relationCompose f g hf hg ↔
      ∃ x z, ∃ (hx : IsElement x) (hz : IsElement z),
        p = orderedPair x z hx hz ∧
          ∃ y, ∃ (hy : IsElement y),
            orderedPair x y hx hy ∈ f ∧ orderedPair y z hy hz ∈ g := by
  rw [mem_relationCompose_iff, relationComposeFormulaFor_iff]
  refine Iff.intro (fun h => h.1) (fun h => ⟨h, ?_⟩)
  obtain ⟨x, z, hx, hz, rfl, _, _, _⟩ := h
  exact isElement_orderedPair x z hx hz

theorem mem_relationCompose_iff'' (f g : Class)
    (hf : ∃ X Y, IsRelationFrom f X Y) (hg : ∃ X Y, IsRelationFrom g X Y)
    {x z : Class} (hx : IsElement x) (hz : IsElement z) :
    orderedPair x z hx hz ∈ relationCompose f g hf hg ↔
      ∃ y, ∃ (hy : IsElement y), orderedPair x y hx hy ∈ f ∧ orderedPair y z hy hz ∈ g := by
  rw [mem_relationCompose_iff']
  constructor
  · rintro ⟨x', z', hx', hz', heq, hy⟩
    obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hx hz hx' hz').mp heq
    exact hy
  · intro hy
    exact ⟨x, z, hx, hz, rfl, hy⟩

end MkLib
