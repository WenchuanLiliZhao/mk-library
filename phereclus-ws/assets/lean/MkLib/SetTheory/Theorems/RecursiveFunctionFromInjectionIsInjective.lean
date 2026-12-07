/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/ej3jXQCTtKj6wlR4a1197

  Coverage failed. The body asserts the recursion equations for g. No declaration of the linked
  module states them. The body concludes that this g is injective. The main declaration
  concludes that the natural numbers embed into A. The coverage review is stale: the statement
  changed since the review.
-/

import MkLib.SetTheory.Definitions.Functions.EmbedsInto
import MkLib.SetTheory.Definitions.Functions.FunctionFrom
import MkLib.SetTheory.Definitions.Functions.FunctionFromInto
import MkLib.SetTheory.Definitions.Functions.Injective
import MkLib.SetTheory.Definitions.Relations.RelationDomain
import MkLib.SetTheory.Definitions.Relations.RelationFrom
import MkLib.SetTheory.Definitions.Relations.RelationImage
import MkLib.SetTheory.Definitions.Numbers.NaturalNumber
import MkLib.SetTheory.Definitions.Recursion.RecIterFromPrimRec
import MkLib.SetTheory.Theorems.MathematicalInduction
import MkLib.SetTheory.Theorems.OrderedPairCharacterization
import MkLib.SetTheory.Theorems.ZeroIsNotASuccessor

namespace MkLib

/-- Every natural number is either zero or a successor. -/
theorem nat_eq_empty_or_succ (n : Class) (hn : n ∈ naturalNumbers) :
    n = emptyClass ∨ ∃ k, ∃ (hk : k ∈ naturalNumbers), n = succMk k (isElement_of_mem_naturalNumbers hk) := by
  refine mathematical_induction (P := fun x =>
      x = emptyClass ∨ ∃ k, ∃ (hk : k ∈ naturalNumbers), x = succMk k (isElement_of_mem_naturalNumbers hk)) ?_ ?_ n hn
  · left; rfl
  · intro k hk _ih
    right
    refine ⟨k, hk, rfl⟩

theorem not_mem_relationImage_of_forall_not_memRel {f A c : Class} (hc : c ∈ A)
    (h : ∀ x, (hX : x ∈ A) →
        ¬memRelPair f x c (mem_implies_isElement x A hX) (mem_implies_isElement c A hc)) :
    c ∉ relationImage f A := by
  intro habs
  rw [mem_relationImage_iff'] at habs
  obtain ⟨x, hx, _hy, hX, hpair⟩ := habs
  exact (h x hX) hpair

theorem recIterAt_injective_of_inj_anchor (A c f : Class) (hA : IsElement A) (hc : c ∈ A)
    (hf : IsFunctionFromInto f A A) (hinj : IsInjective f)
    (hc_not :
      ∀ x, (hX : x ∈ A) →
        ¬memRelPair f x c (mem_implies_isElement x A hX) (mem_implies_isElement c A hc)) :
    ∀ n (hn : n ∈ naturalNumbers) m (hm : m ∈ naturalNumbers),
      recIterAt A c f hA hc hf n hn = recIterAt A c f hA hc hf m hm → n = m := by
  intro n hn m hm heq
  have Hind :=
    mathematical_induction
      (P := fun m =>
        ∀ n (hn : n ∈ naturalNumbers) (hm' : m ∈ naturalNumbers),
          recIterAt A c f hA hc hf n hn = recIterAt A c f hA hc hf m hm' → n = m)
      (by
        intro n hn hm' heq0
        rw [recIterAt_zero A c f hA hc hf] at heq0
        rcases nat_eq_empty_or_succ n hn with hn0 | ⟨j, hj, eqj⟩
        · exact hn0
        · have h_eq_n :
              recIterAt A c f hA hc hf n hn =
                recIterAt A c f hA hc hf (succMk j (isElement_of_mem_naturalNumbers hj))
                  (succMk_mem_naturalNumbers hj) :=
              recIterAt_eq_of_nat_eq A c f hA hc hf hn (succMk_mem_naturalNumbers hj) eqj
          rw [h_eq_n] at heq0
          have hfab := memRelPair_f_recIter_succ A c f hA hc hf j hj
          have hmem :=
            memRelPair_of_y_eq (hy' := mem_implies_isElement c A hc) heq0 hfab
          exact False.elim (absurd hmem (hc_not (recIterAt A c f hA hc hf j hj)
            (recIterAt_mem A c f hA hc hf j hj))))
      (by
        intro k hk ih n hn hm' heqSucc
        rcases nat_eq_empty_or_succ n hn with hn0 | ⟨j, hj, eqj⟩
        · subst hn0
          rw [recIterAt_zero A c f hA hc hf] at heqSucc
          have hfab := memRelPair_f_recIter_succ A c f hA hc hf k hk
          have hmem :=
            memRelPair_of_y_eq (hy' := mem_implies_isElement c A hc) heqSucc.symm hfab
          exact False.elim (absurd hmem (hc_not (recIterAt A c f hA hc hf k hk)
            (recIterAt_mem A c f hA hc hf k hk)))
        · let yJ :=
            recIterAt A c f hA hc hf (succMk j (isElement_of_mem_naturalNumbers hj)) (succMk_mem_naturalNumbers hj)
          let yK :=
            recIterAt A c f hA hc hf (succMk k (isElement_of_mem_naturalNumbers hk)) (succMk_mem_naturalNumbers hk)
          have h_eq_n :
              recIterAt A c f hA hc hf n hn =
                recIterAt A c f hA hc hf (succMk j (isElement_of_mem_naturalNumbers hj))
                  (succMk_mem_naturalNumbers hj) :=
            recIterAt_eq_of_nat_eq A c f hA hc hf hn (succMk_mem_naturalNumbers hj) eqj
          have h_eq_m :
              recIterAt A c f hA hc hf (succMk k (isElement_of_mem_naturalNumbers hk)) hm' =
                recIterAt A c f hA hc hf (succMk k (isElement_of_mem_naturalNumbers hk))
                  (succMk_mem_naturalNumbers hk) :=
            recIterAt_eq_of_nat_eq A c f hA hc hf hm' (succMk_mem_naturalNumbers hk) rfl
          have heqSucc' : yJ = yK := h_eq_n.symm.trans (heqSucc.trans h_eq_m)
          have hfj := memRelPair_f_recIter_succ A c f hA hc hf j hj
          have hfk := memRelPair_f_recIter_succ A c f hA hc hf k hk
          have hyJ : yJ ∈ A :=
            recIterAt_mem A c f hA hc hf (succMk j (isElement_of_mem_naturalNumbers hj)) (succMk_mem_naturalNumbers hj)
          have hmemj :=
            hfj
          have hmemk :=
            memRelPair_of_y_eq (hy' := mem_implies_isElement yJ A hyJ) heqSucc'.symm hfk
          have hiter_eq :
              recIterAt A c f hA hc hf j hj = recIterAt A c f hA hc hf k hk :=
            hinj
              (mem_implies_isElement (recIterAt A c f hA hc hf j hj) A (recIterAt_mem A c f hA hc hf j hj))
              (mem_implies_isElement (recIterAt A c f hA hc hf k hk) A (recIterAt_mem A c f hA hc hf k hk))
              (mem_implies_isElement yJ A hyJ) hmemj hmemk
          have hjk : j = k := ih j hj hk hiter_eq
          have eq_succ :
              succMk j (isElement_of_mem_naturalNumbers hj) = succMk k (isElement_of_mem_naturalNumbers hk) := by
            cases hjk; rfl
          exact eqj.trans eq_succ)
  exact Hind m hm n hn hm heq

theorem isInjective_recIterNatEmbeddingGraph (A c f : Class) (hA : IsElement A) (hc : c ∈ A)
    (hf : IsFunctionFromInto f A A) (hinj : IsInjective f)
    (hc_not :
      ∀ x, (hX : x ∈ A) →
        ¬memRelPair f x c (mem_implies_isElement x A hX) (mem_implies_isElement c A hc)) :
    IsInjective (recIterNatEmbeddingGraph A c f hA hc hf) := by
  intro n₁ n₂ y₃ hn₁ hn₂ hy₃ hmem hmem'
  rcases (mem_recIterNatEmbeddingGraph_iff' A c f hA hc hf (orderedPair n₁ y₃ hn₁ hy₃)).mp hmem with
    ⟨n, hn, heqx⟩
  rcases (mem_recIterNatEmbeddingGraph_iff' A c f hA hc hf (orderedPair n₂ y₃ hn₂ hy₃)).mp hmem' with
    ⟨n', hn', heqx'⟩
  have ⟨eqx₁, hy₁⟩ :=
    orderedPair_eq_components hn₁ hy₃ (isElement_of_mem_naturalNumbers hn)
      (mem_implies_isElement (recIterAt A c f hA hc hf n hn) A (recIterAt_mem A c f hA hc hf n hn)) heqx
  have ⟨eqx₂, hy₂⟩ :=
    orderedPair_eq_components hn₂ hy₃ (isElement_of_mem_naturalNumbers hn')
      (mem_implies_isElement (recIterAt A c f hA hc hf n' hn') A (recIterAt_mem A c f hA hc hf n' hn')) heqx'
  have hrec :
      recIterAt A c f hA hc hf n hn = recIterAt A c f hA hc hf n' hn' :=
    hy₁.symm.trans hy₂
  have hn_eq : n = n' :=
    recIterAt_injective_of_inj_anchor A c f hA hc hf hinj hc_not n hn n' hn' hrec
  subst eqx₁ eqx₂
  simp [hn_eq]

theorem isFunctionFrom_recIterNatEmbeddingGraph (A c f : Class) (hA : IsElement A) (hc : c ∈ A)
    (hf : IsFunctionFromInto f A A) :
    IsFunctionFrom (recIterNatEmbeddingGraph A c f hA hc hf) naturalNumbers A :=
  isFunctionFrom_of_isFunctionFromInto
    (isFunctionFromInto_recIterNatEmbeddingGraph A c f hA hc hf)

theorem relationDomain_recIterNatEmbeddingGraph (A c f : Class) (hA : IsElement A) (hc : c ∈ A)
    (hf : IsFunctionFromInto f A A) :
    relationDomain (recIterNatEmbeddingGraph A c f hA hc hf) = naturalNumbers := by
  apply extensionality
  intro z
  rw [mem_relationDomain_iff']
  constructor
  · rintro ⟨y, hz, hy, hxy⟩
    rcases (mem_recIterNatEmbeddingGraph_iff' A c f hA hc hf (orderedPair z y hz hy)).mp hxy with ⟨n, hn, heq⟩
    have ⟨ez, _⟩ :=
      orderedPair_eq_components (isElement_of_mem_naturalNumbers hn)
        (mem_implies_isElement (recIterAt A c f hA hc hf n hn) A (recIterAt_mem A c f hA hc hf n hn))
        hz hy heq.symm
    rwa [← ez]
  · intro hn
    rcases (isFunctionFromInto_recIterNatEmbeddingGraph A c f hA hc hf).2 z hn with ⟨y, hY, hmem, _⟩
    refine ⟨y, mem_implies_isElement z naturalNumbers hn, mem_implies_isElement y A hY, hmem⟩

theorem embedsInto_nat_recIterNatEmbeddingGraph (A c f : Class) (hA : IsElement A) (hc : c ∈ A)
    (hf : IsFunctionFromInto f A A) (hinj : IsInjective f)
    (hc_not :
      ∀ x, (hX : x ∈ A) →
        ¬memRelPair f x c (mem_implies_isElement x A hX) (mem_implies_isElement c A hc)) :
    embedsInto naturalNumbers A :=
  ⟨recIterNatEmbeddingGraph A c f hA hc hf,
    isFunctionFrom_recIterNatEmbeddingGraph A c f hA hc hf,
    isInjective_recIterNatEmbeddingGraph A c f hA hc hf hinj hc_not⟩

end MkLib
