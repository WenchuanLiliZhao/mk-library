/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/UIYpvh4IfxvDVPruDNJH9

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Axioms.Extensionality
import MkLib.SetTheory.Definitions.Classes.IndexedUnion
import MkLib.SetTheory.Definitions.Classes.IndexedIntersection
import MkLib.SetTheory.Definitions.Classes.Complement

namespace MkLib

/-- De Morgan (i): complementing a union of an inhabited-indexed family gives the
    intersection of the complements. The existence hypothesis is genuinely needed:
    if no `X` satisfies `φ`, the left side is `Y` while the right side is `𝒰`. -/
theorem sdiff_indexedUnion (φ : Class → Prop) (E : Class → Class) (Y : Class)
    (h : ∃ X, φ X) :
    Y \ indexedUnion φ E = indexedInter φ (fun X => Y \ E X) := by
  apply extensionality
  intro x
  rw [mem_sdiff_iff', mem_indexedUnion_iff', mem_indexedInter_iff']
  constructor
  · rintro ⟨hxY, hxU⟩
    refine ⟨?_, mem_implies_isElement x Y hxY⟩
    intro X hφ
    rw [mem_sdiff_iff']
    exact ⟨hxY, fun hxE => hxU ⟨X, hφ, hxE⟩⟩
  · rintro ⟨hAll, -⟩
    obtain ⟨X₀, hφ₀⟩ := h
    have hx0 := (mem_sdiff_iff' Y (E X₀) x).mp (hAll X₀ hφ₀)
    refine ⟨hx0.1, ?_⟩
    rintro ⟨X, hφ, hxE⟩
    exact ((mem_sdiff_iff' Y (E X) x).mp (hAll X hφ)).2 hxE

/-- De Morgan (ii): complementing an intersection always gives the union of the
    complements, no existence hypothesis needed. -/
theorem sdiff_indexedInter (φ : Class → Prop) (E : Class → Class) (Y : Class) :
    Y \ indexedInter φ E = indexedUnion φ (fun X => Y \ E X) := by
  apply extensionality
  intro x
  rw [mem_sdiff_iff', mem_indexedInter_iff', mem_indexedUnion_iff']
  constructor
  · rintro ⟨hxY, hNot⟩
    have hNotAll : ¬ ∀ X, φ X → x ∈ E X :=
      fun hAll => hNot ⟨hAll, mem_implies_isElement x Y hxY⟩
    obtain ⟨X, hnImp⟩ := Classical.not_forall.mp hNotAll
    rcases (not_imp.mp hnImp) with ⟨hφ, hnE⟩
    exact ⟨X, hφ, (mem_sdiff_iff' Y (E X) x).mpr ⟨hxY, hnE⟩⟩
  · rintro ⟨X, hφ, hx⟩
    have hx' := (mem_sdiff_iff' Y (E X) x).mp hx
    refine ⟨hx'.1, ?_⟩
    rintro ⟨hAll, -⟩
    exact hx'.2 (hAll X hφ)

end MkLib
