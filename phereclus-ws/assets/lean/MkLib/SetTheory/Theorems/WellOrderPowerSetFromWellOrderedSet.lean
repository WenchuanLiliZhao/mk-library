/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/MzP9oGmWynQ2bMEDkQZFM

  The coverage review is stale: the statement, the linked module changed since the review.
-/

import MkLib.SetTheory.Definitions.RelationProperties.Antisymmetric
import MkLib.SetTheory.Definitions.PairsAndProducts.CartesianProduct
import MkLib.SetTheory.Definitions.Classes.ClassUnion
import MkLib.SetTheory.Definitions.Classes.Complement
import MkLib.SetTheory.Definitions.Classes.EmptyClass
import MkLib.SetTheory.Definitions.Functions.EmbedsInto
import MkLib.SetTheory.Definitions.Functions.Function
import MkLib.SetTheory.Definitions.Functions.FunctionFrom
import MkLib.SetTheory.Definitions.Functions.FunctionFromInto
import MkLib.SetTheory.Definitions.Functions.FunctionValue
import MkLib.SetTheory.Definitions.Orderings.InitialSegment
import MkLib.SetTheory.Definitions.Functions.Injective
import MkLib.SetTheory.Definitions.PairsAndProducts.MemRelPair
import MkLib.SetTheory.Definitions.Relations.MembershipRelationOn
import MkLib.SetTheory.Definitions.Orderings.Minimum
import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Definitions.Orderings.OrderingInduced
import MkLib.SetTheory.Definitions.PairsAndProducts.PairClass
import MkLib.SetTheory.Definitions.Classes.PowerClass
import MkLib.SetTheory.Definitions.Orderings.Preorder
import MkLib.SetTheory.Definitions.RelationProperties.Reflexive
import MkLib.SetTheory.Definitions.Relations.RelationDomain
import MkLib.SetTheory.Definitions.Relations.RelationFrom
import MkLib.SetTheory.Definitions.Relations.RelationRange
import MkLib.SetTheory.Definitions.Orderings.StrictOrdering
import MkLib.SetTheory.Definitions.Orderings.TotalOrdering
import MkLib.SetTheory.Definitions.RelationProperties.Transitive
import MkLib.SetTheory.Definitions.Classes.UniversalClass
import MkLib.SetTheory.Definitions.Orderings.WellFounded
import MkLib.SetTheory.Definitions.Orderings.WellOrdering
import MkLib.MemImpliesIsElement
import MkLib.SetTheory.Axioms.Extensionality
import MkLib.SetTheory.Axioms.Pairing
import MkLib.SetTheory.Axioms.PowerSet
import MkLib.SetTheory.Axioms.Union
import MkLib.SetTheory.Axioms.SchemaOfClassComprehension
import MkLib.SetTheory.Definitions.GlobalChoiceFunction
import MkLib.SetTheory.Definitions.Numbers.NaturalNumber
import MkLib.SetTheory.Definitions.Ordinals.OrdinalNumber
import MkLib.SetTheory.Definitions.Relations.RelationRestrictionToSubclass
import MkLib.SetTheory.Definitions.Recursion.WellOrderRecursionApproximation
import MkLib.SetTheory.Theorems.CorollaryProperRestrictionOrderIsomorphism
import MkLib.SetTheory.Theorems.HartogsSet
import MkLib.SetTheory.Theorems.OrderedPairCharacterization
import MkLib.SetTheory.Theorems.OrderedPairIsElement
import MkLib.SetTheory.Theorems.OrderingCharacterization
import MkLib.SetTheory.Theorems.SubclassInheritsWellOrdering
import MkLib.SetTheory.Theorems.SubsetOfElement
import MkLib.SetTheory.Theorems.TotalOrderingMinimalsUnique
import MkLib.SetTheory.Theorems.TransfiniteRecursion

namespace MkLib

/-! ### Symmetric difference and lexicographic comparison -/

noncomputable def symDiff (A B : Class) : Class :=
  binaryUnion (A \ B) (B \ A)

theorem mem_symDiff_iff' {A B x : Class} (hA : IsElement A) (hB : IsElement B) :
    x ∈ symDiff A B ↔ (x ∈ A ∧ x ∉ B) ∨ (x ∈ B ∧ x ∉ A) := by
  have hAB : IsElement (A \ B) :=
    subset_of_element hA (fun z hz => (mem_sdiff_iff' A B z).mp hz |>.1)
  have hBA : IsElement (B \ A) :=
    subset_of_element hB (fun z hz => (mem_sdiff_iff' B A z).mp hz |>.1)
  rw [symDiff, mem_binaryUnion_iff (A \ B) (B \ A) x hAB hBA, mem_sdiff_iff', mem_sdiff_iff']

theorem isElement_sdiff_of_element {A B X : Class} (hX : IsElement X)
    (_hA : IsElement A) (hAX : A ⊆ X) : IsElement (A \ B) :=
  subset_of_element hX (fun z hz => hAX z ((mem_sdiff_iff' A B z).mp hz |>.1))

theorem isElement_symDiff {A B X : Class} (hX : IsElement X)
    (hA : IsElement A) (hB : IsElement B) (hAX : A ⊆ X) (hBX : B ⊆ X) :
    IsElement (symDiff A B) := by
  simpa [symDiff, binaryUnion] using
    isElement_classUnion (pairClass (A \ B) (B \ A))
      (isElement_pairClass (A \ B) (B \ A)
        (isElement_sdiff_of_element hX hA hAX)
        (isElement_sdiff_of_element hX hB hBX))

/-- Lex comparison: `A ⪯ B` iff equal, or the `R`-least difference lies in `B`. -/
def IsLexLe (R A B : Class) : Prop :=
  A = B ∨ ∃ m, m ∈ minimumClass R (symDiff A B) ∧ m ∈ B

theorem ne_imp_symDiff_nonempty {A B : Class} (hA : IsElement A) (hB : IsElement B)
    (hne : A ≠ B) : ∃ x, x ∈ symDiff A B := by
  refine Classical.byContradiction fun hnone => ?_
  have hempty : ∀ x, x ∉ symDiff A B := fun x hx => hnone ⟨x, hx⟩
  have heq : A = B := by
    apply extensionality
    intro z
    constructor
    · intro hzA
      refine Classical.byContradiction fun hzB => ?_
      exact hempty z ((mem_symDiff_iff' hA hB).mpr (Or.inl ⟨hzA, hzB⟩))
    · intro hzB
      refine Classical.byContradiction fun hzA => ?_
      exact hempty z ((mem_symDiff_iff' hA hB).mpr (Or.inr ⟨hzB, hzA⟩))
  exact hne heq

theorem exists_least_diff {R X A B : Class} (hWO : IsWellOrderingOn R X)
    (_hX : IsElement X) (hA : IsElement A) (hB : IsElement B)
    (hAX : A ⊆ X) (hBX : B ⊆ X) (hne : A ≠ B) :
    ∃ m, m ∈ minimumClass R (symDiff A B) := by
  rcases ne_imp_symDiff_nonempty hA hB hne with ⟨x₀, hx₀⟩
  have hDsub : symDiff A B ⊆ X := by
    intro z hz
    rcases (mem_symDiff_iff' hA hB).mp hz with ⟨hzA, _⟩ | ⟨hzB, _⟩
    · exact hAX z hzA
    · exact hBX z hzB
  rcases hWO.2.2 hDsub ⟨x₀, hx₀⟩ with ⟨m, hmD, hmin⟩
  refine ⟨m, ?_⟩
  rw [mem_minimumClass_iff']
  refine ⟨hmD, fun y hyD hm hy hRy => ?_⟩
  rcases hmin hyD with hRmy | rfl
  · exact hWO.1.1.2 (hDsub y hyD) (hDsub m hmD) hRy hRmy
  · rfl

theorem least_diff_mem_X {R X A B m : Class} (_hWO : IsWellOrderingOn R X)
    (hA : IsElement A) (hB : IsElement B) (hAX : A ⊆ X) (hBX : B ⊆ X)
    (hm : m ∈ minimumClass R (symDiff A B)) : m ∈ X := by
  have hmD : m ∈ symDiff A B := (mem_minimumClass_iff' R (symDiff A B) m).mp hm |>.1
  rcases (mem_symDiff_iff' hA hB).mp hmD with ⟨hmA, _⟩ | ⟨hmB, _⟩
  · exact hAX m hmA
  · exact hBX m hmB

theorem symDiff_subset_X {A B X : Class} (hA : IsElement A) (hB : IsElement B)
    (hAX : A ⊆ X) (hBX : B ⊆ X) : symDiff A B ⊆ X := by
  intro z hz
  rcases (mem_symDiff_iff' hA hB).mp hz with ⟨hzA, _⟩ | ⟨hzB, _⟩
  · exact hAX z hzA
  · exact hBX z hzB

theorem isLexLe_of_least_in_right {R A B m : Class}
    (hm : m ∈ minimumClass R (symDiff A B)) (hmB : m ∈ B) : IsLexLe R A B :=
  Or.inr ⟨m, hm, hmB⟩

theorem isLexLe_of_eq {R A : Class} : IsLexLe R A A :=
  Or.inl rfl

theorem mem_symDiff_comm {A B x : Class} (hA : IsElement A) (hB : IsElement B) :
    x ∈ symDiff A B ↔ x ∈ symDiff B A := by
  rw [mem_symDiff_iff' hA hB, mem_symDiff_iff' hB hA]
  exact Or.comm

theorem mem_minimumClass_symDiff_comm {R A B m : Class}
    (hA : IsElement A) (hB : IsElement B)
    (hm : m ∈ minimumClass R (symDiff A B)) :
    m ∈ minimumClass R (symDiff B A) := by
  rcases (mem_minimumClass_iff' R (symDiff A B) m).mp hm with ⟨hmD, hmin⟩
  rw [mem_minimumClass_iff']
  refine ⟨(mem_symDiff_comm hA hB).mp hmD, fun y hyD hm' hy hRy => ?_⟩
  exact hmin y ((mem_symDiff_comm hA hB).mpr hyD) hm' hy hRy

theorem isLexLe_of_least_in_left {R A B m : Class}
    (hA : IsElement A) (hB : IsElement B)
    (hm : m ∈ minimumClass R (symDiff A B)) (hmA : m ∈ A) : IsLexLe R B A :=
  Or.inr ⟨m, mem_minimumClass_symDiff_comm hA hB hm, hmA⟩

theorem agree_below_least_diff {R X A B m y : Class} (hWO : IsWellOrderingOn R X)
    (hA : IsElement A) (hB : IsElement B) (hAX : A ⊆ X) (hBX : B ⊆ X)
    (hm : m ∈ minimumClass R (symDiff A B)) (hyX : y ∈ X)
    (hyRm : orderedPair y m (mem_implies_isElement y X hyX)
      (mem_implies_isElement m X (least_diff_mem_X hWO hA hB hAX hBX hm)) ∈ R)
    (hne : y ≠ m) : (y ∈ A ↔ y ∈ B) := by
  have hmX := least_diff_mem_X hWO hA hB hAX hBX hm
  have hmD : m ∈ symDiff A B := (mem_minimumClass_iff' R (symDiff A B) m).mp hm |>.1
  have hmin := (mem_minimumClass_iff' R (symDiff A B) m).mp hm |>.2
  refine Classical.byContradiction fun hdisagree => ?_
  have hyD : y ∈ symDiff A B := by
    rw [mem_symDiff_iff' hA hB]
    rcases Classical.em (y ∈ A) with hyA | hyA
    · exact Or.inl ⟨hyA, fun hyB => hdisagree (Iff.intro (fun _ => hyB) (fun _ => hyA))⟩
    · have hyB : y ∈ B := by
        refine Classical.byContradiction fun hyB => ?_
        exact hdisagree (Iff.intro (fun h => absurd h hyA) (fun h => absurd h hyB))
      exact Or.inr ⟨hyB, hyA⟩
  exact hne (hmin y hyD
    (mem_implies_isElement m X hmX) (mem_implies_isElement y X hyX) hyRm)

theorem least_diff_not_mem_left {R A B m : Class} (hA : IsElement A) (hB : IsElement B)
    (hm : m ∈ minimumClass R (symDiff A B)) (hmB : m ∈ B) : m ∉ A := by
  have hmD : m ∈ symDiff A B := (mem_minimumClass_iff' R (symDiff A B) m).mp hm |>.1
  rcases (mem_symDiff_iff' hA hB).mp hmD with ⟨hmA, hmNotB⟩ | ⟨_, hmNotA⟩
  · exact absurd hmB hmNotB
  · exact hmNotA

theorem isLexLe_trans {R X A B C : Class} (hWO : IsWellOrderingOn R X)
    (hA : IsElement A) (hB : IsElement B) (hC : IsElement C)
    (hAX : A ⊆ X) (hBX : B ⊆ X) (hCX : C ⊆ X)
    (hAB : IsLexLe R A B) (hBC : IsLexLe R B C) : IsLexLe R A C := by
  rcases hAB with rfl | ⟨m, hmAB, hmB⟩
  · exact hBC
  · rcases hBC with rfl | ⟨n, hnBC, hnC⟩
    · exact Or.inr ⟨m, hmAB, hmB⟩
    · have hmX := least_diff_mem_X hWO hA hB hAX hBX hmAB
      have hnX := least_diff_mem_X hWO hB hC hBX hCX hnBC
      have hmNotA := least_diff_not_mem_left hA hB hmAB hmB
      have hnNotB := least_diff_not_mem_left hB hC hnBC hnC
      have hRtrans : IsTransitive R := hWO.1.1.1.2.2
      have hRanti : IsAntisymmetricOn R X := hWO.1.1.2
      let hm := mem_implies_isElement m X hmX
      let hn := mem_implies_isElement n X hnX
      by_cases heqmn : m = n
      · subst heqmn
        exact absurd hmB hnNotB
      · rcases hWO.1.2 hmX hnX heqmn with hmn | hnm
        · -- m R n: least A–C difference is m, and m ∈ C
          have hmC : m ∈ C := by
            refine Classical.byContradiction fun hmNotC => ?_
            have hmDBC : m ∈ symDiff B C :=
              (mem_symDiff_iff' hB hC).mpr (Or.inl ⟨hmB, hmNotC⟩)
            exact heqmn (((mem_minimumClass_iff' R (symDiff B C) n).mp hnBC |>.2)
              m hmDBC hn hm hmn)
          have hmAC : m ∈ minimumClass R (symDiff A C) := by
            have hmDAC : m ∈ symDiff A C :=
              (mem_symDiff_iff' hA hC).mpr (Or.inr ⟨hmC, hmNotA⟩)
            rw [mem_minimumClass_iff']
            refine ⟨hmDAC, fun y hyDAC _ hy hRy => ?_⟩
            have hyX : y ∈ X := symDiff_subset_X hA hC hAX hCX y hyDAC
            by_cases hyeq : y = m
            · exact hyeq
            · have hyAB :=
                agree_below_least_diff hWO hA hB hAX hBX hmAB hyX hRy hyeq
              have hyn : orderedPair y n
                  (mem_implies_isElement y X hyX) hn ∈ R :=
                hRtrans (mem_implies_isElement y X hyX) hm hn hRy hmn
              have hyne_n : y ≠ n := fun heq => by
                subst heq
                exact heqmn (hRanti hnX hmX hRy hmn).symm
              have hyBC :=
                agree_below_least_diff hWO hB hC hBX hCX hnBC hyX hyn hyne_n
              have hyAC : y ∈ A ↔ y ∈ C := hyAB.trans hyBC
              rcases (mem_symDiff_iff' hA hC).mp hyDAC with ⟨hyA, hyNotC⟩ | ⟨hyC, hyNotA⟩
              · exact absurd (hyAC.mp hyA) hyNotC
              · exact absurd (hyAC.mpr hyC) hyNotA
          exact Or.inr ⟨m, hmAC, hmC⟩
        · -- n R m: least A–C difference is n
          have hnNotA : n ∉ A := by
            have hnAB :=
              agree_below_least_diff hWO hA hB hAX hBX hmAB hnX hnm (Ne.symm heqmn)
            exact fun hnA => hnNotB (hnAB.mp hnA)
          have hnAC : n ∈ minimumClass R (symDiff A C) := by
            have hnDAC : n ∈ symDiff A C :=
              (mem_symDiff_iff' hA hC).mpr (Or.inr ⟨hnC, hnNotA⟩)
            rw [mem_minimumClass_iff']
            refine ⟨hnDAC, fun y hyDAC _ hy hRy => ?_⟩
            have hyX : y ∈ X := symDiff_subset_X hA hC hAX hCX y hyDAC
            by_cases hyeq : y = n
            · exact hyeq
            · have hym : orderedPair y m
                  (mem_implies_isElement y X hyX) hm ∈ R :=
                hRtrans (mem_implies_isElement y X hyX) hn hm hRy hnm
              have hyne_m : y ≠ m := fun heq => by
                subst heq
                exact heqmn (hRanti hmX hnX hRy hnm)
              have hyAB :=
                agree_below_least_diff hWO hA hB hAX hBX hmAB hyX hym hyne_m
              have hyBC :=
                agree_below_least_diff hWO hB hC hBX hCX hnBC hyX hRy hyeq
              have hyAC : y ∈ A ↔ y ∈ C := hyAB.trans hyBC
              rcases (mem_symDiff_iff' hA hC).mp hyDAC with ⟨hyA, hyNotC⟩ | ⟨hyC, hyNotA⟩
              · exact absurd (hyAC.mp hyA) hyNotC
              · exact absurd (hyAC.mpr hyC) hyNotA
          exact Or.inr ⟨n, hnAC, hnC⟩

/-! ### Lexicographic relation as a class -/

def powerSetLexOrderFormula (R X : Class) (v : Fin 1 → Class) : Prop :=
  ∃ A B, ∃ (hA : IsElement A) (hB : IsElement B),
    v 0 = orderedPair A B hA hB ∧
      A ∈ powerClass X ∧ B ∈ powerClass X ∧ IsLexLe R A B

theorem powerSetLexOrderFormula_iff (R X p : Class) :
    powerSetLexOrderFormula R X (Fin.cases p Fin.elim0) ↔
      ∃ A B, ∃ (hA : IsElement A) (hB : IsElement B),
        p = orderedPair A B hA hB ∧
          A ∈ powerClass X ∧ B ∈ powerClass X ∧ IsLexLe R A B := by
  simp [powerSetLexOrderFormula]

noncomputable def powerSetLexOrder (R X : Class) : Class :=
  Classical.choose
    (schemaOfClassComprehension (n := 0) (powerSetLexOrderFormula R X) Fin.elim0)

theorem mem_powerSetLexOrder_iff (R X p : Class) :
    p ∈ powerSetLexOrder R X ↔
      powerSetLexOrderFormula R X (Fin.cases p Fin.elim0) ∧ IsElement p :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0) (powerSetLexOrderFormula R X) Fin.elim0) p

theorem mem_powerSetLexOrder_iff' (R X p : Class) :
    p ∈ powerSetLexOrder R X ↔
      ∃ A B, ∃ (hA : IsElement A) (hB : IsElement B),
        p = orderedPair A B hA hB ∧
          A ∈ powerClass X ∧ B ∈ powerClass X ∧ IsLexLe R A B := by
  rw [mem_powerSetLexOrder_iff, powerSetLexOrderFormula_iff]
  refine Iff.intro (fun ⟨hform, _⟩ => hform)
    (fun ⟨A, B, hA, hB, heq, hApow, hBpow, hle⟩ =>
      ⟨⟨A, B, hA, hB, heq, hApow, hBpow, hle⟩, heq ▸ isElement_orderedPair A B hA hB⟩)

theorem mem_powerSetLexOrder_pair {R X A B : Class}
    (hA : IsElement A) (hB : IsElement B)
    (hApow : A ∈ powerClass X) (hBpow : B ∈ powerClass X)
    (hle : IsLexLe R A B) :
    orderedPair A B hA hB ∈ powerSetLexOrder R X :=
  (mem_powerSetLexOrder_iff' R X _).mpr ⟨A, B, hA, hB, rfl, hApow, hBpow, hle⟩

theorem isLexLe_of_mem_powerSetLexOrder {R X A B : Class}
    (hA : IsElement A) (hB : IsElement B)
    (hmem : orderedPair A B hA hB ∈ powerSetLexOrder R X) :
    A ∈ powerClass X ∧ B ∈ powerClass X ∧ IsLexLe R A B := by
  rcases (mem_powerSetLexOrder_iff' R X _).mp hmem with
    ⟨A', B', hA', hB', heq, hApow, hBpow, hle⟩
  obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hA hB hA' hB').mp heq
  exact ⟨hApow, hBpow, hle⟩

/-! ### DiffPts of a family -/

def diffPtsFormula (R Y : Class) (v : Fin 1 → Class) : Prop :=
  ∃ A B, A ∈ Y ∧ B ∈ Y ∧ A ≠ B ∧ v 0 ∈ minimumClass R (symDiff A B)

theorem diffPtsFormula_iff (R Y m : Class) :
    diffPtsFormula R Y (Fin.cases m Fin.elim0) ↔
      ∃ A B, A ∈ Y ∧ B ∈ Y ∧ A ≠ B ∧ m ∈ minimumClass R (symDiff A B) := by
  simp [diffPtsFormula]

noncomputable def diffPts (R Y : Class) : Class :=
  Classical.choose
    (schemaOfClassComprehension (n := 0) (diffPtsFormula R Y) Fin.elim0)

theorem mem_diffPts_iff (R Y m : Class) :
    m ∈ diffPts R Y ↔
      diffPtsFormula R Y (Fin.cases m Fin.elim0) ∧ IsElement m :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0) (diffPtsFormula R Y) Fin.elim0) m

theorem mem_diffPts_iff' (R Y m : Class) :
    m ∈ diffPts R Y ↔
      ∃ A B, A ∈ Y ∧ B ∈ Y ∧ A ≠ B ∧ m ∈ minimumClass R (symDiff A B) := by
  rw [mem_diffPts_iff, diffPtsFormula_iff]
  refine Iff.intro (fun h => h.1) (fun ⟨A, B, hAY, hBY, hne, hm⟩ =>
    ⟨⟨A, B, hAY, hBY, hne, hm⟩,
      mem_implies_isElement m (symDiff A B)
        ((mem_minimumClass_iff' R (symDiff A B) m).mp hm |>.1)⟩)

theorem diffPts_subset_X {R X Y : Class} (_hWO : IsWellOrderingOn R X)
    (hY : Y ⊆ powerClass X) : diffPts R Y ⊆ X := by
  intro m hm
  rcases (mem_diffPts_iff' R Y m).mp hm with ⟨A, B, hAY, hBY, _, hmMin⟩
  have hApow := (mem_powerClass_iff' X A).mp (hY A hAY)
  have hBpow := (mem_powerClass_iff' X B).mp (hY B hBY)
  exact least_diff_mem_X _hWO hApow.1 hBpow.1 hApow.2 hBpow.2 hmMin

/-! ### Members of a family that omit a point -/

def omitMinFormula (Y m : Class) (v : Fin 1 → Class) : Prop :=
  v 0 ∈ Y ∧ m ∉ v 0

theorem omitMinFormula_iff (Y m A : Class) :
    omitMinFormula Y m (Fin.cases A Fin.elim0) ↔ A ∈ Y ∧ m ∉ A := by
  simp [omitMinFormula]

/-- Members of `Y` that do not contain `m`. -/
noncomputable def omitMin (Y m : Class) : Class :=
  Classical.choose
    (schemaOfClassComprehension (n := 0) (omitMinFormula Y m) Fin.elim0)

theorem mem_omitMin_iff (Y m A : Class) :
    A ∈ omitMin Y m ↔
      omitMinFormula Y m (Fin.cases A Fin.elim0) ∧ IsElement A :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0) (omitMinFormula Y m) Fin.elim0) A

theorem mem_omitMin_iff' (Y m A : Class) :
    A ∈ omitMin Y m ↔ A ∈ Y ∧ m ∉ A := by
  rw [mem_omitMin_iff, omitMinFormula_iff]
  refine Iff.intro (fun h => h.1) (fun h => ⟨h, mem_implies_isElement A Y h.1⟩)

/-! ### Ordering properties -/

theorem isRelationFrom_powerSetLexOrder (R X : Class) :
    IsRelationFrom (powerSetLexOrder R X) (powerClass X) (powerClass X) := by
  intro p hp
  rcases (mem_powerSetLexOrder_iff' R X p).mp hp with ⟨A, B, hA, hB, heq, hApow, hBpow, _⟩
  rw [heq]
  exact (mem_cartesianProduct_iff' (powerClass X) (powerClass X) _).mpr
    ⟨A, B, hA, hB, rfl, hApow, hBpow⟩

theorem isReflexiveOn_powerSetLexOrder (R X : Class) :
    IsReflexiveOn (powerSetLexOrder R X) (powerClass X) := by
  intro A hApow
  let hA := mem_implies_isElement A (powerClass X) hApow
  exact mem_powerSetLexOrder_pair hA hA hApow hApow isLexLe_of_eq

theorem isConnectedOn_powerSetLexOrder {R X : Class}
    (hWO : IsWellOrderingOn R X) (hX : IsElement X) :
    IsConnectedOn (powerSetLexOrder R X) (powerClass X) := by
  intro A B hApow hBpow hne
  let hA := mem_implies_isElement A (powerClass X) hApow
  let hB := mem_implies_isElement B (powerClass X) hBpow
  have hAsub := (mem_powerClass_iff' X A).mp hApow |>.2
  have hBsub := (mem_powerClass_iff' X B).mp hBpow |>.2
  rcases exists_least_diff hWO hX hA hB hAsub hBsub hne with ⟨m, hm⟩
  have hmD : m ∈ symDiff A B := (mem_minimumClass_iff' R (symDiff A B) m).mp hm |>.1
  rcases (mem_symDiff_iff' hA hB).mp hmD with ⟨hmA, _⟩ | ⟨hmB, _⟩
  · exact Or.inr (mem_powerSetLexOrder_pair hB hA hBpow hApow
      (isLexLe_of_least_in_left hA hB hm hmA))
  · exact Or.inl (mem_powerSetLexOrder_pair hA hB hApow hBpow
      (isLexLe_of_least_in_right hm hmB))

theorem isAntisymmetricOn_powerSetLexOrder {R X : Class}
    (hWO : IsWellOrderingOn R X) (_hX : IsElement X) :
    IsAntisymmetricOn (powerSetLexOrder R X) (powerClass X) := by
  intro A B hApow hBpow hA hB hAB hBA
  rcases isLexLe_of_mem_powerSetLexOrder hA hB hAB with ⟨_, _, hleAB⟩
  rcases isLexLe_of_mem_powerSetLexOrder hB hA hBA with ⟨_, _, hleBA⟩
  rcases hleAB with rfl | ⟨m, hmAB, hmB⟩
  · rfl
  · rcases hleBA with heq | ⟨n, hnBA, hnA⟩
    · exact heq.symm
    · have hAsub := (mem_powerClass_iff' X A).mp hApow |>.2
      have hBsub := (mem_powerClass_iff' X B).mp hBpow |>.2
      have hmBA : m ∈ minimumClass R (symDiff B A) :=
        mem_minimumClass_symDiff_comm hA hB hmAB
      have hDsub : symDiff B A ⊆ X :=
        symDiff_subset_X hB hA hBsub hAsub
      have hne : ∃ y, y ∈ symDiff B A :=
        ⟨m, (mem_minimumClass_iff' R (symDiff B A) m).mp hmBA |>.1⟩
      have heqmn : m = n :=
        totalOrdering_minimum_unique hDsub hne hWO.1 hmBA hnBA
      subst heqmn
      have hmD : m ∈ symDiff A B :=
        (mem_minimumClass_iff' R (symDiff A B) m).mp hmAB |>.1
      rcases (mem_symDiff_iff' hA hB).mp hmD with ⟨_, hmNotB⟩ | ⟨_, hmNotA⟩
      · exact absurd hmB hmNotB
      · exact absurd hnA hmNotA

theorem isTransitive_powerSetLexOrder {R X : Class}
    (hWO : IsWellOrderingOn R X) (_hX : IsElement X) :
    IsTransitive (powerSetLexOrder R X) := by
  intro A B C hA hB hC hAB hBC
  rcases isLexLe_of_mem_powerSetLexOrder hA hB hAB with ⟨hApow, hBpow, hleAB⟩
  rcases isLexLe_of_mem_powerSetLexOrder hB hC hBC with ⟨_, hCpow, hleBC⟩
  have hAsub := (mem_powerClass_iff' X A).mp hApow |>.2
  have hBsub := (mem_powerClass_iff' X B).mp hBpow |>.2
  have hCsub := (mem_powerClass_iff' X C).mp hCpow |>.2
  exact mem_powerSetLexOrder_pair hA hC hApow hCpow
    (isLexLe_trans hWO hA hB hC hAsub hBsub hCsub hleAB hleBC)

theorem isTotalOrderingOn_powerSetLexOrder {R X : Class}
    (hWO : IsWellOrderingOn R X) (hX : IsElement X) :
    IsTotalOrderingOn (powerSetLexOrder R X) (powerClass X) :=
  ⟨⟨⟨isRelationFrom_powerSetLexOrder R X, isReflexiveOn_powerSetLexOrder R X,
      isTransitive_powerSetLexOrder hWO hX⟩,
    isAntisymmetricOn_powerSetLexOrder hWO hX⟩,
    isConnectedOn_powerSetLexOrder hWO hX⟩

theorem not_lexLe_imp_strict_reverse {R X A B : Class}
    (hWO : IsWellOrderingOn R X) (hX : IsElement X)
    (hApow : A ∈ powerClass X) (hBpow : B ∈ powerClass X)
    (hnle : ¬ IsLexLe R A B) : IsLexLe R B A ∧ A ≠ B := by
  let hA := mem_implies_isElement A (powerClass X) hApow
  let hB := mem_implies_isElement B (powerClass X) hBpow
  by_cases heq : A = B
  · subst heq
    exact absurd isLexLe_of_eq hnle
  · rcases isConnectedOn_powerSetLexOrder hWO hX hApow hBpow heq with hAB | hBA
    · exact absurd (isLexLe_of_mem_powerSetLexOrder hA hB hAB).2.2 hnle
    · exact ⟨(isLexLe_of_mem_powerSetLexOrder hB hA hBA).2.2, heq⟩

theorem exists_diffPts_of_no_min {R X Y : Class} (hWO : IsWellOrderingOn R X)
    (hX : IsElement X) (hY : Y ⊆ powerClass X)
    (hne : ∃ A, A ∈ Y)
    (hbad : ∀ A, A ∈ Y → ∃ B, B ∈ Y ∧ ¬ IsLexLe R A B) :
    ∃ m, m ∈ diffPts R Y := by
  rcases hne with ⟨A₀, hA₀⟩
  rcases hbad A₀ hA₀ with ⟨B₀, hB₀, hnle⟩
  have hA₀pow := hY A₀ hA₀
  have hB₀pow := hY B₀ hB₀
  rcases not_lexLe_imp_strict_reverse hWO hX hA₀pow hB₀pow hnle with ⟨hleBA, hneAB⟩
  let hA := mem_implies_isElement A₀ (powerClass X) hA₀pow
  let hB := mem_implies_isElement B₀ (powerClass X) hB₀pow
  have hAsub := (mem_powerClass_iff' X A₀).mp hA₀pow |>.2
  have hBsub := (mem_powerClass_iff' X B₀).mp hB₀pow |>.2
  rcases exists_least_diff hWO hX hA hB hAsub hBsub hneAB with ⟨m, hm⟩
  exact ⟨m, (mem_diffPts_iff' R Y m).mpr ⟨A₀, B₀, hA₀, hB₀, hneAB, hm⟩⟩

theorem exists_minimum_diffPts {R X Y : Class} (hWO : IsWellOrderingOn R X)
    (hX : IsElement X) (hY : Y ⊆ powerClass X)
    (hne : ∃ A, A ∈ Y)
    (hbad : ∀ A, A ∈ Y → ∃ B, B ∈ Y ∧ ¬ IsLexLe R A B) :
    ∃ m, m ∈ minimumClass R (diffPts R Y) := by
  rcases exists_diffPts_of_no_min hWO hX hY hne hbad with ⟨m₀, hm₀⟩
  have hDsub := diffPts_subset_X hWO hY
  rcases hWO.2.2 hDsub ⟨m₀, hm₀⟩ with ⟨m, hmD, hmin⟩
  refine ⟨m, ?_⟩
  rw [mem_minimumClass_iff']
  refine ⟨hmD, fun y hyD hm hy hRy => ?_⟩
  rcases hmin hyD with hRmy | rfl
  · exact hWO.1.1.2 (hDsub y hyD) (hDsub m hmD) hRy hRmy
  · rfl

theorem omitMin_subset {Y m : Class} : omitMin Y m ⊆ Y :=
  fun A hA => (mem_omitMin_iff' Y m A).mp hA |>.1

theorem omitMin_nonempty_of_min_diffPts {R Y m : Class}
    (hmMin : m ∈ minimumClass R (diffPts R Y)) :
    ∃ A, A ∈ omitMin Y m := by
  have hmD : m ∈ diffPts R Y := (mem_minimumClass_iff' R (diffPts R Y) m).mp hmMin |>.1
  rcases (mem_diffPts_iff' R Y m).mp hmD with ⟨A, B, hAY, hBY, _, hmAB⟩
  have hA : IsElement A := mem_implies_isElement A Y hAY
  have hB : IsElement B := mem_implies_isElement B Y hBY
  have hmDAB : m ∈ symDiff A B := (mem_minimumClass_iff' R (symDiff A B) m).mp hmAB |>.1
  rcases (mem_symDiff_iff' hA hB).mp hmDAB with ⟨_, hmNotB⟩ | ⟨_, hmNotA⟩
  · exact ⟨B, (mem_omitMin_iff' Y m B).mpr ⟨hBY, hmNotB⟩⟩
  · exact ⟨A, (mem_omitMin_iff' Y m A).mpr ⟨hAY, hmNotA⟩⟩

theorem omitMin_is_bad {R X Y m : Class} (hWO : IsWellOrderingOn R X)
    (hX : IsElement X) (hY : Y ⊆ powerClass X)
    (hbad : ∀ A, A ∈ Y → ∃ B, B ∈ Y ∧ ¬ IsLexLe R A B)
    (hmMin : m ∈ minimumClass R (diffPts R Y)) :
    ∀ A, A ∈ omitMin Y m → ∃ B, B ∈ omitMin Y m ∧ ¬ IsLexLe R A B := by
  intro A hAomit
  have hAY := (mem_omitMin_iff' Y m A).mp hAomit |>.1
  have hmNotA := (mem_omitMin_iff' Y m A).mp hAomit |>.2
  rcases hbad A hAY with ⟨B, hBY, hnle⟩
  have hApow := hY A hAY
  have hBpow := hY B hBY
  rcases not_lexLe_imp_strict_reverse hWO hX hApow hBpow hnle with ⟨hleBA, hneAB⟩
  let hA := mem_implies_isElement A (powerClass X) hApow
  let hB := mem_implies_isElement B (powerClass X) hBpow
  have hAsub := (mem_powerClass_iff' X A).mp hApow |>.2
  have hBsub := (mem_powerClass_iff' X B).mp hBpow |>.2
  rcases hleBA with heq | ⟨k, hk, hkA⟩
  · exact absurd heq.symm hneAB
  · have hmNotB : m ∉ B := by
      intro hmB
      have hmDAB : m ∈ symDiff A B :=
        (mem_symDiff_iff' hA hB).mpr (Or.inr ⟨hmB, hmNotA⟩)
      have hkAB : k ∈ minimumClass R (symDiff A B) :=
        mem_minimumClass_symDiff_comm hB hA hk
      have hDsub := symDiff_subset_X hA hB hAsub hBsub
      have hkD : k ∈ symDiff A B :=
        (mem_minimumClass_iff' R (symDiff A B) k).mp hkAB |>.1
      have hkX := hDsub k hkD
      have hmX := hDsub m hmDAB
      by_cases heqkm : k = m
      · subst heqkm
        exact hmNotA hkA
      · have hkm : orderedPair k m
            (mem_implies_isElement k X hkX) (mem_implies_isElement m X hmX) ∈ R := by
          rcases hWO.1.2 hkX hmX heqkm with hkm | hmk
          · exact hkm
          · exact absurd ((mem_minimumClass_iff' R (symDiff A B) k).mp hkAB |>.2
              m hmDAB (mem_implies_isElement k X hkX)
              (mem_implies_isElement m X hmX) hmk) (Ne.symm heqkm)
        have hkDiff : k ∈ diffPts R Y :=
          (mem_diffPts_iff' R Y k).mpr ⟨A, B, hAY, hBY, hneAB, hkAB⟩
        have hmD : m ∈ diffPts R Y :=
          (mem_minimumClass_iff' R (diffPts R Y) m).mp hmMin |>.1
        have hmin := (mem_minimumClass_iff' R (diffPts R Y) m).mp hmMin |>.2
        exact heqkm (hmin k hkDiff
          (mem_implies_isElement m X (diffPts_subset_X hWO hY m hmD))
          (mem_implies_isElement k X (diffPts_subset_X hWO hY k hkDiff)) hkm)
    exact ⟨B, (mem_omitMin_iff' Y m B).mpr ⟨hBY, hmNotB⟩, hnle⟩

theorem diffPts_omitMin_subset_diffPts {R Y m : Class} :
    diffPts R (omitMin Y m) ⊆ diffPts R Y := by
  intro k hk
  rcases (mem_diffPts_iff' R (omitMin Y m) k).mp hk with ⟨A, B, hA, hB, hne, hkAB⟩
  exact (mem_diffPts_iff' R Y k).mpr
    ⟨A, B, omitMin_subset A hA, omitMin_subset B hB, hne, hkAB⟩

theorem ne_of_mem_diffPts_omitMin {R Y m k : Class}
    (hk : k ∈ diffPts R (omitMin Y m)) : k ≠ m := by
  intro heq
  have hk' : m ∈ diffPts R (omitMin Y m) := heq ▸ hk
  rcases (mem_diffPts_iff' R (omitMin Y m) m).mp hk' with ⟨A, B, hA, hB, _, hmAB⟩
  have hAel : IsElement A := mem_implies_isElement A (omitMin Y m) hA
  have hBel : IsElement B := mem_implies_isElement B (omitMin Y m) hB
  have hmD : m ∈ symDiff A B := (mem_minimumClass_iff' R (symDiff A B) m).mp hmAB |>.1
  have hmNotA := (mem_omitMin_iff' Y m A).mp hA |>.2
  have hmNotB := (mem_omitMin_iff' Y m B).mp hB |>.2
  rcases (mem_symDiff_iff' hAel hBel).mp hmD with ⟨hmA, _⟩ | ⟨hmB, _⟩
  · exact hmNotA hmA
  · exact hmNotB hmB

theorem min_diffPts_is_least_of_pair {R X Y A B m : Class}
    (hWO : IsWellOrderingOn R X) (hX : IsElement X)
    (hY : Y ⊆ powerClass X)
    (hAY : A ∈ Y) (hBY : B ∈ Y)
    (hmMin : m ∈ minimumClass R (diffPts R Y))
    (hmDAB : m ∈ symDiff A B) :
    m ∈ minimumClass R (symDiff A B) := by
  have hApow := hY A hAY
  have hBpow := hY B hBY
  let hA := mem_implies_isElement A (powerClass X) hApow
  let hB := mem_implies_isElement B (powerClass X) hBpow
  have hAsub := (mem_powerClass_iff' X A).mp hApow |>.2
  have hBsub := (mem_powerClass_iff' X B).mp hBpow |>.2
  have hne : A ≠ B := by
    intro heq
    subst heq
    rcases (mem_symDiff_iff' hA hA).mp hmDAB with ⟨h, hn⟩ | ⟨h, hn⟩
    · exact hn h
    · exact hn h
  rcases exists_least_diff hWO hX hA hB hAsub hBsub hne with ⟨k, hk⟩
  have hkDiff : k ∈ diffPts R Y :=
    (mem_diffPts_iff' R Y k).mpr ⟨A, B, hAY, hBY, hne, hk⟩
  have hDsub := symDiff_subset_X hA hB hAsub hBsub
  have hkD : k ∈ symDiff A B :=
    (mem_minimumClass_iff' R (symDiff A B) k).mp hk |>.1
  have heq : k = m := by
    have hkX := hDsub k hkD
    have hmX := hDsub m hmDAB
    by_cases heqkm : k = m
    · exact heqkm
    · have hkm : orderedPair k m
          (mem_implies_isElement k X hkX) (mem_implies_isElement m X hmX) ∈ R := by
        rcases hWO.1.2 hkX hmX heqkm with hkm | hmk
        · exact hkm
        · exact absurd ((mem_minimumClass_iff' R (symDiff A B) k).mp hk |>.2
            m hmDAB (mem_implies_isElement k X hkX)
            (mem_implies_isElement m X hmX) hmk) (Ne.symm heqkm)
      have hmD : m ∈ diffPts R Y :=
        (mem_minimumClass_iff' R (diffPts R Y) m).mp hmMin |>.1
      exact ((mem_minimumClass_iff' R (diffPts R Y) m).mp hmMin |>.2)
        k hkDiff (mem_implies_isElement m X (diffPts_subset_X hWO hY m hmD))
        (mem_implies_isElement k X (diffPts_subset_X hWO hY k hkDiff)) hkm
  exact heq ▸ hk

/-- Families that have a lexicographic minimum. -/
def HasLexMin (R Y : Class) : Prop :=
  ∃ A, A ∈ Y ∧ ∀ B, B ∈ Y → IsLexLe R A B

theorem hasLexMin_of_diffPts_empty {R X Y : Class} (hWO : IsWellOrderingOn R X)
    (hX : IsElement X) (hY : Y ⊆ powerClass X)
    (hne : ∃ A, A ∈ Y) (hempty : ∀ m, m ∉ diffPts R Y) : HasLexMin R Y := by
  rcases hne with ⟨A, hA⟩
  refine ⟨A, hA, fun B hB => ?_⟩
  by_cases heq : A = B
  · exact Or.inl heq
  · have hApow := hY A hA
    have hBpow := hY B hB
    let hAel := mem_implies_isElement A (powerClass X) hApow
    let hBel := mem_implies_isElement B (powerClass X) hBpow
    have hAsub := (mem_powerClass_iff' X A).mp hApow |>.2
    have hBsub := (mem_powerClass_iff' X B).mp hBpow |>.2
    rcases exists_least_diff hWO hX hAel hBel hAsub hBsub heq with ⟨m, hm⟩
    exact absurd ((mem_diffPts_iff' R Y m).mpr ⟨A, B, hA, hB, heq, hm⟩) (hempty m)

theorem hasLexMin_lift_from_omitMin {R X Y m A : Class}
    (hWO : IsWellOrderingOn R X) (hX : IsElement X)
    (hY : Y ⊆ powerClass X)
    (hmMin : m ∈ minimumClass R (diffPts R Y))
    (hAomit : A ∈ omitMin Y m)
    (hAmin : ∀ B, B ∈ omitMin Y m → IsLexLe R A B) :
    HasLexMin R Y := by
  have hAY := (mem_omitMin_iff' Y m A).mp hAomit |>.1
  have hmNotA := (mem_omitMin_iff' Y m A).mp hAomit |>.2
  refine ⟨A, hAY, fun B hBY => ?_⟩
  by_cases hmB : m ∈ B
  · by_cases heq : A = B
    · exact Or.inl heq
    · have hApow := hY A hAY
      have hBpow := hY B hBY
      let hAel := mem_implies_isElement A (powerClass X) hApow
      let hBel := mem_implies_isElement B (powerClass X) hBpow
      have hmDAB : m ∈ symDiff A B :=
        (mem_symDiff_iff' hAel hBel).mpr (Or.inr ⟨hmB, hmNotA⟩)
      have hmAB := min_diffPts_is_least_of_pair hWO hX hY hAY hBY hmMin hmDAB
      exact Or.inr ⟨m, hmAB, hmB⟩
  · exact hAmin B ((mem_omitMin_iff' Y m B).mpr ⟨hBY, hmB⟩)




/-! ### Well-order any set via global choice (Zermelo)

  First-difference lex on `𝒫(X)` is a **total order** but **not well-founded** for
  infinite `X` (the cofinite subsets of `ω` form an infinite `≻`-chain). The TeX
  sketch claiming lex is a well-ordering is incorrect for well-foundedness.

  Correct: Zermelo. Enumerate `S` by recursion along `hartogs(S)` using `ε` to
  pick from the remaining set; exhaustion must occur before `hartogs(S)` (else
  that ordinal would embed into `S`). The enumeration induces a well-ordering.
-/

theorem globalChoice_picks_from {ε T : Class}
    (hε : IsGlobalChoiceFunction ε) (hTne : ∃ x, x ∈ T) (hTset : IsElement T) :
    ∃ y, ∃ (hy : IsElement y),
      orderedPair T y hTset hy ∈ ε ∧ y ∈ T := by
  have hTneU : T ≠ emptyClass := by
    intro heq
    rcases hTne with ⟨x, hx⟩
    exact not_mem_emptyClass x (heq ▸ hx)
  have hTdom : T ∈ globalChoiceDomain := by
    refine (mem_globalChoiceDomain_iff T).mpr ⟨
      (mem_universeClass_iff_isElement T).mpr hTset, ?_⟩
    intro hsing
    have : T = emptyClass ∨ T = emptyClass :=
      (mem_pairClass_iff' emptyClass emptyClass T).mp hsing |>.1
    rcases this with rfl | rfl
    · exact hTneU rfl
    · exact hTneU rfl
  rcases hε.2 hTdom with ⟨y, hy, hpair, hyT⟩
  exact ⟨y, hy, hpair, hyT⟩

/-- Remaining set after enumerating `ran(p)`: `S \ ran(p)`. -/
noncomputable def zermeloRemaining (S p : Class) : Class :=
  S \ relationRange p

theorem mem_zermeloRemaining_iff' (S p x : Class) :
    x ∈ zermeloRemaining S p ↔ x ∈ S ∧ x ∉ relationRange p := by
  simpa [zermeloRemaining] using mem_sdiff_iff' S (relationRange p) x

theorem isElement_zermeloRemaining {S p : Class} (hS : IsElement S) :
    IsElement (zermeloRemaining S p) :=
  subset_of_element hS (fun x hx => (mem_zermeloRemaining_iff' S p x).mp hx |>.1)

/-- Sentinel value: `S` itself (a set). Used when remaining is empty.
    Membership `S ∈ S` is irrelevant — we only need a defined output. -/
noncomputable def zermeloStepValue (S ε p : Class) (hε : IsGlobalChoiceFunction ε)
    (hS : IsElement S) : Class :=
  @dite _ (∃ x, x ∈ zermeloRemaining S p) (Classical.propDecidable _)
    (fun h => Classical.choose
      (globalChoice_picks_from hε h (isElement_zermeloRemaining (S := S) (p := p) hS)))
    (fun _ => S)

theorem isElement_zermeloStepValue (S ε p : Class) (hε : IsGlobalChoiceFunction ε)
    (hS : IsElement S) : IsElement (zermeloStepValue S ε p hε hS) := by
  dsimp [zermeloStepValue]
  by_cases h : ∃ x, x ∈ zermeloRemaining S p
  · haveI := Classical.propDecidable (∃ x, x ∈ zermeloRemaining S p)
    rw [dif_pos h]
    exact (Classical.choose_spec
      (globalChoice_picks_from hε h (isElement_zermeloRemaining hS))).1
  · haveI := Classical.propDecidable (∃ x, x ∈ zermeloRemaining S p)
    rw [dif_neg h]
    exact hS

def zermeloStepFormula (S ε : Class) (hε : IsGlobalChoiceFunction ε)
    (hS : IsElement S) (v : Fin 1 → Class) : Prop :=
  ∃ p, ∃ (hp : IsElement p),
    ∃ (hs : IsElement (zermeloStepValue S ε p hε hS)),
      v 0 = orderedPair p (zermeloStepValue S ε p hε hS) hp hs

theorem zermeloStepFormula_iff (S ε : Class) (hε : IsGlobalChoiceFunction ε)
    (hS : IsElement S) (q : Class) :
    zermeloStepFormula S ε hε hS (Fin.cases q Fin.elim0) ↔
      ∃ p, ∃ (hp : IsElement p),
        ∃ (hs : IsElement (zermeloStepValue S ε p hε hS)),
          q = orderedPair p (zermeloStepValue S ε p hε hS) hp hs := by
  simp [zermeloStepFormula]

noncomputable def zermeloStepGraph (S ε : Class) (hε : IsGlobalChoiceFunction ε)
    (hS : IsElement S) : Class :=
  Classical.choose
    (schemaOfClassComprehension (n := 0) (zermeloStepFormula S ε hε hS) Fin.elim0)

theorem mem_zermeloStepGraph_iff (S ε : Class) (hε : IsGlobalChoiceFunction ε)
    (hS : IsElement S) (q : Class) :
    q ∈ zermeloStepGraph S ε hε hS ↔
      zermeloStepFormula S ε hε hS (Fin.cases q Fin.elim0) ∧ IsElement q :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0) (zermeloStepFormula S ε hε hS) Fin.elim0) q

theorem mem_zermeloStepGraph_iff' (S ε : Class) (hε : IsGlobalChoiceFunction ε)
    (hS : IsElement S) (q : Class) :
    q ∈ zermeloStepGraph S ε hε hS ↔
      ∃ p, ∃ (hp : IsElement p),
        ∃ (hs : IsElement (zermeloStepValue S ε p hε hS)),
          q = orderedPair p (zermeloStepValue S ε p hε hS) hp hs := by
  rw [mem_zermeloStepGraph_iff, zermeloStepFormula_iff]
  refine Iff.intro (fun h => h.1) (fun ⟨p, hp, hs, heq⟩ => ?_)
  subst heq
  exact ⟨⟨p, hp, hs, rfl⟩,
    isElement_orderedPair p (zermeloStepValue S ε p hε hS) hp hs⟩

theorem isFunctionFromInto_zermeloStepGraph (S ε : Class)
    (hε : IsGlobalChoiceFunction ε) (hS : IsElement S) :
    IsFunctionFromInto (zermeloStepGraph S ε hε hS) universeClass universeClass := by
  refine ⟨fun q hq => ?_, fun p hp => ?_⟩
  · rcases (mem_zermeloStepGraph_iff' S ε hε hS q).mp hq with ⟨p₀, hp₀, hs, heq⟩
    subst heq
    exact ⟨p₀, zermeloStepValue S ε p₀ hε hS, hp₀, hs, rfl,
      (mem_universeClass_iff_isElement p₀).mpr hp₀,
      (mem_universeClass_iff_isElement _).mpr hs⟩
  · have hpElem : IsElement p := (mem_universeClass_iff_isElement p).mp hp
    have hs := isElement_zermeloStepValue S ε p hε hS
    refine ⟨zermeloStepValue S ε p hε hS, (mem_universeClass_iff_isElement _).mpr hs, ?_, ?_⟩
    · dsimp [memRelPair]
      exact (mem_zermeloStepGraph_iff' S ε hε hS _).mpr ⟨p, hpElem, hs, rfl⟩
    · intro y' hy' hmem'
      have hy'Elem : IsElement y' := (mem_universeClass_iff_isElement y').mp hy'
      rcases (mem_zermeloStepGraph_iff' S ε hε hS _).mp hmem' with ⟨p₀, hp₀, hs₀, heq⟩
      obtain ⟨heq_p, heq_y⟩ := (orderedPair_eq_iff hpElem hy'Elem hp₀ hs₀).mp heq
      subst heq_p
      exact heq_y

/-- Enumeration of `S` along ordinals via `ε`. -/
noncomputable def zermeloEnum (S ε : Class) (hε : IsGlobalChoiceFunction ε)
    (hS : IsElement S) : Class :=
  transfiniteRecUnion (zermeloStepGraph S ε hε hS)

theorem zermeloEnum_spec (S ε : Class) (hε : IsGlobalChoiceFunction ε)
    (hS : IsElement S) :
    IsFunctionFrom (zermeloEnum S ε hε hS) ordinals universeClass ∧
      relationDomain (zermeloEnum S ε hε hS) = ordinals :=
  let h := transfiniteRecursion (zermeloStepGraph S ε hε hS)
    (isFunctionFromInto_zermeloStepGraph S ε hε hS)
  ⟨h.1, h.2.1⟩

/-- The remaining set after enumerating up to (not including) ordinal `α`. -/
noncomputable def zermeloRemAt (S ε : Class) (hε : IsGlobalChoiceFunction ε)
    (hS : IsElement S) (α : Class) (_hα : α ∈ ordinals) : Class :=
  zermeloRemaining S
    (relRestrict (zermeloEnum S ε hε hS)
      (initialSegment (membershipRelationOn ordinals) ordinals α))

theorem zermelo_step_eq (S ε : Class) (hε : IsGlobalChoiceFunction ε)
    (hS : IsElement S) (α : Class) (hα : α ∈ ordinals) :
    ∃ y, ∃ (hy : y ∈ universeClass),
      y = zermeloStepValue S ε
        (relRestrict (zermeloEnum S ε hε hS)
          (initialSegment (membershipRelationOn ordinals) ordinals α)) hε hS ∧
      memRelPair (zermeloEnum S ε hε hS) α y
        (mem_implies_isElement α ordinals hα)
        (mem_implies_isElement y universeClass hy) := by
  have hrec :=
    (transfiniteRecursion (zermeloStepGraph S ε hε hS)
      (isFunctionFromInto_zermeloStepGraph S ε hε hS)).2.2.1 α hα
  rcases hrec with ⟨y, hy, hRel, hG, hF⟩
  have hyEq : y = zermeloStepValue S ε
      (relRestrict (zermeloEnum S ε hε hS)
        (initialSegment (membershipRelationOn ordinals) ordinals α)) hε hS := by
    simp only [zermeloEnum, transfiniteRecUnion] at hG hRel hF ⊢
    rcases (mem_zermeloStepGraph_iff' S ε hε hS _).mp hG with ⟨p, hp, hs, heq⟩
    obtain ⟨heq_p, heq_y⟩ :=
      (orderedPair_eq_iff hRel (mem_implies_isElement y universeClass hy) hp hs).mp heq
    exact heq_p ▸ heq_y
  exact ⟨y, hy, hyEq, hF⟩

/-- Exhaustion ordinal: remaining is empty. -/
def IsZermeloExhausted (S ε : Class) (hε : IsGlobalChoiceFunction ε)
    (hS : IsElement S) (α : Class) (hα : α ∈ ordinals) : Prop :=
  ∀ x, x ∉ zermeloRemAt S ε hε hS α hα

theorem zermeloRemAt_eq (S ε : Class) (hε : IsGlobalChoiceFunction ε)
    (hS : IsElement S) (α : Class) (hα : α ∈ ordinals) :
    zermeloRemAt S ε hε hS α hα =
      zermeloRemaining S (relRestrict (zermeloEnum S ε hε hS) α) := by
  simp only [zermeloRemAt, initialSegment_membershipOn_ordinals_eq hα]

theorem zermelo_enum_value (S ε : Class) (hε : IsGlobalChoiceFunction ε)
    (hS : IsElement S) (α : Class) (hα : α ∈ ordinals) :
    functionValue (zermeloEnum S ε hε hS) α
        (mem_implies_isElement α ordinals hα)
        (zermeloEnum_spec S ε hε hS).1.2
        ((zermeloEnum_spec S ε hε hS).2.symm ▸ hα) =
      zermeloStepValue S ε
        (relRestrict (zermeloEnum S ε hε hS)
          (initialSegment (membershipRelationOn ordinals) ordinals α)) hε hS := by
  rcases zermelo_step_eq S ε hε hS α hα with ⟨y, hy, hyEq, hpair⟩
  have hdom := (zermeloEnum_spec S ε hε hS).2
  have hfun : IsFunction (zermeloEnum S ε hε hS) := (zermeloEnum_spec S ε hε hS).1.2
  have hy' := mem_implies_isElement y universeClass hy
  exact (functionValue_eq_of_mem (zermeloEnum S ε hε hS) α y
    (mem_implies_isElement α ordinals hα) hy' hfun (hdom.symm ▸ hα) hpair).trans hyEq

theorem zermelo_step_mem_rem_of_nonempty (S ε p : Class)
    (hε : IsGlobalChoiceFunction ε) (hS : IsElement S)
    (hne : ∃ x, x ∈ zermeloRemaining S p) :
    zermeloStepValue S ε p hε hS ∈ zermeloRemaining S p := by
  dsimp [zermeloStepValue]
  haveI := Classical.propDecidable (∃ x, x ∈ zermeloRemaining S p)
  rw [dif_pos hne]
  exact (Classical.choose_spec
    (globalChoice_picks_from hε hne (isElement_zermeloRemaining hS))).2.2

theorem zermelo_not_exhausted_iff (S ε : Class) (hε : IsGlobalChoiceFunction ε)
    (hS : IsElement S) (α : Class) (hα : α ∈ ordinals) :
    ¬ IsZermeloExhausted S ε hε hS α hα ↔
      ∃ x, x ∈ zermeloRemAt S ε hε hS α hα := by
  constructor
  · intro h
    refine Classical.byContradiction fun hnone => h ?_
    intro x hx
    exact hnone ⟨x, hx⟩
  · intro ⟨x, hx⟩ hexh
    exact hexh x hx

theorem zermelo_enum_mem_S_of_not_exhausted (S ε : Class)
    (hε : IsGlobalChoiceFunction ε) (hS : IsElement S)
    (α : Class) (hα : α ∈ ordinals)
    (hnot : ¬ IsZermeloExhausted S ε hε hS α hα) :
    functionValue (zermeloEnum S ε hε hS) α
        (mem_implies_isElement α ordinals hα)
        (zermeloEnum_spec S ε hε hS).1.2
        ((zermeloEnum_spec S ε hε hS).2.symm ▸ hα) ∈ S ∧
      functionValue (zermeloEnum S ε hε hS) α
        (mem_implies_isElement α ordinals hα)
        (zermeloEnum_spec S ε hε hS).1.2
        ((zermeloEnum_spec S ε hε hS).2.symm ▸ hα) ∉
          relationRange (relRestrict (zermeloEnum S ε hε hS) α) := by
  have hne := (zermelo_not_exhausted_iff S ε hε hS α hα).mp hnot
  have hremEq := zermeloRemAt_eq S ε hε hS α hα
  rw [hremEq] at hne
  have hval := zermelo_enum_value S ε hε hS α hα
  have hseg : initialSegment (membershipRelationOn ordinals) ordinals α = α :=
    initialSegment_membershipOn_ordinals_eq hα
  have hmem := zermelo_step_mem_rem_of_nonempty S ε
    (relRestrict (zermeloEnum S ε hε hS) α) hε hS hne
  rw [← hseg] at hmem
  have hmem' : zermeloStepValue S ε
      (relRestrict (zermeloEnum S ε hε hS)
        (initialSegment (membershipRelationOn ordinals) ordinals α)) hε hS ∈
      zermeloRemaining S (relRestrict (zermeloEnum S ε hε hS) α) := by
    simpa [hseg] using hmem
  rw [hval]
  exact (mem_zermeloRemaining_iff' S (relRestrict (zermeloEnum S ε hε hS) α) _).mp hmem'

theorem zermelo_enum_pair_mem (S ε : Class) (hε : IsGlobalChoiceFunction ε)
    (hS : IsElement S) (α : Class) (hα : α ∈ ordinals) :
    orderedPair α
      (functionValue (zermeloEnum S ε hε hS) α
        (mem_implies_isElement α ordinals hα)
        (zermeloEnum_spec S ε hε hS).1.2
        ((zermeloEnum_spec S ε hε hS).2.symm ▸ hα))
      (mem_implies_isElement α ordinals hα)
      (mem_functionValue_iff (zermeloEnum S ε hε hS) α
        (mem_implies_isElement α ordinals hα)
        (zermeloEnum_spec S ε hε hS).1.2
        ((zermeloEnum_spec S ε hε hS).2.symm ▸ hα)).1 ∈
      zermeloEnum S ε hε hS :=
  (mem_functionValue_iff (zermeloEnum S ε hε hS) α
    (mem_implies_isElement α ordinals hα)
    (zermeloEnum_spec S ε hε hS).1.2
    ((zermeloEnum_spec S ε hε hS).2.symm ▸ hα)).2

/-- Restriction of the enumeration to an ordinal. -/
noncomputable def zermeloEnumRestr (S ε : Class) (hε : IsGlobalChoiceFunction ε)
    (hS : IsElement S) (α : Class) : Class :=
  relRestrict (zermeloEnum S ε hε hS) α

theorem zermelo_enum_restr_domain (S ε : Class) (hε : IsGlobalChoiceFunction ε)
    (hS : IsElement S) (α : Class) (hα : α ∈ ordinals) :
    relationDomain (zermeloEnumRestr S ε hε hS α) = α :=
  relationDomain_relRestrict (zermeloEnum_spec S ε hε hS).2
    (fun β hβ => ordinals_isTransitiveClass α hα β hβ)

theorem zermelo_enum_restr_isFunctionFrom (S ε : Class)
    (hε : IsGlobalChoiceFunction ε) (hS : IsElement S)
    (α : Class) (hα : α ∈ ordinals) :
    IsFunctionFrom (zermeloEnumRestr S ε hε hS α) α
      (relationImage (zermeloEnum S ε hε hS) α) :=
  isFunctionFrom_relRestrict (zermeloEnum_spec S ε hε hS).1
    (fun β hβ => ordinals_isTransitiveClass α hα β hβ)
    (zermeloEnum_spec S ε hε hS).2

private theorem mem_ordinals_of_mem_ordinal (α β : Class)
    (hα : α ∈ ordinals) (hβα : β ∈ α) : β ∈ ordinals :=
  ordinals_isTransitiveClass α hα β hβα

theorem zermelo_enum_inj_before_exhausted (S ε : Class)
    (hε : IsGlobalChoiceFunction ε) (hS : IsElement S)
    (α : Class) (hα : α ∈ ordinals)
    (hleast : ∀ β (_hβ : β ∈ α),
      ¬ IsZermeloExhausted S ε hε hS β (mem_ordinals_of_mem_ordinal α β hα _hβ)) :
    IsInjective (zermeloEnumRestr S ε hε hS α) := by
  intro β₁ β₂ y hβ₁ hβ₂ hy hmem₁ hmem₂
  have hβ₁α : β₁ ∈ α := (mem_relRestrict_iff' (zermeloEnum S ε hε hS) α hβ₁ hy).mp hmem₁ |>.2
  have hβ₂α : β₂ ∈ α := (mem_relRestrict_iff' (zermeloEnum S ε hε hS) α hβ₂ hy).mp hmem₂ |>.2
  have hpair₁ : orderedPair β₁ y hβ₁ hy ∈ zermeloEnum S ε hε hS :=
    (mem_relRestrict_iff' (zermeloEnum S ε hε hS) α hβ₁ hy).mp hmem₁ |>.1
  have hpair₂ : orderedPair β₂ y hβ₂ hy ∈ zermeloEnum S ε hε hS :=
    (mem_relRestrict_iff' (zermeloEnum S ε hε hS) α hβ₂ hy).mp hmem₂ |>.1
  refine Classical.byContradiction fun hne => ?_
  have hβ₁Ord : β₁ ∈ ordinals := mem_ordinals_of_mem_ordinal α β₁ hα hβ₁α
  have hβ₂Ord : β₂ ∈ ordinals := mem_ordinals_of_mem_ordinal α β₂ hα hβ₂α
  rcases ordinals_are_comparable β₁ ((mem_ordinals_iff' β₁).mp hβ₁Ord)
      β₂ ((mem_ordinals_iff' β₂).mp hβ₂Ord) with h12 | heq | h21
  · have hnot₂ := hleast β₂ hβ₂α
    have hmemS := zermelo_enum_mem_S_of_not_exhausted S ε hε hS β₂ hβ₂Ord hnot₂
    have hyEq₂ : y = functionValue (zermeloEnum S ε hε hS) β₂ hβ₂
        (zermeloEnum_spec S ε hε hS).1.2
        ((zermeloEnum_spec S ε hε hS).2.symm ▸ hβ₂Ord) :=
      (functionValue_eq_of_mem (zermeloEnum S ε hε hS) β₂ y hβ₂ hy
        (zermeloEnum_spec S ε hε hS).1.2
        ((zermeloEnum_spec S ε hε hS).2.symm ▸ hβ₂Ord) hpair₂).symm
    have hyRan : y ∈ relationRange (relRestrict (zermeloEnum S ε hε hS) β₂) := by
      refine (mem_relationRange_iff' (relRestrict (zermeloEnum S ε hε hS) β₂) y).mpr
        ⟨β₁, hβ₁, hy, ?_⟩
      exact (mem_relRestrict_iff' (zermeloEnum S ε hε hS) β₂ hβ₁ hy).mpr ⟨hpair₁, h12⟩
    exact hmemS.2 (hyEq₂ ▸ hyRan)
  · exact hne heq
  · have hnot₁ := hleast β₁ hβ₁α
    have hmemS := zermelo_enum_mem_S_of_not_exhausted S ε hε hS β₁ hβ₁Ord hnot₁
    have hyEq₁ : y = functionValue (zermeloEnum S ε hε hS) β₁ hβ₁
        (zermeloEnum_spec S ε hε hS).1.2
        ((zermeloEnum_spec S ε hε hS).2.symm ▸ hβ₁Ord) :=
      (functionValue_eq_of_mem (zermeloEnum S ε hε hS) β₁ y hβ₁ hy
        (zermeloEnum_spec S ε hε hS).1.2
        ((zermeloEnum_spec S ε hε hS).2.symm ▸ hβ₁Ord) hpair₁).symm
    have hyRan : y ∈ relationRange (relRestrict (zermeloEnum S ε hε hS) β₁) := by
      refine (mem_relationRange_iff' (relRestrict (zermeloEnum S ε hε hS) β₁) y).mpr
        ⟨β₂, hβ₂, hy, ?_⟩
      exact (mem_relRestrict_iff' (zermeloEnum S ε hε hS) β₁ hβ₂ hy).mpr ⟨hpair₂, h21⟩
    exact hmemS.2 (hyEq₁ ▸ hyRan)

/-- Class of exhausted ordinals that lie in `hartogs(S)`. -/
def exhaustedInHartogsFormula (S ε : Class) (hε : IsGlobalChoiceFunction ε)
    (hS : IsElement S) (v : Fin 1 → Class) : Prop :=
  ∃ (hα : v 0 ∈ ordinals),
    v 0 ∈ hartogs S ∧ IsZermeloExhausted S ε hε hS (v 0) hα

theorem exhaustedInHartogsFormula_iff (S ε : Class) (hε : IsGlobalChoiceFunction ε)
    (hS : IsElement S) (α : Class) :
    exhaustedInHartogsFormula S ε hε hS (Fin.cases α Fin.elim0) ↔
      ∃ (hα : α ∈ ordinals),
        α ∈ hartogs S ∧ IsZermeloExhausted S ε hε hS α hα := by
  simp [exhaustedInHartogsFormula]

noncomputable def exhaustedInHartogs (S ε : Class) (hε : IsGlobalChoiceFunction ε)
    (hS : IsElement S) : Class :=
  Classical.choose
    (schemaOfClassComprehension (n := 0) (exhaustedInHartogsFormula S ε hε hS) Fin.elim0)

theorem mem_exhaustedInHartogs_iff (S ε : Class) (hε : IsGlobalChoiceFunction ε)
    (hS : IsElement S) (α : Class) :
    α ∈ exhaustedInHartogs S ε hε hS ↔
      exhaustedInHartogsFormula S ε hε hS (Fin.cases α Fin.elim0) ∧ IsElement α :=
  Classical.choose_spec
    (schemaOfClassComprehension (n := 0) (exhaustedInHartogsFormula S ε hε hS) Fin.elim0) α

theorem mem_exhaustedInHartogs_iff' (S ε : Class) (hε : IsGlobalChoiceFunction ε)
    (hS : IsElement S) (α : Class) :
    α ∈ exhaustedInHartogs S ε hε hS ↔
      ∃ (hα : α ∈ ordinals),
        α ∈ hartogs S ∧ IsZermeloExhausted S ε hε hS α hα := by
  rw [mem_exhaustedInHartogs_iff, exhaustedInHartogsFormula_iff]
  refine Iff.intro (fun h => h.1) (fun ⟨hα, hH, hexh⟩ =>
    ⟨⟨hα, hH, hexh⟩, mem_implies_isElement α ordinals hα⟩)

theorem exhaustedInHartogs_subset_ordinals (S ε : Class)
    (hε : IsGlobalChoiceFunction ε) (hS : IsElement S) :
    exhaustedInHartogs S ε hε hS ⊆ ordinals := by
  intro α hα
  rcases (mem_exhaustedInHartogs_iff' S ε hε hS α).mp hα with ⟨hOrd, _, _⟩
  exact hOrd

theorem zermelo_enum_restr_to_S (S ε : Class) (hε : IsGlobalChoiceFunction ε)
    (hS : IsElement S) (α : Class) (hα : α ∈ ordinals)
    (hleast : ∀ β (_hβ : β ∈ α),
      ¬ IsZermeloExhausted S ε hε hS β (mem_ordinals_of_mem_ordinal α β hα _hβ)) :
    IsFunctionFrom (zermeloEnumRestr S ε hε hS α) α S := by
  refine ⟨fun p hp => ?_, (zermelo_enum_restr_isFunctionFrom S ε hε hS α hα).2,
    zermelo_enum_restr_domain S ε hε hS α hα⟩
  rcases (mem_relRestrict_iff (zermeloEnum S ε hε hS) α p).mp hp with ⟨hform, _⟩
  rcases hform with ⟨β, y, hβ, hy, rfl, hpair, hβα⟩
  have hβOrd : β ∈ ordinals := mem_ordinals_of_mem_ordinal α β hα hβα
  have hnot := hleast β hβα
  have hyEq : y = functionValue (zermeloEnum S ε hε hS) β hβ
      (zermeloEnum_spec S ε hε hS).1.2
      ((zermeloEnum_spec S ε hε hS).2.symm ▸ hβOrd) :=
    (functionValue_eq_of_mem (zermeloEnum S ε hε hS) β y hβ hy
      (zermeloEnum_spec S ε hε hS).1.2
      ((zermeloEnum_spec S ε hε hS).2.symm ▸ hβOrd) hpair).symm
  have hyS := (zermelo_enum_mem_S_of_not_exhausted S ε hε hS β hβOrd hnot).1
  exact (mem_cartesianProduct_iff' α S _).mpr
    ⟨β, y, hβ, hy, rfl, hβα, hyEq ▸ hyS⟩

theorem zermelo_exhausted_surjective (S ε : Class)
    (hε : IsGlobalChoiceFunction ε) (hS : IsElement S)
    (α : Class) (hα : α ∈ ordinals)
    (hexh : IsZermeloExhausted S ε hε hS α hα) :
    S ⊆ relationRange (zermeloEnumRestr S ε hε hS α) := by
  intro x hxS
  have hrem := zermeloRemAt_eq S ε hε hS α hα
  have hxRem : x ∉ zermeloRemaining S (zermeloEnumRestr S ε hε hS α) := by
    have : x ∉ zermeloRemAt S ε hε hS α hα := hexh x
    simpa [hrem, zermeloEnumRestr] using this
  have hxRan : ¬ (x ∈ S ∧ x ∉ relationRange (zermeloEnumRestr S ε hε hS α)) := by
    intro h
    exact hxRem ((mem_zermeloRemaining_iff' S (zermeloEnumRestr S ε hε hS α) x).mpr h)
  exact Classical.not_not.mp (fun hxNotRan => hxRan ⟨hxS, hxNotRan⟩)

theorem hartogs_not_embeds_into_self {A : Class} (hA : IsElement A) :
    ¬ embedsInto (hartogs A) A := by
  intro hemb
  have hHOrd := hartogs_isOrdinal hA
  have hHmem : hartogs A ∈ ordinals := (mem_ordinals_iff' (hartogs A)).mpr hHOrd
  have hmemH : hartogs A ∈ hartogs A :=
    (mem_hartogs_iff' A (hartogs A)).mpr ⟨hHmem, hemb⟩
  exact not_mem_self_of_isOrdinal hHOrd hmemH

theorem exists_exhausted_in_hartogs (S ε : Class)
    (hε : IsGlobalChoiceFunction ε) (hS : IsElement S) :
    ∃ α, α ∈ exhaustedInHartogs S ε hε hS := by
  refine Classical.byContradiction fun hnone => ?_
  have hnone' : ∀ α, α ∉ exhaustedInHartogs S ε hε hS :=
    fun α hα => hnone ⟨α, hα⟩
  have hHOrd := hartogs_isOrdinal hS
  have hHmem : hartogs S ∈ ordinals := (mem_ordinals_iff' (hartogs S)).mpr hHOrd
  have hnotExh : ∀ β (_hβ : β ∈ hartogs S),
      ¬ IsZermeloExhausted S ε hε hS β ((mem_hartogs_iff' S β).mp _hβ |>.1) := by
    intro β hβH hexh
    have hβOrd := (mem_hartogs_iff' S β).mp hβH |>.1
    exact hnone' β ((mem_exhaustedInHartogs_iff' S ε hε hS β).mpr
      ⟨hβOrd, hβH, hexh⟩)
  have hinj : IsInjective (zermeloEnumRestr S ε hε hS (hartogs S)) :=
    zermelo_enum_inj_before_exhausted S ε hε hS (hartogs S) hHmem
      (fun β hβH => hnotExh β hβH)
  have hfun : IsFunctionFrom (zermeloEnumRestr S ε hε hS (hartogs S))
      (hartogs S) S :=
    zermelo_enum_restr_to_S S ε hε hS (hartogs S) hHmem
      (fun β hβH => hnotExh β hβH)
  have hemb : embedsInto (hartogs S) S :=
    ⟨zermeloEnumRestr S ε hε hS (hartogs S), hfun, hinj⟩
  exact hartogs_not_embeds_into_self hS hemb

theorem zermelo_range_eq_S (S ε : Class) (hε : IsGlobalChoiceFunction ε)
    (hS : IsElement S) (α : Class) (hα : α ∈ ordinals)
    (hexh : IsZermeloExhausted S ε hε hS α hα)
    (hleast : ∀ β (_hβ : β ∈ α),
      ¬ IsZermeloExhausted S ε hε hS β (mem_ordinals_of_mem_ordinal α β hα _hβ)) :
    relationRange (zermeloEnumRestr S ε hε hS α) = S := by
  apply extensionality
  intro x
  constructor
  · intro hx
    have hfun := zermelo_enum_restr_to_S S ε hε hS α hα hleast
    rcases (mem_relationRange_iff' (zermeloEnumRestr S ε hε hS α) x).mp hx with
      ⟨β, hβ, hx', hpair⟩
    rcases (mem_cartesianProduct_iff' α S _).mp (hfun.1 hpair) with
      ⟨β', x', hβ', hx'', heq, _, hxS⟩
    obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hβ hx' hβ' hx'').mp heq
    exact hxS
  · exact zermelo_exhausted_surjective S ε hε hS α hα hexh x

theorem zermelo_well_order_of_set {S ε : Class}
    (hS : IsElement S) (hε : IsGlobalChoiceFunction ε) :
    ∃ R, IsWellOrderingOn R S := by
  rcases exists_exhausted_in_hartogs S ε hε hS with ⟨α₀, hα₀⟩
  have hsub := exhaustedInHartogs_subset_ordinals S ε hε hS
  rcases ordinals_class_wellFounded hsub ⟨α₀, hα₀⟩ with ⟨α, hαExh, hmin⟩
  rcases (mem_exhaustedInHartogs_iff' S ε hε hS α).mp hαExh with ⟨hαOrd, hαH, hexh⟩
  have hαIsOrd : IsOrdinal α := (mem_ordinals_iff' α).mp hαOrd
  have hleast : ∀ β (_hβ : β ∈ α),
      ¬ IsZermeloExhausted S ε hε hS β (mem_ordinals_of_mem_ordinal α β hαOrd _hβ) := by
    intro β hβα hexhβ
    have hβOrd := mem_ordinals_of_mem_ordinal α β hαOrd hβα
    -- β ∈ α and α is least exhausted in hartogs; show β ∈ hartogs and exhausted ⇒ contradiction
    have hβH : β ∈ hartogs S := by
      -- hartogs is transitive
      exact hartogs_isTransitive S α hαH β hβα
    have hβExhMem : β ∈ exhaustedInHartogs S ε hε hS :=
      (mem_exhaustedInHartogs_iff' S ε hε hS β).mpr ⟨hβOrd, hβH, hexhβ⟩
    rcases hmin hβExhMem with hαβ | heq
    · exact not_mem_of_mem_isOrdinal hαIsOrd hβα hαβ
    · exact not_mem_self_of_isOrdinal hαIsOrd (heq ▸ hβα)
  have hinj := zermelo_enum_inj_before_exhausted S ε hε hS α hαOrd hleast
  have hfun := zermelo_enum_restr_to_S S ε hε hS α hαOrd hleast
  have hdom := zermelo_enum_restr_domain S ε hε hS α hαOrd
  have hranEq := zermelo_range_eq_S S ε hε hS α hαOrd hexh hleast
  have hWO := isWellOrderingOn_inducedWellOrder hαIsOrd hfun hinj hdom
  refine ⟨inducedWellOrder (zermeloEnumRestr S ε hε hS α), ?_⟩
  -- transport field from relationRange to S
  simpa [hranEq] using hWO

theorem well_order_power_set_from_well_ordered_set
    {X R : Class} (hX : IsElement X) (_hWO : IsWellOrderingOn R X)
    (ε : Class) (hε : IsGlobalChoiceFunction ε) :
    ∃ W, IsWellOrderingOn W (powerClass X) :=
  zermelo_well_order_of_set (isElement_powerClass X hX) hε

end MkLib
