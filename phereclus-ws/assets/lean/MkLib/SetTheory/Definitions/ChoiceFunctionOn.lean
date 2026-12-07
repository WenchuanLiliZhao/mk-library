/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/Pjt5Tyki71QuFj-kT6Kh3

  Coverage failed. IsChoiceFunctionOn requires f to be a function from the power class of X
  without the empty class to the universe. The node does not state that domain. The node assumes
  X is a set. IsChoiceFunctionOn does not require that X is an element. The coverage review is
  stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Classes.Complement
import MkLib.SetTheory.Definitions.Classes.EmptyClass
import MkLib.SetTheory.Definitions.Functions.FunctionFrom
import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Definitions.Classes.PowerClass
import MkLib.SetTheory.Definitions.Classes.UniversalClass
import MkLib.MemImpliesIsElement
import MkLib.SetTheory.Definitions.GlobalChoiceFunction

namespace MkLib

/--
  Domain of a choice function on a set $X$: $\power{X} \setminus \class{\emptyset}$.
-/
noncomputable def setChoiceDomain (X : Class) : Class :=
  powerClass X \ singletonEmptyClass

theorem mem_setChoiceDomain_iff (X A : Class) :
    A ∈ setChoiceDomain X ↔ A ∈ powerClass X ∧ A ∉ singletonEmptyClass := by
  simpa [setChoiceDomain] using mem_sdiff_iff' (powerClass X) singletonEmptyClass A

theorem mem_powerClass_of_mem_setChoiceDomain {X A : Class}
    (hA : A ∈ setChoiceDomain X) : A ∈ powerClass X :=
  (mem_setChoiceDomain_iff X A).mp hA |>.1

theorem isElement_of_mem_setChoiceDomain {X A : Class}
    (hA : A ∈ setChoiceDomain X) : IsElement A :=
  (mem_powerClass_iff' X A).mp (mem_powerClass_of_mem_setChoiceDomain hA) |>.1

theorem subset_of_mem_setChoiceDomain {X A : Class}
    (hA : A ∈ setChoiceDomain X) : A ⊆ X :=
  (mem_powerClass_iff' X A).mp (mem_powerClass_of_mem_setChoiceDomain hA) |>.2

theorem not_empty_of_mem_setChoiceDomain {X A : Class}
    (hA : A ∈ setChoiceDomain X) : A ∉ singletonEmptyClass :=
  (mem_setChoiceDomain_iff X A).mp hA |>.2

/--
  A choice function on a set $X$ is a function $f$ with
  $\dom(f) = \power{X} \setminus \class{\emptyset}$ and $f(A) \in A$ for all $A$ in the domain.
-/
def IsChoiceFunctionOn (X f : Class) : Prop :=
  IsFunctionFrom f (setChoiceDomain X) universeClass ∧
    ∀ ⦃A⦄ (hAdom : A ∈ setChoiceDomain X),
      ∃ y, ∃ (hy : IsElement y),
        orderedPair A y (isElement_of_mem_setChoiceDomain hAdom) hy ∈ f ∧
          y ∈ A

end MkLib
