/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/E8tT96bNhqh-yNDybgstO

  Coverage failed. IsGlobalChoiceFunction requires the choice operation to be a function from
  the universe without the empty class to the universe. The node does not state that it is a
  function from that domain. The coverage review is stale: the statement changed since the
  review.
-/

import MkLib.SetTheory.Definitions.Classes.Complement
import MkLib.SetTheory.Definitions.Classes.EmptyClass
import MkLib.SetTheory.Definitions.Functions.FunctionFrom
import MkLib.SetTheory.Definitions.PairsAndProducts.OrderedPair
import MkLib.SetTheory.Definitions.PairsAndProducts.PairClass
import MkLib.SetTheory.Definitions.Classes.UniversalClass

namespace MkLib

/--
  The singleton class $\class{\emptyset}$.
-/
noncomputable def singletonEmptyClass : Class :=
  pairClass emptyClass emptyClass

/--
  The domain of a global choice function: $\universe \setminus \class{\emptyset}$.
-/
noncomputable def globalChoiceDomain : Class :=
  universeClass \ singletonEmptyClass

theorem mem_globalChoiceDomain_iff (x : Class) :
    x ∈ globalChoiceDomain ↔ x ∈ universeClass ∧ x ∉ singletonEmptyClass := by
  simpa [globalChoiceDomain] using mem_sdiff_iff' universeClass singletonEmptyClass x

theorem mem_universe_of_mem_globalChoiceDomain {x : Class} (hxdom : x ∈ globalChoiceDomain) :
    x ∈ universeClass :=
  (mem_globalChoiceDomain_iff x).mp hxdom |>.1

theorem isElement_of_mem_globalChoiceDomain {x : Class} (hxdom : x ∈ globalChoiceDomain) :
    IsElement x :=
  (mem_universeClass_iff_isElement x).mp (mem_universe_of_mem_globalChoiceDomain hxdom)

/--
  A global choice function is a function $\varepsilon$ with
  $\dom(\varepsilon) = \universe \setminus \class{\emptyset}$ and $\varepsilon(x) \in x$ for all $x$ in the domain.
-/
def IsGlobalChoiceFunction (ε : Class) : Prop :=
  IsFunctionFrom ε globalChoiceDomain universeClass ∧
    ∀ ⦃x⦄ (hxdom : x ∈ globalChoiceDomain),
      ∃ y, ∃ (hy : IsElement y),
        orderedPair x y (isElement_of_mem_globalChoiceDomain hxdom) hy ∈ ε ∧
          y ∈ x

end MkLib
