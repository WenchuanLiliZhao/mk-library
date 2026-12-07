/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/Gf1xe-iV2Cz1clpYr6Pte

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Classes.EmptyClass
import MkLib.SetTheory.Definitions.Recursion.SuccessorFunction

namespace MkLib

/--
  Axiom of Infinity: there exists an element that is inductive.

  Matches Axiom ``infinity'' in `the theory-node`.
-/
axiom infinity :
    ∃ (I : Class),
      IsElement I ∧
      ∅ ∈ I ∧
      (∀ (x : Class) (xI : x ∈ I),
        succMk x (mem_implies_isElement x I xI) ∈ I)

end MkLib
