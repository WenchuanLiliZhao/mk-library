/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/BCPpy0JdIskZSys_Q8V2V

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Numbers.NaturalNumber

namespace MkLib

/--
  Principle of mathematical induction on $\mathbb{N}$.

  Matches Lemma ``mathematical induction'' in `the theory-node`.
-/
theorem mathematical_induction {P : Class → Prop} (h0 : P ∅)
    (hs : ∀ n (hn : n ∈ naturalNumbers), P n → P (succMk n (isElement_of_mem_naturalNumbers hn))) :
    ∀ n (_ : n ∈ naturalNumbers), P n :=
  natural_induction h0 hs

end MkLib
