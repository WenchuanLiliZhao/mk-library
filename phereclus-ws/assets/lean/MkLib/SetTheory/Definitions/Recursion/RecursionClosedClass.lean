/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/l2VmMXC57SO3yMuwuwLD4

  Coverage failed. The node assumes f and g are functions. IsRecursionClosed takes arbitrary
  classes. Clause (ii) writes the pair with f(x). Lean states membership of a pair whenever the
  pair belongs to f and the output lies in Y. Clause (iii) concludes membership of the successor
  pair from the predecessor pair alone. Lean also requires a witness in g and concludes
  membership for every such output. The coverage review is stale: the statement changed since
  the review.
-/

import MkLib.SetTheory.Definitions.Functions.FunctionFromInto
import MkLib.SetTheory.Definitions.Relations.RelationFrom
import MkLib.SetTheory.Definitions.Recursion.PrimRecEncoding

namespace MkLib

/--
  `H` is recursion-closed for `(f,g)` when:
  1. `H` is a relation from `ℕ×X` to `Y`;
  2. if `(x,y) ∈ f` then `⟨⟨0,x⟩,y⟩ ∈ H`;
  3. if `⟨⟨n,x⟩,y⟩ ∈ H` and `(⟨n,⟨x,y⟩⟩,w) ∈ g` then `⟨⟨n⁺,x⟩,w⟩ ∈ H`.

  Matches Definition ``recursion-closed class'' in `the theory-node`.
-/
def IsRecursionClosed (X Y f g H : Class) : Prop :=
  IsRelationFrom H (nXProduct X) Y ∧
  (∀ (x : Class) (hX : x ∈ X) (y : Class) (hY : y ∈ Y),
      memRelPair f x y (mem_implies_isElement x X hX) (mem_implies_isElement y Y hY) →
        memPrimRecGraph H X Y emptyClass x y emptyClass_mem_naturalNumbers hX hY) ∧
  (∀ (n : Class) (hn : n ∈ naturalNumbers) (x : Class) (hX : x ∈ X) (y : Class) (hY : y ∈ Y),
      memPrimRecGraph H X Y n x y hn hX hY →
        ∀ (w : Class) (hW : w ∈ Y),
          memRelPair g (nxyTriple X Y n x y hn hX hY) w
              (isElement_nxyTriple X Y n x y hn hX hY) (mem_implies_isElement w Y hW) →
            memPrimRecGraph H X Y (succMk n (isElement_of_mem_naturalNumbers hn)) x w
              (succMk_mem_naturalNumbers hn) hX hW)

end MkLib
