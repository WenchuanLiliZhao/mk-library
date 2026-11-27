/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/fL1BAzSSdhndTmiyW6283
-/

import MkLib.SetTheory.Definitions.Classes.ClassUnion
import MkLib.SetTheory.Axioms.Pairing
import MkLib.SetTheory.Axioms.Union

namespace MkLib

/-- If $X$ and $Y$ are elements, then $X \cup Y$ is an element. -/
theorem isElement_binaryUnion (X Y : Class) (hX : IsElement X) (hY : IsElement Y) :
    IsElement (binaryUnion X Y) := by
  have hpair : IsElement (pairClass X Y) :=
    isElement_pairClass X Y hX hY
  simpa [binaryUnion] using isElement_classUnion (pairClass X Y) hpair

end MkLib
