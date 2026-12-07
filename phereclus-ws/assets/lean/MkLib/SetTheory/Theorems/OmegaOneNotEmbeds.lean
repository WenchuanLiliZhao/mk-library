/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/GgUE5hKvH6XMOTdkfLBQU
-/

import MkLib.SetTheory.Definitions.Ordinals.OmegaOne
import MkLib.SetTheory.Theorems.WellOrderPowerSetFromWellOrderedSet

namespace MkLib

theorem omegaOne_not_embedsInto_omega : ¬ embedsInto omegaOne omega :=
  hartogs_not_embeds_into_self isElement_omega

end MkLib
