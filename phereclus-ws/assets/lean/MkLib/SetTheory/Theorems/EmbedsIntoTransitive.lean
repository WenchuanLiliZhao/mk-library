/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/u83s3yGtwSKsruP4i2LNX

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Functions.EmbedsInto
import MkLib.SetTheory.Theorems.RelationComposeInjective
import MkLib.SetTheory.Theorems.RelationComposeIsFunction

namespace MkLib

theorem embedsInto_trans {X Y Z : Class} (hXY : embedsInto X Y) (hYZ : embedsInto Y Z) :
    embedsInto X Z := by
  rcases hXY with ⟨f, hfXY, hfInj⟩
  rcases hYZ with ⟨g, hgYZ, hgInj⟩
  refine ⟨relationCompose f g, isFunctionFrom_relationCompose hfXY hgYZ,
    isInjective_relationCompose hfInj hgInj⟩

end MkLib
