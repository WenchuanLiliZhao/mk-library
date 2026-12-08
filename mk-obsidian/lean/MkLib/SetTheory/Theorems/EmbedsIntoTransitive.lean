/-
  mklib:link node=wiki-nodes/set-theory/embedding-is-transitive.md
-/

import MkLib.SetTheory.Definitions.Functions.EmbedsInto
import MkLib.SetTheory.Theorems.RelationComposeInjective
import MkLib.SetTheory.Theorems.RelationComposeIsFunction

namespace MkLib

theorem embedsInto_trans {X Y Z : Class} (hXY : embedsInto X Y) (hYZ : embedsInto Y Z) :
    embedsInto X Z := by
  rcases hXY with ⟨f, hfXY, hfInj⟩
  rcases hYZ with ⟨g, hgYZ, hgInj⟩
  refine ⟨relationCompose f g (isRelation f X Y hfXY.1) (isRelation g Y Z hgYZ.1),
    isFunctionFrom_relationCompose hfXY hgYZ,
    isInjective_relationCompose hfInj hgInj⟩

end MkLib
