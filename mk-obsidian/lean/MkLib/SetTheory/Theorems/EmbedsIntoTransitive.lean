/-
  mklib:link node=wiki-nodes/set-theory/embedding-is-transitive.md
-/

import MkLib.SetTheory.Definitions.Functions.FunctionFrom
import MkLib.SetTheory.Definitions.Functions.Injective
import MkLib.SetTheory.Theorems.RelationComposeInjective
import MkLib.SetTheory.Theorems.RelationComposeIsFunction

namespace MkLib

/-- If there is an injection from `X` to `Y` and from `Y` to `Z`, there is one from `X` to `Z`. In the note, `X` embeds into `Y`. -/
theorem exists_injection_trans {X Y Z : Class}
    (hXY : ∃ f, IsFunctionFrom f X Y ∧ IsInjective f)
    (hYZ : ∃ g, IsFunctionFrom g Y Z ∧ IsInjective g) :
    ∃ f, IsFunctionFrom f X Z ∧ IsInjective f := by
  rcases hXY with ⟨f, hfXY, hfInj⟩
  rcases hYZ with ⟨g, hgYZ, hgInj⟩
  refine ⟨relationCompose f g (isRelation f X Y hfXY.1) (isRelation g Y Z hgYZ.1),
    isFunctionFrom_relationCompose hfXY hgYZ,
    isInjective_relationCompose hfInj hgInj⟩

end MkLib
