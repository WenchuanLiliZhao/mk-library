/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/hXQv2OceIEyGbEVBjCciv

  The coverage review is stale: the statement changed since the review.
-/

import MkLib.SetTheory.Definitions.Functions.Injective
import MkLib.SetTheory.Definitions.Relations.RelationCompose
import MkLib.SetTheory.Theorems.OrderedPairCharacterization

namespace MkLib

theorem isInjective_relationCompose {f g : Class} (hf : IsInjective f) (hg : IsInjective g) :
    IsInjective (relationCompose f g) := by
  intro x x' z hx hx' hz hxz hxz'
  rcases (mem_relationCompose_iff'' f g hx hz).mp hxz with ⟨y, hy, hxy, hyz⟩
  rcases (mem_relationCompose_iff'' f g hx' hz).mp hxz' with ⟨y', hy', hxy', hyz'⟩
  have hyeq : y = y' := hg hy hy' hz hyz hyz'
  subst hyeq
  exact hf hx hx' hy hxy hxy'

end MkLib
