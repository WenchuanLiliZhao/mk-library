/-
  mklib:link node=OOmU2-javcTjXeumC1sWZ/VrO9-vA5NyBZMmJxa0AJt
-/

import MkLib.SetTheory.Definitions.Functions.FunctionFromInto
import MkLib.SetTheory.Definitions.Functions.Injective
import MkLib.SetTheory.Definitions.Functions.Surjective

namespace MkLib

/--
  `A` is **Dedekind infinite** iff there is an injection `f : A → A` which is not surjective onto `A`
  (equivalently: `f[A] ⊊ A` for sets).
-/
abbrev IsDedekindInfinite (A : Class) : Prop :=
  ∃ f, IsFunctionFromInto f A A ∧ IsInjective f ∧ ¬IsSurjectiveOnto f A

end MkLib
