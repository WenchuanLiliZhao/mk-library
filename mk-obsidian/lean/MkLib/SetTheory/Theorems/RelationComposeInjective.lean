/-
  mklib:link node=wiki-nodes/set-theory/composition-preserves-injectivity.md
-/

import MkLib.SetTheory.Definitions.Functions.FunctionValue
import MkLib.SetTheory.Definitions.Functions.Injective
import MkLib.SetTheory.Definitions.Relations.RelationCompose
import MkLib.SetTheory.Definitions.Relations.RelationDomain
import MkLib.SetTheory.Theorems.RelationComposeIsFunction

namespace MkLib

theorem isInjective_relationCompose {f g : Class} (hf : IsInjective f) (hg : IsInjective g) :
    IsInjective (relationCompose f g hf.1.1 hg.1.1) := by
  have hcomp : IsFunction (relationCompose f g hf.1.1 hg.1.1) :=
    isFunction_relationCompose hf.1 hg.1
  refine ⟨hcomp, ?_⟩
  intro _ x x' hx hx' hxdom hx'dom hval
  obtain ⟨hz, hxz⟩ :=
    mem_functionValue_iff (relationCompose f g hf.1.1 hg.1.1) hcomp.1 x hx hcomp hxdom
  obtain ⟨hz', hxz'⟩ :=
    mem_functionValue_iff (relationCompose f g hf.1.1 hg.1.1) hcomp.1 x' hx' hcomp hx'dom
  let z := functionValue (relationCompose f g hf.1.1 hg.1.1) hcomp.1 x hx hcomp hxdom
  let z' := functionValue (relationCompose f g hf.1.1 hg.1.1) hcomp.1 x' hx' hcomp hx'dom
  have hzz : z = z' := hval
  rcases (mem_relationCompose_iff'' f g hf.1.1 hg.1.1 hx hz).mp hxz with ⟨y, hy, hxy, hyz⟩
  rcases (mem_relationCompose_iff'' f g hf.1.1 hg.1.1 hx' hz').mp hxz' with ⟨y', hy', hxy', hyz'⟩
  have hxdomf : x ∈ relationDomain f hf.1.1 :=
    (mem_relationDomain_iff' f hf.1.1 x).mpr ⟨y, hx, hy, hxy⟩
  have hx'domf : x' ∈ relationDomain f hf.1.1 :=
    (mem_relationDomain_iff' f hf.1.1 x').mpr ⟨y', hx', hy', hxy'⟩
  have hyfx : functionValue f hf.1.1 x hx hf.1 hxdomf = y :=
    functionValue_eq_of_mem f x y hx hy hf.1.1 hf.1 hxdomf hxy
  have hyfx' : functionValue f hf.1.1 x' hx' hf.1 hx'domf = y' :=
    functionValue_eq_of_mem f x' y' hx' hy' hf.1.1 hf.1 hx'domf hxy'
  have hydomg : y ∈ relationDomain g hg.1.1 :=
    (mem_relationDomain_iff' g hg.1.1 y).mpr ⟨z, hy, hz, hyz⟩
  have hydomg' : y' ∈ relationDomain g hg.1.1 :=
    (mem_relationDomain_iff' g hg.1.1 y').mpr ⟨z', hy', hz', hyz'⟩
  have hzgy : functionValue g hg.1.1 y hy hg.1 hydomg = z :=
    functionValue_eq_of_mem g y z hy hz hg.1.1 hg.1 hydomg hyz
  have hzgy' : functionValue g hg.1.1 y' hy' hg.1 hydomg' = z' :=
    functionValue_eq_of_mem g y' z' hy' hz' hg.1.1 hg.1 hydomg' hyz'
  have hgy :
      functionValue g hg.1.1 y hy hg.1 hydomg =
        functionValue g hg.1.1 y' hy' hg.1 hydomg' := by
    rw [hzgy, hzgy', hzz]
  have hyy : y = y' := hg.2 hg.1 hy hy' hydomg hydomg' hgy
  exact hf.2 hf.1 hx hx' hxdomf hx'domf (hyfx.trans (hyy.trans hyfx'.symm))

end MkLib
