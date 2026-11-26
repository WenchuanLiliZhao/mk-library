/-
  Trusted-base audit for the MkLib library (.agents/rules/user/lean-trusted-base.md §§ 1–3).

  Run from `assets/lean/` after `lake build`:

    lake env lean --run <this file> <draft|final> <trusted-axioms.txt> <Module> ...

  Checks every constant defined in a module whose root is `MkLib`:
  * axioms it depends on (`collectAxioms`, as `#print axioms`) are whitelisted;
  * `sorryAx` occurs only in proofs (draft) or nowhere (final);
  * no undeclared `axiom`, no `unsafe` / `partial`, no `implemented_by` / `extern`;
  * every constant is re-accepted by the kernel (`Environment.replay`).

  Exit code 0 means no violation; 1 means at least one; 2 means usage error.
-/
import Lean

open Lean

def coreAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

structure Whitelist where
  allowed : NameSet := {}
  derivable : Array (Name × String) := #[]

def parseWhitelist (path : System.FilePath) : IO Whitelist := do
  let mut wl : Whitelist := {}
  for line in (← IO.FS.readFile path).splitOn "\n" do
    let parts := line.splitOn "#"
    let body := parts.head!.trim
    if body.isEmpty then continue
    let name := body.toName
    wl := { wl with allowed := wl.allowed.insert name }
    let comment := ("#".intercalate parts.tail).trim
    if comment.startsWith "derivable" then
      wl := { wl with derivable := wl.derivable.push (name, comment) }
  return wl

def axiomsOf (env : Environment) (c : Name) : Array Name :=
  (((CollectAxioms.collect c).run env).run {}).2.axioms

def usesSorry (e : Expr) : Bool :=
  e.getUsedConstants.contains ``sorryAx

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

/-- `sorry` in the body of a definition stands for data, not for a proof. -/
def bodyUsesSorry : ConstantInfo → Bool
  | .defnInfo v => usesSorry v.value
  | .opaqueInfo v => usesSorry v.value
  | _ => false

def sortStrings (xs : Array String) : Array String :=
  xs.qsort (fun a b => decide (a < b))

/--
  Replay one module's constants through the kernel on top of that module's own imports,
  as `lean4checker` does. Replaying the whole library into one environment is not possible:
  `private` declarations of different modules can collide there.
-/
unsafe def replayModule (mod : Name) (data : ModuleData) : IO (Option String) := do
  let base ← importModules data.imports {}
  let mut consts : Std.HashMap Name ConstantInfo := {}
  for ci in data.constants do
    consts := consts.insert ci.name ci
  let mut err : Option String := none
  try
    discard <| base.replay consts
  catch e =>
    err := some s!"{mod}: {e}"
  base.freeRegions
  return err

unsafe def audit (draft : Bool) (wl : Whitelist) (mods : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules (mods.toArray.map fun m => ({ module := m.toName } : Import)) {}

  let modName (idx : ModuleIdx) : Name := env.header.moduleNames[idx.toNat]!
  let isProjectModule (m : Name) : Bool := m.getRoot == `MkLib
  let origin (n : Name) : String :=
    match env.getModuleIdxFor? n with
    | some idx => toString (modName idx)
    | none => "?"

  let mut project : Std.HashMap Name ConstantInfo := {}
  for (n, ci) in env.constants.map₁.toList do
    if let some idx := env.getModuleIdxFor? n then
      if isProjectModule (modName idx) then
        project := project.insert n ci

  let mut violations : Array String := #[]
  let mut drafts : Array String := #[]
  let mut declaredAxioms : NameSet := {}

  for (n, ci) in project.toList do
    let at_ := origin n
    if let .axiomInfo _ := ci then
      declaredAxioms := declaredAxioms.insert n
      unless wl.allowed.contains n do
        violations := violations.push s!"[axiom] {n} ({at_}): axiom not on the whitelist"
    -- `notation` and `macro_rules` make the compiler emit internal unsafe helpers
    -- (`._cstage1`, `._cstage2`); a user-written `unsafe` has a public name,
    -- and the text check in trust-audit.sh rejects the keyword itself.
    -- `partial def f` leaves `f` as a safe opaque and marks only the internal `f._unsafe_rec`.
    if ci.isUnsafe && !n.isInternal then
      violations := violations.push s!"[unsafe] {n} ({at_})"
    if ci.isPartial then
      violations := violations.push s!"[partial] {n} ({at_})"
    if (Compiler.getImplementedBy? env n).isSome then
      violations := violations.push s!"[implemented_by] {n} ({at_})"
    if isExtern env n then
      violations := violations.push s!"[extern] {n} ({at_})"
    if usesSorry ci.type then
      violations := violations.push s!"[sorry-in-statement] {n} ({at_}): sorry in the type of a {kindOf ci}"
    if bodyUsesSorry ci then
      violations := violations.push s!"[sorry-in-definition] {n} ({at_}): sorry in the body of a {kindOf ci}"
    -- The kernel forbids safe declarations from referring to unsafe ones, so axioms reached
    -- only through unsafe compiler IR (`lcProof`, `lcUnreachable` in `._cstage*`) cannot
    -- support any theorem.
    if ci.isUnsafe then continue
    for a in axiomsOf env n do
      if a == ``sorryAx then
        unless n.isInternal do
          if draft then
            drafts := drafts.push s!"{n} ({at_})"
          else
            violations := violations.push s!"[sorry] {n} ({at_}): depends on sorryAx"
      else if !wl.allowed.contains a then
        violations := violations.push s!"[axiom-use] {n} ({at_}): depends on non-whitelisted axiom {a}"

  -- Kernel replay, module by module.
  let mut replayed := 0
  let mut replayFailures := 0
  for h : idx in [0:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[idx]
    if isProjectModule mod then
      if let some data := env.header.moduleData[idx]? then
        replayed := replayed + 1
        if let some e ← replayModule mod data then
          replayFailures := replayFailures + 1
          violations := violations.push s!"[replay] kernel rejected {e}"

  IO.println s!"trust-audit (lean): mode={if draft then "draft" else "final"}, modules={mods.length}, project constants={project.size}"
  IO.println s!"  declared axioms: {declaredAxioms.toList.length}; kernel replay: {replayed - replayFailures}/{replayed} modules accepted"
  for (n, why) in wl.derivable do
    if declaredAxioms.contains n then
      IO.println s!"  WARN derivable axiom kept on the whitelist: {n} — {why}"
  for n in wl.allowed.toList do
    unless declaredAxioms.contains n || coreAxioms.contains n do
      IO.println s!"  WARN whitelisted name is not declared as an axiom in MkLib: {n}"
  unless drafts.isEmpty do
    IO.println s!"  draft: {drafts.size} declaration(s) still depend on sorryAx (allowed in draft mode only):"
    for d in sortStrings drafts do
      IO.println s!"    - {d}"
  if violations.isEmpty then
    IO.println "  RESULT: no violations"
    return 0
  IO.println s!"  RESULT: {violations.size} violation(s)"
  for v in sortStrings violations do
    IO.println s!"    - {v}"
  return 1

unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | mode :: wlPath :: mods@(_ :: _) =>
    unless mode == "draft" || mode == "final" do
      IO.eprintln s!"unknown mode {mode}"
      return 2
    let wl ← parseWhitelist wlPath
    for a in coreAxioms do
      unless wl.allowed.contains a do
        IO.eprintln s!"whitelist is missing core axiom {a}"
        return 2
    audit (mode == "draft") wl mods
  | _ =>
    IO.eprintln "usage: lean --run TrustAudit.lean <draft|final> <trusted-axioms.txt> <Module> ..."
    return 2
