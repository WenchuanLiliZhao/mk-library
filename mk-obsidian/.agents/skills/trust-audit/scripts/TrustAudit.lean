/-
  Trusted-base audit for the MkLib library (.agents/rules/lean-trusted-base.md §§ 1–3).

  Run from `lean/` after `lake build`:

    lake env lean --run <this file> <draft|final> <trusted-axioms.txt> <Module> ...

  Checks every constant defined in a module whose root is `MkLib`:
  * axioms it depends on (`collectAxioms`, as `#print axioms`) are whitelisted;
  * `sorryAx` occurs only in proofs (draft) or nowhere (final);
  * no undeclared `axiom`, no `unsafe` / `partial`, no `implemented_by` / `extern`;
  * every constant is re-accepted by the kernel (`Environment.replay`);
  * every declaration uses the logic and nothing else (`LogicOnly`, § The logic only): its
    parameters, its quantifiers, and its value type range over classes, propositions, and the
    schema's encoding; it uses no data constant of Lean outside a short list; and it applies
    `Classical.choose` only to an instance of comprehension or to the existence of a function's value.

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

/-!
  The logic only (.agents/rules/lean-trusted-base.md § The logic only). Lean supplies the
  classical logic and nothing else, so a declaration of the library may not draw on Lean's
  mathematics: its natural numbers, its data types, its choice functions, or quantification
  over predicates of classes. The check reads the elaborated terms, so a renaming or a
  notation does not hide a use.
-/
namespace LogicOnly

open Meta

def classN : Name := `MkLib.Class

def descriptionWitnesses : List Name :=
  [`MkLib.schemaOfClassComprehension, `MkLib.exists_output_of_mem_relationDomain]

/-- Non-propositional constants outside the library that a declaration may use: the
  connectives and term formers of the logic, the `Fin` encoding of the comprehension schema,
  and the notation classes. -/
def allowedData : List Name :=
  [``Not, ``Ne, ``id, ``letFun, ``Eq.mp, ``Eq.mpr, ``Eq.ndrec, ``cast, ``absurd, ``False.elim,
   ``rfl, ``ite, ``dite, ``Classical.propDecidable,
   ``Fin, ``Fin.cases, ``Fin.elim0, ``Fin.instOfNat, ``Nat, ``OfNat.ofNat, ``instOfNatNat,
   ``HAdd.hAdd, ``instHAdd, ``instAddNat, ``Zero.ofOfNat0,
   ``Membership, ``Membership.mem, ``Membership.mk, ``Union, ``Union.union, ``Union.mk,
   ``Inter, ``Inter.inter, ``Inter.mk, ``SDiff, ``SDiff.sdiff, ``SDiff.mk]

/-- Classes whose instances on `Class` supply the notation `∈`, `∪`, `∩`, `\`. -/
def notationClasses : List Name := [``Membership, ``Union, ``Inter, ``SDiff]

/-- Axioms of Lean a declaration may cite directly. `Classical.choice` enters only through
  the theorems of `Classical`, whose statements are propositions. -/
def allowedAxioms : List Name := [``propext, ``Quot.sound]

def existsFamily : List Name :=
  [``Exists, ``Exists.intro, ``Exists.casesOn, ``Exists.elim, ``Exists.rec]

def isClass (t : Expr) : Bool := t.consumeMData.isConstOf classN

def isFin (t : Expr) : Bool := t.consumeMData.isAppOfArity ``Fin 1

/-- `Fin k → Class`, the parameter vector of the comprehension schema. -/
def isParams (t : Expr) : Bool :=
  match t.consumeMData with
  | .forallE _ d b _ => isFin d && !b.hasLooseBVars && isClass b
  | _ => false

/-- `Class → … → Class → Prop` or `… → Class`: a formula or a term with free class variables,
  admitted only as a parameter of a declaration, which is then a schema. -/
partial def isSchematic (t : Expr) : Bool :=
  match t.consumeMData with
  | .forallE _ d b _ => isClass d && !b.hasLooseBVars && isSchematic b
  | .sort .zero => true
  | e => isClass e

def isPropInductive (env : Environment) (n : Name) : Bool :=
  match env.find? n with
  | some (.inductInfo v) => v.type.getForallBody.isProp
  | _ => false

structure Ctx where
  decl : Name
  metaConsts : NameSet
  requested : NameSet

abbrev M := ReaderT Ctx (StateRefT (Array String) MetaM)

def report (msg : String) : M Unit := do
  modify (·.push s!"[logic] {(← read).decl}: {msg}")

/-- `P₁ → … → Pₖ → Sort u` with every `Pᵢ` a proposition: a predicate on proofs, such as the
  motive of an elimination of `∧` or `∃`. By proof irrelevance it carries no data. -/
partial def isProofMotive (t : Expr) : MetaM Bool := do
  match t.consumeMData with
  | .forallE n d b bi =>
    if !(← isProp d) then return false
    withLocalDecl n bi d fun x => isProofMotive (b.instantiate1 x)
  | .sort _ => return true
  | _ => return false

/-- Whether a binder of type `t` ranges over classes, proofs, propositions, or the schema's
  encoding; a parameter may also be a formula or a term. -/
def binderOk (t : Expr) (parameter : Bool) : MetaM Bool := do
  if isClass t || isFin t || isParams t || t.consumeMData.isProp then return true
  if parameter && isSchematic t then return true
  if ← isProp t then return true
  match t.consumeMData with
  | .forallE .. => isProofMotive t
  | _ => return false

partial def lambdaBody : Expr → Expr
  | .lam _ _ b _ => lambdaBody b
  | .mdata _ b => lambdaBody b
  | e => e

/-- The head of a witness, looking through the auxiliary theorems into which the elaborator
  abstracts the proofs nested in a definition. -/
partial def witnessHead (env : Environment) (e : Expr) (fuel : Nat := 4) : Option Name :=
  match e.getAppFn.consumeMData with
  | .const n _ =>
    if descriptionWitnesses.contains n then some n
    else match fuel, env.find? n with
      | fuel + 1, some (.thmInfo v) =>
        if n.isInternal then witnessHead env (lambdaBody v.value) fuel else none
      | _, _ => none
  | _ => none

/-- A library module: its root is `MkLib`, or it was named on the command line, as the self-test
  module of `trust-audit.sh` is. -/
def isLibraryModule (requested : NameSet) (m : Name) : Bool :=
  m.getRoot == `MkLib || requested.contains m

def isLibraryConst (env : Environment) (requested : NameSet) (c : Name) : Bool :=
  match env.getModuleIdxFor? c with
  | some idx => isLibraryModule requested env.header.moduleNames[idx.toNat]!
  | none => false

def checkConst (c : Name) (args : Array Expr) : M Unit := do
  let env ← getEnv
  if (← read).metaConsts.contains c then
    report s!"refers to the meta-level constant {c}"
    return
  if c == ``Classical.choose || c == ``Classical.choose_spec then
    if h : args.size ≥ 3 then
      unless isClass args[0] do report s!"{c} over {← ppExpr args[0]}, not over classes"
      if (witnessHead env args[2]).isNone then
        report s!"{c} on a witness other than a comprehension instance or a function value"
    else report s!"{c} not fully applied"
    return
  if isLibraryConst env (← read).requested c then return
  match env.find? c with
  | some (.thmInfo _) => pure ()
  | some (.axiomInfo _) =>
    unless allowedAxioms.contains c do report s!"uses the axiom {c} directly"
  | some (.inductInfo _) =>
    unless isPropInductive env c || allowedData.contains c do report s!"uses the type {c}"
  | some (.ctorInfo v) =>
    unless isPropInductive env v.induct || allowedData.contains c do
      report s!"uses the constructor {c}"
  | some (.recInfo _) =>
    unless isPropInductive env c.getPrefix do report s!"uses the recursor {c}"
  | some _ =>
    unless allowedData.contains c || (isAuxRecursor env c && isPropInductive env c.getPrefix) do
      report s!"uses the definition {c}"
  | none => report s!"uses the unknown constant {c}"

partial def visit (e : Expr) : M Unit := do
  match e with
  | .forallE n d b bi =>
    visit d
    unless ← binderOk d false do report s!"quantifies over {← ppExpr d}"
    withLocalDecl n bi d fun x => visit (b.instantiate1 x)
  | .lam n d b bi =>
    visit d
    withLocalDecl n bi d fun x => visit (b.instantiate1 x)
  | .letE n t v b _ =>
    visit t; visit v
    withLetDecl n t v fun x => visit (b.instantiate1 x)
  | .app .. =>
    let f := e.getAppFn.consumeMData
    let args := e.getAppArgs
    if let .const c _ := f then
      checkConst c args
      if existsFamily.contains c then
        if h : 0 < args.size then
          unless isClass args[0] || (← isProp args[0]) do report s!"∃ over {← ppExpr args[0]}"
    else visit f
    args.forM visit
  | .const c _ => checkConst c #[]
  | .mdata _ b => visit b
  | .proj _ _ b => visit b
  | _ => pure ()

/-- The leading binders of a declaration's type are its parameters; the rest is its value type. -/
partial def visitType (t : Expr) : M Unit := do
  match t with
  | .forallE n d b bi =>
    visit d
    unless ← binderOk d true do report s!"has a parameter ranging over {← ppExpr d}"
    withLocalDecl n bi d fun x => visitType (b.instantiate1 x)
  | .mdata _ b => visitType b
  | _ =>
    visit t
    let notationClass := notationClasses.any (t.consumeMData.isAppOf ·)
    unless isClass t || t.consumeMData.isProp || notationClass || (← isProp t) do
      report s!"has the value type {← ppExpr t}"

/-- How a constant of a library module is treated. -/
inductive Disposition where
  /-- Scanned. -/
  | scan
  /-- Not scanned, and may be referred to: axioms (judged by the whitelist), equation lemmas
    of allowed constants, and the eliminators of propositional inductives. -/
  | logic
  /-- Not scanned, and may not be referred to: notation machinery, compiler helpers, and the
    `noConfusion` constructions of inductives. -/
  | meta

/-- `c.eq_n` or `c.eq_def` for an allowed constant `c` such as `Fin.cases`, which Lean generates
  in a library module when a proof unfolds `c`. Its statement must be an equation whose left
  side is headed by `c`, so whatever its name, it can state nothing but an unfolding of `c`. -/
def isAllowedEquationLemma (ci : ConstantInfo) : Bool :=
  match ci, ci.name with
  | .thmInfo v, .str p s =>
    let suffixOk := s == "eq_def" || (s.startsWith "eq_" && (s.drop 3).all Char.isDigit && s.length > 3)
    let concl := v.type.getForallBody.consumeMData
    allowedData.contains p && suffixOk &&
      concl.isAppOfArity ``Eq 3 && concl.appFn!.appArg!.getAppFn.isConstOf p
  | _, _ => false

def disposition (env : Environment) (ci : ConstantInfo) : Disposition :=
  if ci.isUnsafe || ci.type.getUsedConstants.any (·.getRoot == `Lean) ||
      isNoConfusion env ci.name || ci.name.components.contains `noConfusionType then .meta
  else match ci with
    | .axiomInfo _ => .logic
    | .recInfo _ => if isPropInductive env ci.name.getPrefix then .logic else .scan
    | .thmInfo _ => if isAllowedEquationLemma ci then .logic else .scan
    | _ => if isAuxRecursor env ci.name && isPropInductive env ci.name.getPrefix then .logic else .scan

/-- Scan every declaration of the library modules; return how many were scanned and the violations. -/
def run (env : Environment) (requested : NameSet) : IO (Nat × Array String) := do
  let mut consts : Array ConstantInfo := #[]
  let mut metaConsts : NameSet := {}
  for h : idx in [0:env.header.moduleNames.size] do
    if isLibraryModule requested env.header.moduleNames[idx] then
      for ci in env.header.moduleData[idx]!.constants do
        match disposition env ci with
        | .scan => consts := consts.push ci
        | .logic => pure ()
        | .meta => metaConsts := metaConsts.insert ci.name
  let mut out : Array String := #[]
  for ci in consts do
    let act : M Unit := do
      visitType ci.type
      if let some v := ci.value? then visit v
    let metaAct : MetaM (Array String) := do
      let (_, s) ← (act.run { decl := ci.name, metaConsts, requested }).run #[]
      return s
    let ctx : Core.Context := { fileName := "<trust-audit>", fileMap := default, maxHeartbeats := 0 }
    let (vs, _) ← (metaAct.run' {} {}).toIO ctx { env }
    for v in vs do
      unless out.contains v do out := out.push v
  return (consts.size, out)

end LogicOnly

unsafe def audit (draft : Bool) (wl : Whitelist) (mods : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules (mods.toArray.map fun m => ({ module := m.toName } : Import)) {}

  let modName (idx : ModuleIdx) : Name := env.header.moduleNames[idx.toNat]!
  let requested : NameSet := mods.foldl (fun s m => s.insert m.toName) {}
  let isProjectModule := LogicOnly.isLibraryModule requested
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

  let (logicScanned, logicViolations) ← LogicOnly.run env requested
  violations := violations ++ logicViolations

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
  IO.println s!"  logic only: {logicScanned} declarations scanned, {logicViolations.size} violation(s)"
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
