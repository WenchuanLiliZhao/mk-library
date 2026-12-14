import Lake
open System Lake DSL

package «mk-library» where

/-- Disallowed proof placeholders per `.agents/rules/user/lean-trusted-base.md`. -/
def noSorryPatterns : List String := ["sorry", "admit", "Sorry.sorry"]

def isProjectLeanSource (path : FilePath) : Bool :=
  path.extension == some "lean" &&
  !path.components.contains ".lake" &&
  (path.fileName == "MkLib.lean" || path.components.contains "MkLib")

/-- Formal node trees that must not import `MkLib.SetTheory.Verifications`. -/
def isFormalSetTheoryNodeSource (path : FilePath) : Bool :=
  path.extension == some "lean" &&
  !path.components.contains ".lake" &&
  path.components.contains "MkLib" &&
  path.components.contains "SetTheory" &&
  !path.components.contains "Verifications" &&
  (path.components.contains "Axioms" ||
    path.components.contains "Definitions" ||
    path.components.contains "Theorems")

def findNoSorryViolations (contents : String) (path : FilePath) : List String :=
  let patterns := noSorryPatterns
  contents.splitOn "\n" |>.zipIdx.flatMap fun (line, lineNum) =>
    patterns.filterMap fun pattern =>
      let lineLower := line.toLower
      let patternLower := pattern.toLower
      if (lineLower.splitOn patternLower).length > 1 then
        some s!"{path}:{lineNum + 1}: forbidden `{pattern}`"
      else
        none

def findVerificationImportViolations (contents : String) (path : FilePath) : List String :=
  contents.splitOn "\n" |>.zipIdx.filterMap fun (line, lineNum) =>
    let t := line.trimLeft
    if t.startsWith "import " && (t.splitOn "MkLib.SetTheory.Verifications").length > 1 then
      some s!"{path}:{lineNum + 1}: formal node must not import Verifications (see .agents/rules/user/example-verification.md)"
    else
      none

def checkNoSorryCore (root : FilePath) : IO Unit := do
  let sources := (← root.walkDir).filter isProjectLeanSource
  let mut violations := []
  for path in sources do
    let contents ← IO.FS.readFile path
    violations := violations ++ findNoSorryViolations contents path
  if violations.isEmpty then
    pure ()
  else
    throw <| IO.userError <|
      "No-sorry check failed (see .agents/rules/user/lean-trusted-base.md):\n" ++ "\n".intercalate violations

def checkVerificationImportsCore (root : FilePath) : IO Unit := do
  let sources := (← root.walkDir).filter isFormalSetTheoryNodeSource
  let mut violations := []
  for path in sources do
    let contents ← IO.FS.readFile path
    violations := violations ++ findVerificationImportViolations contents path
  if violations.isEmpty then
    pure ()
  else
    throw <| IO.userError <|
      "Verification import isolation failed (see .agents/rules/user/example-verification.md):\n" ++
        "\n".intercalate violations

def checkNoSorryJob (pkg : Package) : FetchM (Job Unit) := Job.async do
  let sources := (← pkg.dir.walkDir).filter isProjectLeanSource
  for src in sources do
    -- Compute trace in memory only; do not write `*.lean.hash` sidecars beside sources.
    addTrace (← liftM <| BuildTrace.compute (TextFilePath.mk src))
  checkNoSorryCore pkg.dir

def checkVerificationImportsJob (pkg : Package) : FetchM (Job Unit) := Job.async do
  let sources := (← pkg.dir.walkDir).filter isFormalSetTheoryNodeSource
  for src in sources do
    addTrace (← liftM <| BuildTrace.compute (TextFilePath.mk src))
  checkVerificationImportsCore pkg.dir

@[default_target]
target checkNoSorry pkg : Unit := checkNoSorryJob pkg

@[default_target]
target checkVerificationImports pkg : Unit := checkVerificationImportsJob pkg

@[default_target]
lean_lib MkLib where
  -- Compile every module under MkLib/, not just those reachable from the barrel,
  -- so proofs in files missing from MkLib.lean imports are still checked.
  globs := #[.andSubmodules `MkLib]
