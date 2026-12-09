import Lake
open System Lake DSL

package «mk-library» where

/-- Disallowed proof placeholders per `.agents/rules/lean-trusted-base.md`. -/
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
      some s!"{path}:{lineNum + 1}: formal node must not import Verifications (see .agents/rules/example-verification.md)"
    else
      none

/-- Types and tactics of Lean's own metalanguage that no `MkLib` source names, per
`.agents/rules/lean-workflow.md`, statement style 7. -/
def metaLanguageIdents : List String :=
  ["Nat", "Int", "List", "Array", "Finset", "Multiset", "Vector", "Option", "Bool",
   "String", "Char", "Prod", "Sum", "Sigma", "PSigma", "Subtype", "Type", "Sort",
   "omega", "decide"]

/-- The two lines that must name a type of the metalanguage: the sort of classes, and the
arity of the schema of class comprehension. -/
def metaLanguageExemptions : List (String × String) :=
  [("MkLib/Primitives.lean", "axiom Class : Type"),
   ("MkLib/SetTheory/Axioms/SchemaOfClassComprehension.lean",
    "axiom schemaOfClassComprehension {n : Nat} (φ : (Fin (n + 1) → Class) → Prop) :")]

def isIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\'' || c == '!' || c == '?' ||
    (0x370 ≤ c.toNat && c.toNat ≤ 0x3FF) ||
    (0x1D00 ≤ c.toNat && c.toNat ≤ 0x1DBF) ||
    (0x2080 ≤ c.toNat && c.toNat ≤ 0x209C)

def identComponents (line : String) : List String :=
  ((line.split fun c => !(isIdentChar c || c == '.')).flatMap (·.splitOn ".")).filter (· ≠ "")

def isMetaLanguageExempt (path : FilePath) (line : String) : Bool :=
  metaLanguageExemptions.any fun (suffix, exact) =>
    path.toString.endsWith suffix && line.trim == exact

/-- Lean's choice operator may only name a class that exists uniquely, so it is never
accepted outright. -/
def choiceIdents : List String := ["choice", "epsilon", "indefiniteDescription", "some_spec"]

/-- `choose` and `choose_spec` are accepted only on these unique-existence statements: the
witness of class comprehension, unique by extensionality, and the value of a function. -/
def descriptionWitnesses : List String :=
  ["(schemaOfClassComprehension", "(exists_output_of_mem_relationDomain"]

def isDescriptionUse (line next : String) : Bool :=
  let after := (line.splitOn "choose").getLast?.getD ""
  let after := if after.startsWith "_spec" then after.drop 5 else after
  let rest := if after.trim.isEmpty then next.trim else after.trim
  descriptionWitnesses.any rest.startsWith

def findMetaLanguageViolations (contents : String) (path : FilePath) : List String :=
  let lines := contents.splitOn "\n"
  let nexts := lines.drop 1 ++ [""]
  (lines.zip nexts).zipIdx.flatMap fun ((line, next), lineNum) =>
    if isMetaLanguageExempt path line then
      []
    else
      let idents := identComponents line
      let chooses := ["choose", "choose_spec"].filter idents.contains
      let hits := metaLanguageIdents.filter idents.contains ++
        choiceIdents.filter idents.contains ++
        (if chooses.isEmpty || isDescriptionUse line next then [] else chooses)
      hits.map fun hit => s!"{path}:{lineNum + 1}: metalanguage `{hit}`"

def checkNoMetaLanguageCore (root : FilePath) : IO Unit := do
  let sources := (← root.walkDir).filter isProjectLeanSource
  let mut violations := []
  for path in sources do
    let contents ← IO.FS.readFile path
    violations := violations ++ findMetaLanguageViolations contents path
  if violations.isEmpty then
    pure ()
  else
    throw <| IO.userError <|
      "Metalanguage check failed (see .agents/rules/lean-workflow.md, statement style 7):\n" ++
        "\n".intercalate violations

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
      "No-sorry check failed (see .agents/rules/lean-trusted-base.md):\n" ++ "\n".intercalate violations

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
      "Verification import isolation failed (see .agents/rules/example-verification.md):\n" ++
        "\n".intercalate violations

def checkNoSorryJob (pkg : Package) : FetchM (Job Unit) := Job.async do
  let sources := (← pkg.dir.walkDir).filter isProjectLeanSource
  for src in sources do
    -- Compute trace in memory only; do not write `*.lean.hash` sidecars beside sources.
    addTrace (← liftM <| BuildTrace.compute (TextFilePath.mk src))
  checkNoSorryCore pkg.dir

def checkNoMetaLanguageJob (pkg : Package) : FetchM (Job Unit) := Job.async do
  let sources := (← pkg.dir.walkDir).filter isProjectLeanSource
  for src in sources do
    addTrace (← liftM <| BuildTrace.compute (TextFilePath.mk src))
  checkNoMetaLanguageCore pkg.dir

def checkVerificationImportsJob (pkg : Package) : FetchM (Job Unit) := Job.async do
  let sources := (← pkg.dir.walkDir).filter isFormalSetTheoryNodeSource
  for src in sources do
    addTrace (← liftM <| BuildTrace.compute (TextFilePath.mk src))
  checkVerificationImportsCore pkg.dir

@[default_target]
target checkNoSorry pkg : Unit := checkNoSorryJob pkg

@[default_target]
target checkNoMetaLanguage pkg : Unit := checkNoMetaLanguageJob pkg

@[default_target]
target checkVerificationImports pkg : Unit := checkVerificationImportsJob pkg

@[default_target]
lean_lib MkLib where
  -- Compile every module under MkLib/, not just those reachable from the barrel,
  -- so proofs in files missing from MkLib.lean imports are still checked.
  globs := #[.andSubmodules `MkLib]
