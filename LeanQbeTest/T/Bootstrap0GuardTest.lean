module

import LeanQbe.T.LeanLCNF.Splice
import LeanQbe.T.Examples.LeanKernel.Accel.Lqb0
import LeanQbe.T.FastInterp.RB64.CoreIsa
import LeanQbe.T.Native.NatBytes
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.LeanLCNF.Splice

/-!
# `Bootstrap0` Quarantine Guard & `LeanLCNF.Splice` Smoke Test (`Bootstrap0GuardTest`)

Enforces Seam 3 (`C-ACCEL-3`) architectural quarantine of `LeanQbe.T.Bootstrap0.*`:
1. Compile-time source & `.olean` import-graph audit verifying:
   * **`0` direct imports** of `LeanQbe.T.Bootstrap0.*` / `LeanQbeBootstrap0*` across
     `LeanQbe/T/Examples/LeanKernel/**`, `LeanQbe/T/FastInterp/**`, `LeanQbe/T/Native/**`, and
     `LeanQbe/Claims/**`.
   * **`0` transitive imports** of `LeanQbe.T.Bootstrap0.*` / `LeanQbeBootstrap0*` from
     `LeanQbe/T/Examples/LeanKernel/**`, `LeanQbe/T/FastInterp/**`, `LeanQbe/T/Native/**`, and
     `LeanQbe/T/LeanLCNF/Splice.lean`.
   * **`0` transitive imports** of any non-shim `LeanQbe.T.Bootstrap0.*` module (`Types0`,
     `Codec0*`, `Compiler0`, `Bridge0*`, `Mod0`, `PrintDir0*`, `Sound0*`, `StageC`) from
     `LeanQbe/Claims/**`.
2. Smoke test of `LeanQbe.T.LeanLCNF.Splice` (`splice_lcnf_tflat!`, `lcnf_lower_thm!`,
   `reorderBy_perm`) with `0` `Bootstrap0` imports in the active `Environment` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Bootstrap0GuardTest

open LeanQbe.T hiding TFlatFn
open LeanQbe.T.LeanLCNF

/-! ## 1. `LeanQbe.T.LeanLCNF.Splice` Smoke Test (Callees-First Reordering & `<= std3`) -/

/-- Synthetic two-function `LcModule` with caller declared *before* callee so `splice_lcnf_tflat!`
exercises post-order DFS topological sorting (`reorderBy_perm`). -/
def guardLcMod : LcModule :=
  { name := "guardSplice"
    roots := ["Guard.caller"]
    decls :=
      [ { name := "Guard.caller"
          params := [{ id := 0, ty := .uint64 }, { id := 1, ty := .uint64 }]
          retTy := .uint64
          body := .let_ 2 .uint64 (.fap "Guard.callee" [.var 0, .var 1]) (.ret (.var 2)) }
      , { name := "Guard.callee"
          params := [{ id := 0, ty := .uint64 }, { id := 1, ty := .uint64 }]
          retTy := .uint64
          body := .ret (.var 0) } ]
    externs := []
    snaps := [] }

splice_lcnf_tflat! guardTfs guardLcMod

#guard guardTfs.map (·.name) == ["l_Guard_callee", "l_Guard_caller"]
#guard guardTfs_raw.map (·.name) == ["l_Guard_caller", "l_Guard_callee"]

theorem guardTfs_lower_perm :
    ∃ tfs, lowerModule guardLcMod = .ok tfs ∧ guardTfs.Perm tfs :=
  ⟨guardTfs_raw, guardTfs_lower, guardTfs_perm⟩

/-- Single-function `LcModule` smoke-testing `lcnf_lower_thm!` directly. -/
def guardLeafLcMod : LcModule :=
  { name := "guardLeaf"
    roots := ["Guard.callee"]
    decls :=
      [ { name := "Guard.callee"
          params := [{ id := 0, ty := .uint64 }, { id := 1, ty := .uint64 }]
          retTy := .uint64
          body := .ret (.var 0) } ]
    externs := []
    snaps := [] }

def guardLeafTfs : List Frontend.C0.TFlatFn := [guardTfs.tf_0]

lcnf_lower_thm! guardLeafTfs guardLeafLcMod

/-- `"LQBA"` 4-byte magic (`0x4142514c`) stays distinct from `Bootstrap0.Codec0` `"LQB0\x01"`. -/
theorem lqb0Magic_eq_lqba : LeanQbe.T.Examples.LeanKernel.Accel.lqb0Magic = 0x4142514c := rfl

#assert_std3 LeanQbe.T.LeanLCNF.reorderBy_perm
#assert_std3 guardTfs_lower
#assert_std3 guardTfs_perm
#assert_std3 guardTfs_lower_perm
#assert_std3 guardLeafTfs_lower
#assert_std3 lqb0Magic_eq_lqba

/-! ## 2. Compile-Time `Bootstrap0` Quarantine Audit (`.olean` Env + Source Import Graph) -/

meta section

open Lean

private def isBootstrap0ModStr (s : String) : Bool :=
  s == "LeanQbeBootstrap0" || s.startsWith "LeanQbeBootstrap0." ||
  s == "LeanQbe.T.Bootstrap0" || s.startsWith "LeanQbe.T.Bootstrap0."

private def isNonShimBootstrap0ModStr (s : String) : Bool :=
  isBootstrap0ModStr s && s != "LeanQbe.T.Bootstrap0.Splice0"

/-- Strip Lean line (`-- ...`) and nested block (`/- ... -/`) comments while tracking strings. -/
private def stripComments (src : String) : String := Id.run do
  let cs := src.toList.toArray
  let n := cs.size
  let mut i := 0
  let mut depth := 0
  let mut inStr := false
  let mut out : Array Char := Array.mkEmpty n
  while i < n do
    let c := cs[i]!
    if depth > 0 then
      if c == '/' && i + 1 < n && cs[i + 1]! == '-' then
        depth := depth + 1; i := i + 2
      else if c == '-' && i + 1 < n && cs[i + 1]! == '/' then
        depth := depth - 1; i := i + 2
      else
        if c == '\n' then out := out.push '\n'
        i := i + 1
    else if inStr then
      if c == '\\' && i + 1 < n then i := i + 2
      else
        if c == '"' then inStr := false
        i := i + 1
    else if c == '"' then
      inStr := true; i := i + 1
    else if c == '-' && i + 1 < n && cs[i + 1]! == '-' then
      i := i + 2
      while i < n && cs[i]! != '\n' do i := i + 1
    else if c == '/' && i + 1 < n && cs[i + 1]! == '-' then
      depth := 1; i := i + 2
    else
      out := out.push c; i := i + 1
  String.ofList out.toList

/-- Extract imported module names from a Lean module header (`[public] [meta] import [all] M`). -/
private def parseHeaderImports (src : String) : List String := Id.run do
  let cleaned := stripComments src
  let mut imps : Array String := #[]
  for rawLine in cleaned.splitOn "\n" do
    let toks := (rawLine.trimAscii.toString.splitOn " ").filter (!·.isEmpty)
    match toks with
    | [] | ["module"] | ["prelude"] => pure ()
    | "import" :: "all" :: m :: _ | "import" :: m :: _
    | "public" :: "import" :: "all" :: m :: _ | "public" :: "import" :: m :: _
    | "private" :: "import" :: "all" :: m :: _ | "private" :: "import" :: m :: _
    | "meta" :: "import" :: "all" :: m :: _ | "meta" :: "import" :: m :: _
    | "public" :: "meta" :: "import" :: "all" :: m :: _
    | "public" :: "meta" :: "import" :: m :: _
    | "private" :: "meta" :: "import" :: "all" :: m :: _
    | "private" :: "meta" :: "import" :: m :: _ =>
      imps := imps.push m
    | _ => break
  imps.toList

private partial def collectLeanFiles (dir : System.FilePath) : IO (Array System.FilePath) := do
  let mut out : Array System.FilePath := #[]
  for entry in (← dir.readDir) do
    let p := entry.path
    if ← p.isDir then
      out := out ++ (← collectLeanFiles p)
    else if p.extension == some "lean" then
      out := out.push p
  return out

private def relPathToMod (p : System.FilePath) : String :=
  let s := p.toString
  let stem := if s.endsWith ".lean" then (s.dropEnd 5).toString else s
  stem.replace "/" "."

private def modToLocalPath? (m : String) : Option System.FilePath :=
  if m == "LeanQbe" || m.startsWith "LeanQbe." ||
     m.startsWith "LeanQbeClaims" || m.startsWith "LeanQbeBootstrap0" then
    some (System.FilePath.mk ((m.replace "." "/") ++ ".lean"))
  else
    none

private partial def checkTransitiveQuarantine : MetaM Unit := do
  -- 1. Parser self-test (positive hit & comment-stripping negative test).
  let samplePos := "module\n-- import LeanQbe.T.Bootstrap0.Codec0\n" ++
    "/- public import LeanQbe.T.Bootstrap0.Mod0 -/\n" ++
    "public meta import LeanQbe.T.Bootstrap0.Splice0\nimport LeanQbeBootstrap0\ndef x := 1\n"
  let parsedSample := parseHeaderImports samplePos
  if parsedSample != ["LeanQbe.T.Bootstrap0.Splice0", "LeanQbeBootstrap0"] ||
     !(parsedSample.all isBootstrap0ModStr) ||
     isNonShimBootstrap0ModStr "LeanQbe.T.Bootstrap0.Splice0" ||
     !isNonShimBootstrap0ModStr "LeanQbe.T.Bootstrap0.Codec0" then
    throwError "Bootstrap0GuardTest parser self-test failed: {parsedSample}"

  -- 2. Verify active `.olean` import closure of this test has 0 `Bootstrap0` modules.
  let envBoot := (← getEnv).header.moduleNames.toList.map Name.toString |>.filter isBootstrap0ModStr
  if !envBoot.isEmpty then
    throwError "Bootstrap0GuardTest active environment leaked Bootstrap0 modules: {envBoot}"

  -- 3. Verify repo root and non-empty file discovery across all 4 quarantined trees.
  if !(← (System.FilePath.mk "lakefile.toml").pathExists) then
    throwError "Bootstrap0GuardTest expected workspace root containing lakefile.toml"
  let strictRoots :=
    [ "LeanQbe/T/Examples/LeanKernel"
    , "LeanQbe/T/FastInterp"
    , "LeanQbe/T/Native" ]
  let allRoots := strictRoots ++ ["LeanQbe/Claims"]
  let mut cache : Std.HashMap String (List String) := {}
  let readModImports (m : String) (c : Std.HashMap String (List String)) :
      IO (List String × Std.HashMap String (List String)) := do
    if let some imps := c[m]? then
      return (imps, c)
    match modToLocalPath? m with
    | none => return ([], c.insert m [])
    | some fp =>
      if !(← fp.pathExists) then return ([], c.insert m [])
      let imps := parseHeaderImports (← IO.FS.readFile fp)
      return (imps, c.insert m imps)

  let mut strictSeeds : Array String := #["LeanQbe.T.LeanLCNF.Splice"]
  let mut claimsSeeds : Array String := #[]
  for rootDir in allRoots do
    let files ← liftM (m := IO) (collectLeanFiles (System.FilePath.mk rootDir))
    if files.isEmpty then
      throwError "Bootstrap0GuardTest found 0 .lean files under {rootDir}"
    for fp in files do
      let mod := relPathToMod fp
      let imps := parseHeaderImports (← liftM (m := IO) (IO.FS.readFile fp))
      cache := cache.insert mod imps
      let badDirect := imps.filter isBootstrap0ModStr
      if !badDirect.isEmpty then
        throwError "{fp}: forbidden direct Bootstrap0 import(s): {badDirect}"
      if rootDir == "LeanQbe/Claims" then
        claimsSeeds := claimsSeeds.push mod
      else
        strictSeeds := strictSeeds.push mod

  -- 4. Full BFS transitive closure check across strict roots + `LeanLCNF.Splice`.
  let mut visitedStrict : Std.HashSet String := {}
  let mut queueStrict : List String := strictSeeds.toList
  while !queueStrict.isEmpty do
    match queueStrict with
    | [] => break
    | cur :: rest =>
      queueStrict := rest
      if !visitedStrict.contains cur then
        visitedStrict := visitedStrict.insert cur
        if isBootstrap0ModStr cur then
          throwError "strict non-Bootstrap0 closure transitively reached `{cur}`"
        let (imps, c') ← liftM (m := IO) (readModImports cur cache)
        cache := c'
        for nxt in imps do
          if !visitedStrict.contains nxt then
            queueStrict := nxt :: queueStrict

  -- 5. Full BFS transitive closure check across `LeanQbe/Claims/**` (0 non-shim `Bootstrap0` deps).
  let mut visitedClaims : Std.HashSet String := {}
  let mut queueClaims : List String := claimsSeeds.toList
  while !queueClaims.isEmpty do
    match queueClaims with
    | [] => break
    | cur :: rest =>
      queueClaims := rest
      if !visitedClaims.contains cur then
        visitedClaims := visitedClaims.insert cur
        if isNonShimBootstrap0ModStr cur then
          throwError "LeanQbe/Claims closure transitively reached Bootstrap0 module `{cur}`"
        let (imps, c') ← liftM (m := IO) (readModImports cur cache)
        cache := c'
        for nxt in imps do
          if !visitedClaims.contains nxt then
            queueClaims := nxt :: queueClaims

#eval checkTransitiveQuarantine

end

end LeanQbeTest.T.Bootstrap0GuardTest
