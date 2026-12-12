/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lean
public import LeanQbe.T.Driver
public import LeanQbe.T.Examples.Programs
public import LeanQbe.T.Examples.LratBytesProg
public import LeanQbe.T.Examples.Kissat.Plain
public import LeanQbeTest.T.Common.StrUtil
meta import LeanQbe.T.Driver
meta import LeanQbe.T.Examples.Programs
meta import LeanQbe.T.Examples.LratBytesProg
meta import LeanQbe.T.Examples.Kissat.Plain
meta import LeanQbeTest.T.Common.StrUtil

/-!
# Shared Arch-Free Gate G-L0 ELF Differential & Archive Harness (`ObjEmitDiffCommon`)

Architecture-neutral (`0` Amd64/Arm64/Kraken imports) subprocess/tool discovery, `.a` archive +
`readelf` section/symbol/relocation verification, and closed-module benchmark suite runner shared
by `ObjEmitDiffX64Test` and `ObjEmitDiffArm64Test`.
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.ObjEmitDiffCommon

open Lean Meta
open LeanQbe.T
open LeanQbeTest.T.Common.StrUtil (strContains)

meta def runCmd (args : List String) : MetaM String := do
  let res ← IO.Process.output { cmd := "timeout", args := #["60"] ++ args.toArray }
  if res.exitCode != 0 then
    throwError "cmd failed ({res.exitCode}): {args}\nstdout:{res.stdout}\nstderr:{res.stderr}"
  pure res.stdout

meta def toolDirs : MetaM (List String) := do
  let appBin := (← IO.appDir).toString
  pure [appBin, "/google/src/head/depot/google3/third_party/crosstool/v18/stable/installs/llvm/bin"]

meta def findTool (names : List String) : MetaM (Option String) := do
  let dirs ← toolDirs
  let candidates := names.flatMap fun n => n :: dirs.map fun d => s!"{d}/{n}"
  for c in candidates do
    try
      let res ← IO.Process.output { cmd := c, args := #["--version"] }
      if res.exitCode == 0 then return some c
    catch _ => pure ()
  return none

meta def findArCmd (suiteName : String) : MetaM String := do
  let some arCmd ← findTool ["llvm-ar", "ar"]
    | throwError "{suiteName}: neither llvm-ar nor ar found"
  pure arCmd

meta def expectOk {α : Type} (tag : String) : Except String α → MetaM α
  | .ok a => pure a
  | .error e => throwError "{tag}: {e}"

meta def formatGloblHdr (exports : List String) : String :=
  String.join (exports.map fun g => s!".globl {g}\n")

meta def writeArchiveAndCheckElf (arCmd : String) (dir : System.FilePath) (stem : String)
    (elf : ByteArray) (globals exports : List String) (expectZeroRelocs : Bool) :
    MetaM (System.FilePath × String × String) := do
  let objPath := dir / s!"{stem}.o"
  let llvmArPath := dir / s!"lib{stem}_llvm.a"
  IO.FS.writeBinFile objPath elf
  let _ ← runCmd [arCmd, "rcs", llvmArPath.toString, objPath.toString]
  let relOut ← runCmd ["readelf", "-rW", objPath.toString]
  if expectZeroRelocs && !strContains relOut "no relocations" then
    throwError "{stem}: expected 0 ELF relocs, got:\n{relOut}"
  let secOut ← runCmd ["readelf", "-SW", objPath.toString]
  if !strContains secOut ".note.GNU-stack" then
    throwError "{stem}: missing .note.GNU-stack"
  let symOut ← runCmd ["readelf", "-sW", objPath.toString]
  for ex in exports do
    if !strContains symOut "FUNC    GLOBAL DEFAULT" || !strContains symOut ex then
      throwError "{stem}: missing FUNC GLOBAL DEFAULT for {ex}"
  if globals.length > exports.length && !strContains symOut "FUNC    GLOBAL HIDDEN" then
    throwError "{stem}: expected FUNC GLOBAL HIDDEN for internal globals"
  pure (objPath, secOut, symOut)

meta def gl0ProgSuites : List (String × List String × Bool) :=
  [ ("sumto", ["sumto"], true), ("callinc", ["callinc"], true)
  , ("ifelse", ["ifelse"], true), ("evenodd", ["evenodd"], true)
  , ("nested", ["nested"], true), ("swap", ["swap"], true)
  , ("uf", ["find", "union"], true), ("lrat_trim", ["br_trim_proof"], false)
  , ("bignum_mul4x4", ["mul4x4"], true) ]

meta def callincExpectedOut : String := "callinc(40, 1) = 42 ok"

meta inductive Gl0SuiteSummary where
  | mk (lratB lratOur lratRef plainB plainOur plainRef numProgs suiteBytes : Nat)

meta def withGl0OutDir (archTag : String) (body : System.FilePath → MetaM Unit) : MetaM Unit := do
  let ts ← IO.monoMsNow
  let outDir := System.FilePath.mk s!"/tmp/leanqbe_gl0_{archTag}_{ts}"
  IO.FS.createDirAll outDir
  try
    body outDir
  finally
    try IO.FS.removeDirAll outDir catch _ => pure ()

meta def runGl0ClosedSuites (outDir : System.FilePath)
    (checkMod : System.FilePath → String → List Fn → List String → Bool → Bool →
      MetaM (Nat × Nat × Nat)) : MetaM Gl0SuiteSummary := do
  let (lratB, lratOur, lratRef) ← checkMod outDir "lrat"
    Examples.LratBytes.lratBytesFns ["lrat_check_bytes"] true true
  let _ ← checkMod outDir "lrat_no"
    Examples.LratBytes.lratBytesFns ["lrat_check_bytes"] false true
  let (plainB, plainOur, plainRef) ← checkMod outDir "kissat_plain"
    Examples.Kissat.Plain.plainModule.fns ["kissat_solve_bytes"] true true
  let mut suiteBytes := 0
  for (nm, entries, zeroRel) in gl0ProgSuites do
    let some fs := LeanQbe.T.programs.lookup nm | throwError "missing {nm}"
    let inl := (Module.optInline { fns := fs }).fns
    let (sz, _, _) ← checkMod outDir nm inl entries true zeroRel
    suiteBytes := suiteBytes + sz
  pure (.mk lratB lratOur lratRef plainB plainOur plainRef gl0ProgSuites.length suiteBytes)

meta def formatGl0OkMsg (suiteName : String) (s : Gl0SuiteSummary)
    (arCmd asmTag tailTag : String) : String :=
  let .mk lratB lratOur lratRef plainB plainOur plainRef numProgs suiteBytes := s
  s!"OK ({suiteName}): lrat={lratB}B ({lratOur}ms vs {lratRef}ms), " ++
    s!"plain={plainB}B ({plainOur}ms vs {plainRef}ms), " ++
    s!"{numProgs} progs ({suiteBytes}B), ar={arCmd}, 0 relocs, {asmTag} exact, {tailTag}"

end LeanQbeTest.T.ObjEmitDiffCommon
