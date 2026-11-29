/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanQbeTest.T.SegCertOracleCommon
import LeanQbe.T.Main
import LeanQbe.T.InlinePlan
import LeanQbe.T.Arm64.Isa
import LeanQbe.T.Arm64.Targ
import LeanQbe.T.Examples.Bitblast.Src.Split
import LeanQbe.T.Examples.Kissat.Src.Search
import LeanQbe.T.Examples.Kissat.Build.Oracle.Search
import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Search

/-!
# Offline AAPCS64 Arm64 Oracle Generator for Bitblast (`Core` + `KEntry`)

Generates:
- `Oracle/Arm64/Core.lean`   (`bbCoreFns`, `63` fns, `ext0 = []`)
- `Oracle/Arm64/KEntry.lean` (`bvSolveBytesFn`, `1` fn, `ext0` with dynamically computed
  `kissat_solve_bytes` bound from `Kissat.Build.Oracle.Arm64.Search` + `Core.ext`)
-/

open LeanQbe.T
open LeanQbe.T.Arm64
open LeanQbe.T.Examples.Bitblast.Src.Split
open LeanQbeTest.T.SegCertOracle

private def fmtReg (r : armIsa.Reg) : String :=
  (reprArg r).pretty

private def fmtVReg (v : armIsa.VReg) : String :=
  nomatch v

private def fmtCond (cnd : armIsa.Cond) : String :=
  (reprArg cnd).pretty

private def toTFlatFn (f : Fn) : TFlatFn :=
  ⟨f.name, f.as, f.rs, reifyFunc f.body⟩

private def fmtTy : Ty → String
  | .bool => ".bool"
  | .bits 32 => "i32"
  | .bits 64 => "i64"
  | .bits n => s!".bits {n}"
  | t => s!"({reprStr t})"

private def fmtAllExt (ext : List (SigEntry × Nat)) : String :=
  let entries := ext.map fun ((nm, as, rs), b) =>
    let aStr := String.intercalate ", " (as.map fmtTy)
    let rStr := String.intercalate ", " (rs.map fmtTy)
    s!"(({reprStr nm}, [{aStr}], [{rStr}]), {b})"
  let body := String.intercalate ",\n   " entries
  s!"@[expose] def allExt : List (SigEntry × Nat) :=\n  [{body}]\n"

private def computeKissatEntryBound : IO Nat := do
  let kFn? := LeanQbe.T.Examples.Kissat.Src.Search.fns.find?
    (·.name == "kissat_solve_bytes")
  let some kFn0 := kFn?
    | throw (IO.userError "kissat_solve_bytes not found in Kissat.Src.Search.fns")
  let cs := selectPlanCands LeanQbe.T.Examples.Kissat.Build.Oracle.Search.plan [] kFn0.name
  let ef0 := ((kFn0.inline cs).renorm).earlyOpt
  let ef : Fn := ⟨ef0.name, ef0.as, ef0.rs, denoteFunc (reifyFunc ef0.body)⟩
  if !ef.body.supportsSource armLegalTarget then
    throw (IO.userError "kissat_solve_bytes: unsupported source op")
  let mf := Fn.midFromEarly armLegalTarget ef
  let h := LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Search.hint_kissat_solve_bytes
  let ext := LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Search.ext_kissat_solve_bytes
  match checkAndBoundExt armIsa 0 [] 0 ext h mf.ext with
  | some b => return b
  | none => throw (IO.userError "kissat_solve_bytes bound check failed")

private def writeIfChanged (path content : String) : IO Unit := do
  let same ← try
    pure ((← IO.FS.readFile path) == content)
  catch _ => pure false
  if !same then
    IO.FS.writeFile path content

def main (args : List String) : IO Unit := do
  let buildDir := args.headD "LeanQbe/T/Examples/Bitblast/Build"
  let outDir := s!"{buildDir}/Oracle/Arm64"
  IO.FS.createDirAll outDir
  let coreFlats := bbCoreFns.map toTFlatFn
  let kEntryFlats := [toTFlatFn bvSolveBytesFn]
  let modNs := "LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core"
  let (coreSrc0, coreExt, coreRows) ← renderArchOracleLean armIsa fmtReg fmtVReg fmtCond
    armLegalTarget "LeanQbe.T.Arm64.Isa" "LeanQbe.T.Arm64" "armIsa"
    modNs [] [] 0 2048 coreFlats
  let endTag := s!"end {modNs}"
  let coreSrc := coreSrc0.replace endTag s!"{fmtAllExt coreExt}\n{endTag}"
  writeIfChanged s!"{outDir}/Core.lean" coreSrc
  let coreMaxDirs := coreRows.foldl (fun m r => max m r.2.2) 0
  let coreMaxBound := coreRows.foldl (fun m r => max m r.2.1) 0
  IO.println s!"arm64 Core: {coreRows.length} fns, maxBound={coreMaxBound}, maxDirs={coreMaxDirs}"
  let bK ← computeKissatEntryBound
  IO.println s!"arm64 kissat_solve_bytes bound={bK}"
  let kSig : SigEntry :=
    ("kissat_solve_bytes", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64])
  let ext0 := (kSig, bK) :: coreExt
  let (kEntrySrc, _, kEntryRows) ← renderArchOracleLean armIsa fmtReg fmtVReg fmtCond
    armLegalTarget "LeanQbe.T.Arm64.Isa" "LeanQbe.T.Arm64" "armIsa"
    "LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.KEntry"
    ext0 [] 0 2048 kEntryFlats
  writeIfChanged s!"{outDir}/KEntry.lean" kEntrySrc
  for (nm, bnd, dirs) in kEntryRows do
    IO.println s!"arm64 KEntry: {nm} bound={bnd} dirs={dirs}"
