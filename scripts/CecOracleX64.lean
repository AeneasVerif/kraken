/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanQbeTest.T.SegCertOracleCommon
import LeanQbe.T.Main
import LeanQbe.T.InlinePlan
import LeanQbe.T.Amd64.Isa
import LeanQbe.T.Amd64.Targ
import LeanQbe.T.Examples.Cec.Src.Module
import LeanQbe.T.Examples.Bitblast.Build.Oracle.Amd64.Core
import LeanQbe.T.Examples.Kissat.Src.Full
import LeanQbe.T.Examples.Kissat.Build.Inl.Full
import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Internal
import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Kitten
import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Search

/-!
# Offline SysV x64 Oracle Generator for CEC v2 Core (`Cec.Build.Oracle.Amd64.Core`)

Generates `LeanQbe/T/Examples/Cec/Build/Oracle/Amd64/Core.lean` for the `35` functions of
`cecCoreFns` against `ext0` containing the exact stack bounds of the `12` externs in
`KLinked.kbCoreCert.bounds` (`6` Bitblast Core + `6` Kissat/Kitten).
-/

open LeanQbe.T
open LeanQbe.T.Amd64
open LeanQbe.T.Examples.Cec.Src.Module
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Build.Inl.Full
open LeanQbeTest.T.SegCertOracle

private def fmtReg (r : x64Isa.Reg) : String :=
  (reprArg r).pretty

private def fmtVReg (v : x64Isa.VReg) : String :=
  (reprArg v).pretty

private def fmtCond (cnd : x64Isa.Cond) : String :=
  (reprArg cnd).pretty

private def toTFlatFn (f : Fn) : TFlatFn :=
  ⟨f.name, f.as, f.rs, reifyFunc f.body⟩

private def computeInlBound (inlFns : List Fn) (nm : Sym)
    (h : x64Isa.Hints) (ext : List (SigEntry × Nat)) : IO (SigEntry × Nat) := do
  let some fn0 := inlFns.find? (·.name == nm)
    | throw (IO.userError s!"{nm} not found in plan-inlined kissatModule")
  let ef0 := (fn0.renorm).earlyOpt
  let ef : Fn := ⟨ef0.name, ef0.as, ef0.rs, denoteFunc (reifyFunc ef0.body)⟩
  if !ef.body.supportsSource x64LegalTarget then
    throw (IO.userError s!"{nm}: unsupported source op")
  let mf := Fn.midFromEarly x64LegalTarget ef
  match checkAndBoundExt x64Isa 8 [] 0 ext h mf.ext with
  | some b => return (fn0.sig, b)
  | none => throw (IO.userError s!"{nm}: checkAndBoundExt failed")

def main (args : List String) : IO Unit := do
  let buildDir := args.headD "LeanQbe/T/Examples/Cec/Build"
  let outDir := s!"{buildDir}/Oracle/Amd64"
  IO.FS.createDirAll outDir
  let inlFns := (kissatModule.inlinePlan fullPlan).fns
  let kSpecs : List (Sym × x64Isa.Hints × List (SigEntry × Nat)) :=
    [ ("kissat_init_workspace",
        LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Internal.hint_kissat_init_workspace,
        LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Internal.ext_kissat_init_workspace)
    , ("kitten_max_vars",
        LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Kitten.hint_kitten_max_vars,
        LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Kitten.ext_kitten_max_vars)
    , ("kitten_init",
        LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Kitten.hint_kitten_init,
        LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Kitten.ext_kitten_init)
    , ("kitten_add_clause",
        LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Kitten.hint_kitten_add_clause,
        LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Kitten.ext_kitten_add_clause)
    , ("kitten_solve",
        LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Kitten.hint_kitten_solve,
        LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Kitten.ext_kitten_solve)
    , ("kissat_solve_bytes",
        LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Search.hint_kissat_solve_bytes,
        LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Search.ext_kissat_solve_bytes) ]
  let mut kExts : List (SigEntry × Nat) := []
  for (nm, h, ext) in kSpecs do
    let pair ← computeInlBound inlFns nm h ext
    IO.println s!"x64 Kissat extern {nm}: bound={pair.2}"
    kExts := kExts ++ [pair]
  let ext0 := kExts ++ LeanQbe.T.Examples.Bitblast.Build.Oracle.Amd64.Core.allExt
  let cecFlats := cecCoreFns.map toTFlatFn
  let modNs := "LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.Core"
  let (coreSrc, _, coreRows) ← renderArchOracleLean x64Isa fmtReg fmtVReg fmtCond
    x64LegalTarget "LeanQbe.T.Amd64.Isa" "LeanQbe.T.Amd64" "x64Isa"
    modNs ext0 [] 0 4096 cecFlats
  IO.FS.writeFile s!"{outDir}/Core.lean" coreSrc
  let maxDirs := coreRows.foldl (fun m r => max m r.2.2) 0
  let maxBound := coreRows.foldl (fun m r => max m r.2.1) 0
  IO.println s!"x64 Cec Core: {coreRows.length} fns, maxBound={maxBound}, maxDirs={maxDirs}"
  for (nm, bnd, sz) in coreRows do
    IO.println s!"  {nm}: bound={bnd} flat_size={sz}"
