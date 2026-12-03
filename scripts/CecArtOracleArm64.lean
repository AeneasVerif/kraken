/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanQbeTest.T.SegCertOracleCommon
import LeanQbe.T.Main
import LeanQbe.T.Arm64.Isa
import LeanQbe.T.Arm64.Targ
import LeanQbe.T.Examples.Arisca.WasmFull.Module
import LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmFull
import LeanQbe.T.Examples.Cec.Src.Module
import LeanQbe.T.Examples.Cec.Src.ArtBridge
import LeanQbe.T.Examples.Cec.Build.FlatArt
import LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.Core

/-!
# Offline AAPCS64 Arm64 Oracle Generator for CEC v2 ArtBridge (`Cec.Build.Oracle.Arm64.Art`)

Generates `LeanQbe/T/Examples/Cec/Build/Oracle/Arm64/Art.lean` for the `10` functions of
`cec_art_fns` against `ext0` containing the exact stack bounds matching `cecCoreLC` and
`ALinked.baCert` (`arisca_full_solve_and_check_aig`).
-/

open LeanQbe.T
open LeanQbe.T.Arm64
open LeanQbe.T.Examples.Arisca.WasmFull
open LeanQbe.T.Examples.Cec.Src.Module
open LeanQbe.T.Examples.Cec.Src.ArtBridge
open LeanQbe.T.Examples.Cec.Build
open LeanQbeTest.T.SegCertOracle

private def fmtReg (r : armIsa.Reg) : String :=
  (reprArg r).pretty

private def fmtVReg (v : armIsa.VReg) : String :=
  nomatch v

private def fmtCond (cnd : armIsa.Cond) : String :=
  (reprArg cnd).pretty

private def toTFlatFn (f : Fn) : TFlatFn :=
  ⟨f.name, f.as, f.rs, reifyFunc f.body⟩

private def computeFnBound (fn0 : Fn)
    (h : armIsa.Hints) (ext : List (SigEntry × Nat)) : IO (SigEntry × Nat) := do
  let ef0 := (fn0.renorm).earlyOpt
  let ef : Fn := ⟨ef0.name, ef0.as, ef0.rs, denoteFunc (reifyFunc ef0.body)⟩
  if !ef.body.supportsSource armLegalTarget then
    throw (IO.userError s!"{fn0.name}: unsupported source op")
  let mf := Fn.midFromEarly armLegalTarget ef
  match checkAndBoundExt armIsa armIsa.frame.raBytes [] 0 ext h mf.ext with
  | some b => return (fn0.sig, b)
  | none => throw (IO.userError s!"{fn0.name}: checkAndBoundExt failed")

private def lookupSigBound (fs : List Fn) (bs : List (Sym × Nat)) (nm : Sym) :
    IO (SigEntry × Nat) := do
  let some fn := fs.find? (·.name == nm)
    | throw (IO.userError s!"{nm} not found in module")
  let some (_, b) := bs.find? (·.1 == nm)
    | throw (IO.userError s!"{nm} bound not found")
  return (fn.sig, b)

def main (args : List String) : IO Unit := do
  let buildDir := args.headD "LeanQbe/T/Examples/Cec/Build"
  let outDir := s!"{buildDir}/Oracle/Arm64"
  IO.FS.createDirAll outDir
  let coreBounds ← match compileModule armIsa armLegalTarget armIsa.frame.raBytes
      LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.Core.ext [] 0
      cecCoreModule.fns LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.Core.hints with
    | .ok (_, bs) => pure bs
    | .error e => throw (IO.userError s!"cecCore compileModule failed: {e}")
  let some aigFn := hostAriscaFullMod.fns.find? (·.name == "arisca_full_solve_and_check_aig")
    | throw (IO.userError "arisca_full_solve_and_check_aig not found")
  let aigPair ← computeFnBound aigFn
    LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmFull.hint_arisca_full_solve_and_check_aig
    LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmFull.ext_arisca_full_solve_and_check_aig
  let mut ext0 : List (SigEntry × Nat) := []
  for ex in cecArtExterns do
    if ex.name == "arisca_full_solve_and_check_aig" then
      IO.println s!"arm64 baCert extern {ex.name}: bound={aigPair.2}"
      ext0 := ext0 ++ [aigPair]
    else
      let p ← lookupSigBound cecCoreModule.fns coreBounds ex.name
      IO.println s!"arm64 cecCore extern {ex.name}: bound={p.2}"
      ext0 := ext0 ++ [p]
  let artFlats := cec_art_fns.map toTFlatFn
  let modNs := "LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.Art"
  let (artSrc, _, artRows) ← renderArchOracleLean armIsa fmtReg fmtVReg fmtCond
    armLegalTarget "LeanQbe.T.Arm64.Isa" "LeanQbe.T.Arm64" "armIsa"
    modNs ext0 [] 0 34816 artFlats
  IO.FS.writeFile s!"{outDir}/Art.lean" artSrc
  let maxDirs := artRows.foldl (fun m r => max m r.2.2) 0
  let maxBound := artRows.foldl (fun m r => max m r.2.1) 0
  IO.println s!"arm64 Cec Art: {artRows.length} fns, maxBound={maxBound}, maxDirs={maxDirs}"
  for (nm, bnd, sz) in artRows do
    IO.println s!"  {nm}: bound={bnd} flat_size={sz}"
