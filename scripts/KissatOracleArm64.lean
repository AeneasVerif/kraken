/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanQbeTest.T.SegCertOracleCommon
import LeanQbeTest.T.KissatOracleSegs
import LeanQbe.T.Arm64.Isa
import LeanQbe.T.Examples.Kissat.Src.InlPolicy

/-!
# AAPCS64 Arm64 Kissat Build Oracle CLI (`scripts/KissatOracleArm64.lean`)

Runnable via `lake env lean --run scripts/KissatOracleArm64.lean <out-dir>`:
writes `Oracle/Arm64/<S>.lean` (`hints`, pruned `ext`, per-fn `hint_<fn>`/`ext_<fn>`)
and `profile_arm64.json` for all 41 subsystems of `Src.Full`.
-/

open LeanQbe.T
open LeanQbe.T.Arm64
open LeanQbeTest.T.SegCertOracle
open LeanQbeTest.T.KissatOracleSegs

private def fmtArmReg (r : armIsa.Reg) : String := s!"{repr r}"
private def fmtArmVReg (v : armIsa.VReg) : String := nomatch v
private def fmtArmCond (c : armIsa.Cond) : String := s!"{repr c}"

private def kissatSegs : List SegInput :=
  kissatSegSpecs.map fun (nm, sm, fs) => { name := nm, srcMod := sm, fns := fs }

def main (args : List String) : IO Unit := do
  let outDir : System.FilePath := args.headD ".lake/kissat-oracle"
  let baseNs := "LeanQbe.T.Examples.Kissat.Build"
  let (_, infos) := computeSegPlans
    LeanQbe.T.Examples.Kissat.Src.InlPolicy.kissatInlPolicy kissatSegs
  let archDir := outDir / "Oracle" / "Arm64"
  IO.FS.createDirAll archDir
  let mut extAcc : List (SigEntry × Nat) := []
  let mut allMetrics : List (Sym × Nat × Nat) := []
  for info in infos do
    let modNs := s!"{baseNs}.Oracle.Arm64.{info.seg.name}"
    let (src, nextAcc, rows) ← renderArchOracleLean armIsa
      fmtArmReg fmtArmVReg fmtArmCond armLegalTarget
      "LeanQbe.T.Arm64.Isa" "LeanQbe.T.Arm64" "armIsa" modNs
      extAcc [] 0 2048 info.inlinedFlats
    IO.FS.writeFile (archDir / s!"{info.seg.name}.lean") src
    extAcc := nextAcc
    allMetrics := allMetrics ++ rows
  IO.FS.writeFile (outDir / "profile_arm64.json") (formatProfileJson allMetrics)
  IO.println s!"KissatOracleArm64: wrote {infos.length} oracle files ({allMetrics.length} fns)"
