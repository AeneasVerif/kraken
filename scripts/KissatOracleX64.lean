/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanQbeTest.T.SegCertOracleCommon
import LeanQbeTest.T.KissatOracleSegs
import LeanQbe.T.Amd64.Isa
import LeanQbe.T.Examples.Kissat.Src.InlPolicy

/-!
# SysV x64 Kissat Build Oracle CLI (`scripts/KissatOracleX64.lean`)

Runnable via `lake env lean --run scripts/KissatOracleX64.lean <out-dir>`:
writes `Oracle/Amd64/<S>.lean` (`hints`, pruned `ext`, per-fn `hint_<fn>`/`ext_<fn>`)
and `profile_x64.json` for all 41 subsystems of `Src.Full`.
-/

open LeanQbe.T
open LeanQbe.T.Amd64
open LeanQbeTest.T.SegCertOracle
open LeanQbeTest.T.KissatOracleSegs

private def fmtX64Reg (r : x64Isa.Reg) : String := s!"{repr r}"
private def fmtX64VReg (v : x64Isa.VReg) : String := s!"{repr v}"
private def fmtX64Cond (cc : x64Isa.Cond) : String := s!"{repr cc}"

private def kissatSegs : List SegInput :=
  kissatSegSpecs.map fun (nm, sm, fs) => { name := nm, srcMod := sm, fns := fs }

def main (args : List String) : IO Unit := do
  let outDir : System.FilePath := args.headD ".lake/kissat-oracle"
  let baseNs := "LeanQbe.T.Examples.Kissat.Build"
  let (_, infos) := computeSegPlans
    LeanQbe.T.Examples.Kissat.Src.InlPolicy.kissatInlPolicy kissatSegs
  let archDir := outDir / "Oracle" / "Amd64"
  IO.FS.createDirAll archDir
  let mut extAcc : List (SigEntry × Nat) := []
  let mut allMetrics : List (Sym × Nat × Nat) := []
  for info in infos do
    let modNs := s!"{baseNs}.Oracle.Amd64.{info.seg.name}"
    let (src, nextAcc, rows) ← renderArchOracleLean x64Isa
      fmtX64Reg fmtX64VReg fmtX64Cond x64LegalTarget
      "LeanQbe.T.Amd64.Isa" "LeanQbe.T.Amd64" "x64Isa" modNs
      extAcc [] 0 2048 info.inlinedFlats
    IO.FS.writeFile (archDir / s!"{info.seg.name}.lean") src
    extAcc := nextAcc
    allMetrics := allMetrics ++ rows
  IO.FS.writeFile (outDir / "profile_x64.json") (formatProfileJson allMetrics)
  IO.println s!"KissatOracleX64: wrote {infos.length} oracle files ({allMetrics.length} fns)"
