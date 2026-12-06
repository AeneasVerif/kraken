/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanQbeTest.T.SegCertOracleCommon
import LeanQbeTest.T.SegCertCrossOracle
import LeanQbeTest.T.KissatOracleSegs
import LeanQbe.T.Main
import LeanQbe.T.InlinePlan
import LeanQbe.T.Amd64.Isa
import LeanQbe.T.Examples.Arisca.Src.Module
import LeanQbe.T.Examples.Arisca.WasmFull.Module
import LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.WasmFull
import LeanQbe.T.Examples.Bitblast.Src.ArtSolver
import LeanQbe.T.Examples.Bitblast.Src.Split
import LeanQbe.T.Examples.Bitblast.Build.Oracle.Amd64.Core
import LeanQbe.T.Examples.Cec.Src.Module
import LeanQbe.T.Examples.Cec.Src.ArtBridge
import LeanQbe.T.Examples.Cec.Build.FlatArt
import LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.Core
import LeanQbe.T.Examples.Cec.FrontDoor.Src.Module
import LeanQbe.T.Examples.Kissat.Plain
import LeanQbe.T.Examples.Kissat.Src.Full
import LeanQbe.T.Examples.Kissat.Src.Search
import LeanQbe.T.Examples.Kissat.Src.InlPolicy
import LeanQbe.T.Examples.Kissat.Build.Oracle.Search
import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Internal
import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Kitten
import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Search
import LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
import LeanQbe.T.Examples.Vibesat.Src.Search
import LeanQbe.T.LeanLCNF.LcnfC0Full

/-! # SysV x64 Oracle Backend (`scripts/GenOracleX64.lean`) -/

set_option autoImplicit false

open LeanQbe.T
open LeanQbe.T.Amd64
open LeanQbeTest.T.SegCertOracle

private def x64Cfg : ArchOracleCfg where
  isa := x64Isa
  lt := x64LegalTarget
  archTag := "x64"
  archDir := "Amd64"
  archTitle := "X64"
  archDesc := "SysV x64"
  isaMod := "LeanQbe.T.Amd64.Isa"
  archNs := "LeanQbe.T.Amd64"
  isaExpr := "x64Isa"
  fmtRegArg := fun r => (reprArg r).pretty
  fmtVRegArg := fun v => (reprArg v).pretty
  fmtCondArg := fun cnd => (reprArg cnd).pretty
  fmtReg := fun r => s!"{repr r}"
  fmtVReg := fun v => s!"{repr v}"
  fmtCond := fun cnd => s!"{repr cnd}"

private def kSpecs : List (Sym × x64Isa.Hints × List (SigEntry × Nat)) :=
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

def main (args : List String) : IO Unit := do
  if args.any (fun a => a == "-h" || a == "--help") then
    IO.println "Usage: lake env lean --run scripts/GenOracleX64.lean <target> [<out-path>]"
    return
  let target :: rest := args
    | do IO.println "Usage: lake env lean --run scripts/GenOracleX64.lean <target> [<out-path>]"
  match target with
  | "arisca" =>
    runAriscaOracle x64Cfg
      LeanQbe.T.Examples.Arisca.Src.Module.ariscaFns
      LeanQbe.T.Examples.Arisca.WasmFull.fullHostFns
      LeanQbe.T.Examples.Bitblast.Src.ArtSolver.bvAriscaModule.fns
      LeanQbe.T.Examples.Arisca.WasmFull.wasmGuestExtern
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Amd64.Core.allExt
  | "bitblast" =>
    runBitblastOracle x64Cfg rest
      LeanQbe.T.Examples.Bitblast.Src.Split.bbCoreFns
      LeanQbe.T.Examples.Bitblast.Src.Split.bvSolveBytesFn
      LeanQbe.T.Examples.Kissat.Src.Search.fns
      LeanQbe.T.Examples.Kissat.Build.Oracle.Search.plan
      LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Search.hint_kissat_solve_bytes
      LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Search.ext_kissat_solve_bytes
  | "cec" =>
    let plan := policyToInlPlan LeanQbe.T.Examples.Kissat.Src.InlPolicy.kissatInlPolicy
      LeanQbe.T.Examples.Kissat.Src.Full.kissatModule
    let inlFns :=
      (LeanQbe.T.Examples.Kissat.Src.Full.kissatModule.inlinePlan plan).fns
    runCecOracle x64Cfg rest inlFns
      LeanQbe.T.Examples.Cec.Src.Module.cecCoreFns kSpecs
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Amd64.Core.allExt
  | "cec-art" =>
    runCecArtOracle x64Cfg rest
      LeanQbe.T.Examples.Cec.Src.Module.cecCoreModule.fns
      LeanQbe.T.Examples.Arisca.WasmFull.hostAriscaFullMod.fns
      LeanQbe.T.Examples.Cec.Src.ArtBridge.cec_art_fns
      LeanQbe.T.Examples.Cec.Build.cecArtExterns
      LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.Core.ext
      LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.Core.hints
      LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.WasmFull.hint_arisca_full_solve_and_check_aig
      LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.WasmFull.ext_arisca_full_solve_and_check_aig
  | "cec-frontdoor" =>
    runCecFrontDoorOracle x64Cfg rest
      LeanQbe.T.Examples.Cec.Src.Module.cecCoreModule.fns
      LeanQbe.T.Examples.Cec.FrontDoor.Src.Module.cecFrontDoorPairModule.fns
      LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.Core.ext
      LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.Core.hints
  | "kissat" =>
    let segs := LeanQbeTest.T.KissatOracleSegs.kissatSegSpecs.map fun (nm, sm, fs) =>
      { name := nm, srcMod := sm, fns := fs }
    runKissatOracleWithCross x64Cfg rest LeanQbe.T.Examples.Kissat.Src.InlPolicy.kissatInlPolicy
      segs
  | "kissat-plain" =>
    runKissatPlainOracle x64Cfg rest LeanQbe.T.Examples.Kissat.Plain.plainFns
  | "vibesat" =>
    let segs := LeanQbeTest.T.KissatOracleSegs.kissatSegSpecs.map fun (nm, sm, fs) =>
      { name := nm, srcMod := sm, fns := fs }
    let extSig := LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm.vibesat_wasm_extern.sig
    let hostExt := [(extSig, 1048)]
    let tailFns :=
      LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm.fns ++
      LeanQbe.T.Examples.Vibesat.Src.Search.fns
    runVibesatOracle x64Cfg rest LeanQbe.T.Examples.Kissat.Src.InlPolicy.kissatInlPolicy segs
      hostExt tailFns
  | "lcnf-c0" =>
    runLcnfC0Oracle x64Cfg rest LeanQbe.T.LeanLCNF.rtC0CoreMod.fns
  | other => throw (IO.userError s!"unknown target '{other}'")
