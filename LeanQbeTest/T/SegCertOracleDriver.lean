/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.SegCertOracleCommon
import LeanQbeTest.T.SegCertCrossOracle
import LeanQbeTest.T.KissatOracleSegs
import LeanQbe.T.Examples.Arisca.Src.Module
import LeanQbe.T.Examples.Arisca.WasmFull.Module
import LeanQbe.T.Examples.Bitblast.Src.ArtSolver
import LeanQbe.T.Examples.Bitblast.Src.Split
import LeanQbe.T.Examples.Cec.Src.Module
import LeanQbe.T.Examples.Cec.Src.ArtBridge
import LeanQbe.T.Examples.Cec.FrontDoor.Src.Module
import LeanQbe.T.Examples.Cec.FrontDoor19.Src.Module
import LeanQbe.T.Examples.Cec.Bmc.Src.Module
import LeanQbe.T.Examples.Cec.Witness.Src.Module
import LeanQbe.T.Examples.Kissat.Src.Full
import LeanQbe.T.Examples.Kissat.Src.InlPolicy
import LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
import LeanQbe.T.Examples.Vibesat.Src.Cardinality
import LeanQbe.T.Examples.Vibesat.Src.Search
import LeanQbe.T.LeanLCNF.LcnfC0Full

/-!
# Bootstrap-Safe Arch-Parametric `GenOracle` Driver (`SegCertOracleDriver`)

Unifies `scripts/GenOracleX64.lean` and `scripts/GenOracleArm64.lean` behind a single
ISA-parametric driver with **zero `Build/*` or proof imports**:
1. Computes and memoizes Kissat, Bitblast, Arisca, and CEC callee stack bounds directly in memory
   (`all-downstream` evaluates Kissat/Bitblast/Arisca/CEC once per ISA with zero intermediate
   `lake build` cycles and zero cross-ISA file races).
2. Exposes canonical `vibesatX64GuestBound` (`1048`) and `vibesatArm64GuestBound` (`864`) matching
   `Vibesat.Link.{Amd64,Arm64}` (`regen_all_certs.py --check` enforces parity without importing
   `Vibesat.Link.Common` or `Vibesat.Proofs.*`).
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.SegCertOracle

open LeanQbe.T

/-- SysV x64 stack bound for `vibesat_wasm_xorgauss` (`Vibesat.Link.Amd64.vibesatX64GuestBound`). -/
def vibesatX64GuestBound : Nat := 1048

/-- AAPCS64 Arm64 stack bound for `vibesat_wasm_xorgauss`
(`Vibesat.Link.Arm64.vibesatArm64GuestBound`). -/
def vibesatArm64GuestBound : Nat := 864

private def cecKissatExternNames : List Sym :=
  [ "kissat_init_workspace", "kitten_max_vars", "kitten_init"
  , "kitten_add_clause", "kitten_solve", "kissat_solve_bytes" ]

private def cecArtExternOrder : List Sym :=
  [ "cec_hint_u32", "cec_subst_lit", "cec_mk_and", "cec_read_cone"
  , "cec_clear_local", "cec_exec_hint_op", "cec_init_ctx", "cec_run_ctx"
  , "arisca_full_solve_and_check_aig" ]

private def kissatSegInputs : List SegInput :=
  LeanQbeTest.T.KissatOracleSegs.kissatSegSpecs.map fun (nm, sm, fs) =>
    { name := nm, srcMod := sm, fns := fs }

private def vibesatTailSrcFns : List Fn :=
  LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm.fns ++
  LeanQbe.T.Examples.Vibesat.Src.Cardinality.fns ++
  LeanQbe.T.Examples.Vibesat.Src.Search.fns

private def extractOutRoot (args : List String) : System.FilePath × List String :=
  let rec go (root : System.FilePath) (kept : List String) :
      List String → System.FilePath × List String
    | [] => (root, kept.reverse)
    | "--out-root" :: v :: rest => go v kept rest
    | a :: rest =>
      if a.startsWith "--out-root=" then
        go (a.drop 11).toString kept rest
      else
        go root (a :: kept) rest
  go "." [] args

private def underRoot (outRoot : System.FilePath) (rel : String) : System.FilePath :=
  if outRoot == "." then System.FilePath.mk rel else outRoot / rel

/-- Evaluate plan-inlined Kissat segments in parallel, returning `(kissatLeafExt, kissatAllExt)`.
Uses the same `CrossPlan` predicate (`existingCross` + `crossMinM4Size := 180`) as
`runKissatOracleWithCross` so computed Kissat stack bounds match `Kissat/Build/Oracle/*`
exactly. -/
private def computeKissatBounds (cfg : ArchOracleCfg) (includeSearch : Bool := true) :
    IO (List (SigEntry × Nat) × List (SigEntry × Nat)) := do
  let existingCross ← parseExistingCrossFns "LeanQbe/T/Examples/Kissat/Build/Oracle/Amd64"
  let (_, infos) := computeSegPlans
    LeanQbe.T.Examples.Kissat.Src.InlPolicy.kissatInlPolicy kissatSegInputs
  let leafFlats := (infos.dropLast).flatMap (·.inlinedFlats)
  let searchFlats :=
    if includeSearch then
      match infos.getLast? with
      | some s => s.inlinedFlats
      | none => []
    else []
  let preAll ← match preEvalOracleFlats cfg.isa cfg.lt
      (fun nm => existingCross.contains nm) 180
      (leafFlats ++ searchFlats) with
    | .ok xs => pure xs
    | .error e => throw (IO.userError e)
  let mut acc : List (SigEntry × Nat) := []
  for pf in preAll.take leafFlats.length do
    match checkAndBoundExt cfg.isa cfg.isa.frame.raBytes [] 0 acc pf.hints pf.ext with
    | some b => acc := (pf.sig, b) :: acc
    | none => throw (IO.userError s!"[SegCertOracleDriver] {pf.name}: checkAndBoundExt failed")
  let leafExt := acc
  for pf in preAll.drop leafFlats.length do
    match checkAndBoundExt cfg.isa cfg.isa.frame.raBytes [] 0 acc pf.hints pf.ext with
    | some b => acc := (pf.sig, b) :: acc
    | none => throw (IO.userError s!"[SegCertOracleDriver] {pf.name}: checkAndBoundExt failed")
  return (leafExt, acc)

private def computeBbCoreBounds (cfg : ArchOracleCfg) : IO (List (SigEntry × Nat)) :=
  evalFlatsBounds cfg [] (LeanQbe.T.Examples.Bitblast.Src.Split.bbCoreFns.map toTFlatFn)

private def computeAriscaAigPair (cfg : ArchOracleCfg) : IO (SigEntry × Nat) := do
  let ariscaExt ← evalFlatsBounds cfg []
    (LeanQbe.T.Examples.Arisca.Src.Module.ariscaFns.map toTFlatFn)
  let wfExt0 := (LeanQbe.T.Examples.Arisca.WasmFull.wasmGuestExtern.sig, 30720) :: ariscaExt
  let wfExt ← evalFlatsBounds cfg wfExt0
    (LeanQbe.T.Examples.Arisca.WasmFull.fullHostFns.map toTFlatFn)
  lookupBoundByName wfExt "arisca_full_solve_and_check_aig"

private def selectKissatExternBounds (kissatAllExt : List (SigEntry × Nat)) :
    IO (List (SigEntry × Nat)) :=
  cecKissatExternNames.mapM (lookupBoundByName kissatAllExt)

private def computeCecCoreBounds (cfg : ArchOracleCfg) : IO (List (SigEntry × Nat)) := do
  let (_, kissatAllExt) ← computeKissatBounds cfg true
  let kExts ← selectKissatExternBounds kissatAllExt
  let bbCoreAllExt ← computeBbCoreBounds cfg
  let allBounds ← evalFlatsBounds cfg (kExts ++ bbCoreAllExt)
    (LeanQbe.T.Examples.Cec.Src.Module.cecCoreFns.map toTFlatFn)
  pure (allBounds.take LeanQbe.T.Examples.Cec.Src.Module.cecCoreFns.length)

private def buildCecArtExt0 (cfg : ArchOracleCfg) (cecCoreBounds : List (SigEntry × Nat))
    (aigPair : SigEntry × Nat) : IO (List (SigEntry × Nat)) := do
  let mut ext0 : List (SigEntry × Nat) := []
  for nm in cecArtExternOrder do
    if nm == "arisca_full_solve_and_check_aig" then
      IO.println s!"{cfg.archTag} baCert extern {nm}: bound={aigPair.2}"
      ext0 := ext0 ++ [aigPair]
    else
      let p ← lookupBoundByName cecCoreBounds nm
      IO.println s!"{cfg.archTag} cecCore extern {nm}: bound={p.2}"
      ext0 := ext0 ++ [p]
  return ext0

/-- Run all 7 downstream solver & runtime oracle generators in a single in-memory pass on `cfg`,
evaluating Kissat, Bitblast, Arisca, and CEC callee stack bounds once with zero rebuild waves. -/
def runAllDownstreamOracles (cfg : ArchOracleCfg) (outRoot : System.FilePath := ".") : IO Unit := do
  let (kissatLeafExt, kissatAllExt) ← computeKissatBounds cfg true
  let kSolvePair ← lookupBoundByName kissatAllExt "kissat_solve_bytes"
  let bbBuildDir := (underRoot outRoot "LeanQbe/T/Examples/Bitblast/Build").toString
  let bbCoreAllExt ← runBitblastOracle cfg bbBuildDir
    LeanQbe.T.Examples.Bitblast.Src.Split.bbCoreFns
    LeanQbe.T.Examples.Bitblast.Src.Split.bvSolveBytesFn
    kSolvePair
  let ariscaDir :=
    (underRoot outRoot s!"LeanQbe/T/Examples/Arisca/Build/Oracle/{cfg.archDir}").toString
  let bbArtDir := s!"{bbBuildDir}/Oracle/{cfg.archDir}"
  let aigPair ← runAriscaOracle cfg ariscaDir bbArtDir
    LeanQbe.T.Examples.Arisca.Src.Module.ariscaFns
    LeanQbe.T.Examples.Arisca.WasmFull.fullHostFns
    LeanQbe.T.Examples.Bitblast.Src.ArtSolver.bvAriscaModule.fns
    LeanQbe.T.Examples.Arisca.WasmFull.wasmGuestExtern
    bbCoreAllExt
  let kExts ← selectKissatExternBounds kissatAllExt
  let cecBuildDir := (underRoot outRoot "LeanQbe/T/Examples/Cec/Build").toString
  let cecCoreBounds ← runCecOracle cfg cecBuildDir
    LeanQbe.T.Examples.Cec.Src.Module.cecCoreFns kExts bbCoreAllExt
  let cecArtExt0 ← buildCecArtExt0 cfg cecCoreBounds aigPair
  runCecArtOracle cfg cecBuildDir
    LeanQbe.T.Examples.Cec.Src.ArtBridge.cec_art_fns cecArtExt0
  let chkPair ← lookupBoundByName cecCoreBounds "cec_check_bytes"
  runCecFrontDoorOracle cfg cecBuildDir
    LeanQbe.T.Examples.Cec.FrontDoor.Src.Module.cecFrontDoorPairModule.fns chkPair
  runCecFrontDoor19Oracle cfg cecBuildDir
    LeanQbe.T.Examples.Cec.FrontDoor19.Src.Module.cecFd19PairModule.fns chkPair
  runCecBmcOracle cfg cecBuildDir
    LeanQbe.T.Examples.Cec.Bmc.Src.Module.aigBmcModule.fns chkPair
  runCecWitnessOracle cfg cecBuildDir
    LeanQbe.T.Examples.Cec.Witness.Src.Module.aigWitnessModule.fns
  let vibesatOut :=
    underRoot outRoot s!"LeanQbe/T/Examples/Vibesat/Link/{cfg.archDir}/Oracle.lean"
  let hostExt :=
    [(LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm.vibesat_wasm_extern.sig, cfg.vibesatGuestBound)]
  runVibesatOracle cfg vibesatOut kissatLeafExt hostExt vibesatTailSrcFns
  let lcnfOut :=
    underRoot outRoot s!"LeanQbe/T/{cfg.archDir}/LcnfC0FullCert{cfg.archTitle}Oracle.lean"
  runLcnfC0Oracle cfg lcnfOut LeanQbe.T.LeanLCNF.rtC0CoreMod.fns

/-- Unified CLI entrypoint shared by `scripts/GenOracleX64.lean` and
`scripts/GenOracleArm64.lean`. -/
def runArchOracleMain (cfg : ArchOracleCfg) (scriptRel : String) (args : List String) :
    IO Unit := do
  let usage := s!"Usage: lake env lean --run {scriptRel} [--out-root <dir>] <target> [<out-path>]"
  if args.any (fun a => a == "-h" || a == "--help") then
    IO.println usage
    return
  let (outRoot, cleanArgs) := extractOutRoot args
  let target :: rest := cleanArgs
    | do IO.println usage
  match target with
  | "all-downstream" =>
    runAllDownstreamOracles cfg (rest.headD outRoot.toString)
  | "arisca" =>
    let bbCoreAllExt ← computeBbCoreBounds cfg
    let ariscaDir := rest.headD
      (underRoot outRoot s!"LeanQbe/T/Examples/Arisca/Build/Oracle/{cfg.archDir}").toString
    let artDir :=
      (underRoot outRoot s!"LeanQbe/T/Examples/Bitblast/Build/Oracle/{cfg.archDir}").toString
    let _ ← runAriscaOracle cfg ariscaDir artDir
      LeanQbe.T.Examples.Arisca.Src.Module.ariscaFns
      LeanQbe.T.Examples.Arisca.WasmFull.fullHostFns
      LeanQbe.T.Examples.Bitblast.Src.ArtSolver.bvAriscaModule.fns
      LeanQbe.T.Examples.Arisca.WasmFull.wasmGuestExtern
      bbCoreAllExt
  | "bitblast" =>
    let (_, kissatAllExt) ← computeKissatBounds cfg true
    let kSolvePair ← lookupBoundByName kissatAllExt "kissat_solve_bytes"
    let buildDir := rest.headD (underRoot outRoot "LeanQbe/T/Examples/Bitblast/Build").toString
    let _ ← runBitblastOracle cfg buildDir
      LeanQbe.T.Examples.Bitblast.Src.Split.bbCoreFns
      LeanQbe.T.Examples.Bitblast.Src.Split.bvSolveBytesFn
      kSolvePair
  | "cec" =>
    let (_, kissatAllExt) ← computeKissatBounds cfg true
    let kExts ← selectKissatExternBounds kissatAllExt
    let bbCoreAllExt ← computeBbCoreBounds cfg
    let buildDir := rest.headD (underRoot outRoot "LeanQbe/T/Examples/Cec/Build").toString
    let _ ← runCecOracle cfg buildDir
      LeanQbe.T.Examples.Cec.Src.Module.cecCoreFns kExts bbCoreAllExt
  | "cec-art" =>
    let cecCoreBounds ← computeCecCoreBounds cfg
    let aigPair ← computeAriscaAigPair cfg
    let ext0 ← buildCecArtExt0 cfg cecCoreBounds aigPair
    let buildDir := rest.headD (underRoot outRoot "LeanQbe/T/Examples/Cec/Build").toString
    runCecArtOracle cfg buildDir LeanQbe.T.Examples.Cec.Src.ArtBridge.cec_art_fns ext0
  | "cec-frontdoor" =>
    let cecCoreBounds ← computeCecCoreBounds cfg
    let chkPair ← lookupBoundByName cecCoreBounds "cec_check_bytes"
    let buildDir := rest.headD (underRoot outRoot "LeanQbe/T/Examples/Cec/Build").toString
    runCecFrontDoorOracle cfg buildDir
      LeanQbe.T.Examples.Cec.FrontDoor.Src.Module.cecFrontDoorPairModule.fns chkPair
  | "cec-frontdoor19" =>
    let cecCoreBounds ← computeCecCoreBounds cfg
    let chkPair ← lookupBoundByName cecCoreBounds "cec_check_bytes"
    let buildDir := rest.headD (underRoot outRoot "LeanQbe/T/Examples/Cec/Build").toString
    runCecFrontDoor19Oracle cfg buildDir
      LeanQbe.T.Examples.Cec.FrontDoor19.Src.Module.cecFd19PairModule.fns chkPair
  | "cec-bmc" =>
    let cecCoreBounds ← computeCecCoreBounds cfg
    let chkPair ← lookupBoundByName cecCoreBounds "cec_check_bytes"
    let buildDir := rest.headD (underRoot outRoot "LeanQbe/T/Examples/Cec/Build").toString
    runCecBmcOracle cfg buildDir
      LeanQbe.T.Examples.Cec.Bmc.Src.Module.aigBmcModule.fns chkPair
  | "cec-witness" =>
    let buildDir := rest.headD (underRoot outRoot "LeanQbe/T/Examples/Cec/Build").toString
    runCecWitnessOracle cfg buildDir
      LeanQbe.T.Examples.Cec.Witness.Src.Module.aigWitnessModule.fns
  | "kissat" =>
    let effArgs :=
      if rest.any (!·.startsWith "--") || outRoot == "." then rest
      else (underRoot outRoot "LeanQbe/T/Examples/Kissat/Build").toString :: rest
    runKissatOracleWithCross cfg effArgs
      LeanQbe.T.Examples.Kissat.Src.InlPolicy.kissatInlPolicy kissatSegInputs
  | "vibesat" =>
    let (kissatLeafExt, _) ← computeKissatBounds cfg false
    let hostExt :=
      [(LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm.vibesat_wasm_extern.sig, cfg.vibesatGuestBound)]
    let outFile : System.FilePath := rest.headD
      (underRoot outRoot s!"LeanQbe/T/Examples/Vibesat/Link/{cfg.archDir}/Oracle.lean").toString
    runVibesatOracle cfg outFile kissatLeafExt hostExt vibesatTailSrcFns
  | "lcnf-c0" =>
    let outFile : System.FilePath := rest.headD
      (underRoot outRoot
        s!"LeanQbe/T/{cfg.archDir}/LcnfC0FullCert{cfg.archTitle}Oracle.lean").toString
    runLcnfC0Oracle cfg outFile LeanQbe.T.LeanLCNF.rtC0CoreMod.fns
  | other => throw (IO.userError s!"unknown target '{other}'")

end LeanQbeTest.T.SegCertOracle
