/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import LeanQbe.T.NvKit.GenMeta
import LeanQbe.T.Examples.Arisca.Src.Module
import LeanQbe.T.Examples.Arisca.Proofs.FullNvInput
import LeanQbe.T.Examples.Kissat.Src.Full
import LeanQbe.T.Examples.Kissat.NvCdcl.Input
import LeanQbeTest.T.KissatOracleSegs

/-!
# Unified Multi-Suite `NvKit.Shard` Certificate Generator (`scripts/GenNvCert.lean`)

Deterministic multi-suite `NvKit.Shard` certificate generator built over `LeanQbe.T.NvKit.GenMeta`:
- `--target arisca`: emits compact multi-run `LeanQbe/T/Examples/Arisca/Proofs/FullNvCert.lean`
  (rejecting `0#64` + accepting `2×2` multiplier `20#64`, replacing pre-`NvKit` `FullNvMem`/
  `FullNvCore`).
- `--target kissat`: emits sharded `Sigs.lean`, `UTblLeaf*.lean`, `UTbl.lean`, `Shard*.lean`,
  and `FullNvCdcl.lean` (`--emit-full`, default on; pass `--no-full` to skip) for
  `Src.Full.kissatModule` on `3v8c`.

Usage:
  `lake env lean --run scripts/GenNvCert.lean --target <name> [options]`
  `--target <arisca|kissat>` Target suite (required unless `--list`)
  `--list`                   List registered targets
  `--out-dir <dir>`          Override output directory
  `--budget <nat>`           Override max IR steps per shard
  `--max-leaf-bytes <nat>`   Target max bytes per `UTblLeaf` file (default: `100000`)
  `--max-fuel <nat>`         Override max profiling fuel
  `--emit-full` / `--no-full` Emit or skip `FullNvCdcl.lean` on `--target kissat` (default: emit)
  `--check`                  Verify generated output matches files on disk
  `-h, --help`               Show usage
-/

set_option autoImplicit false

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Arisca.Src.Module
open LeanQbe.T.Examples.Arisca.Proofs.Full
open LeanQbe.T.Examples.Arisca.Proofs.CertBridge
open LeanQbe.T.Examples.Arisca.Proofs.FullNv
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.NvCdcl

private structure CliOpts where
  target : Option String := none
  listTargets : Bool := false
  outDir : Option String := none
  budget : Option Nat := none
  maxLeafBytes : Nat := 100000
  maxFuel : Option Nat := none
  emitFull : Bool := true
  checkOnly : Bool := false

private def usageText : String := String.intercalate "\n"
  [ "Usage: lake env lean --run scripts/GenNvCert.lean --target <name> [options]"
  , "  --target <arisca|kissat> Target suite"
  , "  --list                   List registered targets"
  , "  --out-dir <dir>          Override output directory"
  , "  --budget <nat>           Override max IR steps per shard"
  , "  --max-leaf-bytes <nat>   Target max bytes per UTblLeaf file (default: 100000)"
  , "  --max-fuel <nat>         Override max profiling fuel"
  , "  --emit-full / --no-full  Emit or skip FullNvCdcl.lean (kissat, default: --emit-full)"
  , "  --check                  Verify generated output matches files on disk"
  , "  -h, --help               Show this help" ]

private def parseCli : List String → CliOpts → Except String (Option CliOpts)
  | [], o => .ok (some o)
  | "-h" :: _, _ | "--help" :: _, _ => .ok none
  | "--list" :: rest, o => parseCli rest { o with listTargets := true }
  | "--check" :: rest, o => parseCli rest { o with checkOnly := true }
  | "--emit-full" :: rest, o => parseCli rest { o with emitFull := true }
  | "--no-full" :: rest, o => parseCli rest { o with emitFull := false }
  | "--target" :: t :: rest, o => parseCli rest { o with target := some t }
  | "--out-dir" :: d :: rest, o => parseCli rest { o with outDir := some d }
  | "--budget" :: s :: rest, o =>
    match s.toNat? with
    | some n => parseCli rest { o with budget := some n }
    | none => .error s!"invalid --budget value: {s}"
  | "--max-leaf-bytes" :: s :: rest, o =>
    match s.toNat? with
    | some n => parseCli rest { o with maxLeafBytes := n }
    | none => .error s!"invalid --max-leaf-bytes value: {s}"
  | "--max-fuel" :: s :: rest, o =>
    match s.toNat? with
    | some n => parseCli rest { o with maxFuel := some n }
    | none => .error s!"invalid --max-fuel value: {s}"
  | flag :: _, _ => .error s!"unknown or incomplete option: {flag}"

private def writeOrCheck (checkOnly : Bool) (outDir : System.FilePath)
    (files : List (String × String)) : IO Unit := do
  if !checkOnly then
    IO.FS.createDirAll outDir
  let mut mismatches : List String := []
  for (name, content) in files do
    let path := outDir / name
    if checkOnly then
      if !(← path.pathExists) then
        mismatches := mismatches ++ [s!"missing: {path}"]
      else
        let existing ← IO.FS.readFile path
        if existing != content then
          mismatches := mismatches ++ [s!"differs: {path}"]
    else
      IO.FS.writeFile path content
  if checkOnly && !mismatches.isEmpty then
    let detail := String.intercalate "\n  " mismatches
    throw (IO.userError s!"--check failed ({mismatches.length} file(s)):\n  {detail}")

private def cleanupStale (outDir : System.FilePath) (pfx : String) (keepCount : Nat) : IO Unit := do
  if !(← outDir.pathExists) then return
  for entry in ← outDir.readDir do
    let name := entry.fileName
    if name.startsWith pfx && name.endsWith ".lean" then
      let mid := ((name.drop pfx.length).dropEnd 5).toString
      match mid.toNat? with
      | some idx =>
        if idx > keepCount then
          IO.FS.removeFile entry.path
          IO.println s!"  removed stale {entry.path}"
      | none => pure ()

/-! ## Target 1: ARiSCA Standalone Checker (`arisca`) -/

private def ariscaSrcModules : List (String × List Fn) :=
  [ ("Header", LeanQbe.T.Examples.Arisca.Src.Header.fns)
  , ("Parse", LeanQbe.T.Examples.Arisca.Src.Parse.fns)
  , ("Poly", LeanQbe.T.Examples.Arisca.Src.Poly.fns)
  , ("Driver", LeanQbe.T.Examples.Arisca.Src.Driver.fns) ]

private def ariscaSuiteCfg : NvSuiteCfg :=
  { nsName := "LeanQbe.T.Examples.Arisca.Proofs.FullNv"
  , modImport := "LeanQbe.T.Examples.Arisca.Src.Module"
  , openModules :=
      [ "LeanQbe.T.Examples.Arisca.Src"
      , "LeanQbe.T.Examples.Arisca.Src.Module"
      , "LeanQbe.T.Examples.Arisca.Proofs.Full"
      , "LeanQbe.T.Examples.Arisca.Proofs.CertBridge" ]
  , srcPrefix := "LeanQbe.T.Examples.Arisca.Src."
  , modExpr := "ariscaModule"
  , modWfExpr := "ariscaModule_wf"
  , sigsName := "ariscaNvSigs"
  , utblName := "ariscaNvUTbl"
  , title := "Arisca.Proofs.FullNvCert"
  , flatImport? := some "LeanQbe.T.Examples.Arisca.Build.Flat"
  , flatFnPrefix? := some "LeanQbe.T.Examples.Arisca.Build.ariscaFlatMod.flat.f" }

private def runAriscaTarget (opts : CliOpts) : IO Unit := do
  let outDir : System.FilePath := opts.outDir.getD "LeanQbe/T/Examples/Arisca/Proofs"
  let budget := opts.budget.getD 30000
  let maxFuel := opts.maxFuel.getD 16384
  let locs := buildFnLocs ariscaSrcModules
  if (locs.toList.map (·.fn.name)) != (ariscaModule.fns.map Fn.name) then
    throw (IO.userError "ariscaSrcModules does not match ariscaModule.fns")
  let some entryLoc := findFnIdByName locs "arisca_check_bytes"
    | throw (IO.userError "arisca_check_bytes not found in ariscaModule")
  let cu ←
    match compileModuleU ariscaModule with
    | .ok c => pure c
    | .error err => throw (IO.userError s!"compileModuleU failed: {err}")
  let runReject : NvRunSpec :=
    { runName := "nvReject"
    , fnName := "arisca_check_bytes"
    , args := [0x1000, 18, 0x1012, 4, 0x1016, 0x1000]
    , initSlab := nvRejectInitSlab
    , initExpr := "nvRejectInitSlab"
    , expectedRets := [0]
    , budget := budget
    , maxFuel := maxFuel
    , roCheck? := some ("ariscaNvAigPtr", 22, "nvAigBytes ++ nvArtBytes") }
  let runMul2 : NvRunSpec :=
    { runName := "nvMul2"
    , fnName := "arisca_check_bytes"
    , args := [0x10000, 48, 0x10030, 248, 0x10128, 16000]
    , initSlab := nvMul2InitSlab
    , initExpr := "nvMul2InitSlab"
    , expectedRets := [20]
    , budget := budget
    , maxFuel := maxFuel
    , roCheck? := some ("nvMul2AigPtr", 296, "nvMul2AigBytes ++ nvMul2ArtBytes") }
  let some profRej :=
    profileCall cu.tblD cu.utbl maxFuel entryLoc.fnId runReject.args runReject.initSlab
    | throw (IO.userError s!"profileCall failed on nvReject (maxFuel={maxFuel})")
  if profRej.rets != runReject.expectedRets then
    throw (IO.userError s!"nvReject unexpected return: {profRej.rets}")
  let some profMul2 :=
    profileCall cu.tblD cu.utbl maxFuel entryLoc.fnId runMul2.args runMul2.initSlab
    | throw (IO.userError s!"profileCall failed on nvMul2 (maxFuel={maxFuel})")
  if profMul2.rets != runMul2.expectedRets then
    throw (IO.userError s!"nvMul2 unexpected return: {profMul2.rets}")
  let usedIds := unionUsedFns (collectUsedFns profRej) (collectUsedFns profMul2)
  let plansRej := planShards cu.sigs budget profRej
  let plansMul2 := planShards cu.sigs budget profMul2
  let certSrc ←
    match renderCompactMultiRunCert ariscaSuiteCfg
      ["LeanQbe.T.Examples.Arisca.Proofs.FullNvInput"]
      ariscaSrcModules cu usedIds
      [(runReject, plansRej), (runMul2, plansMul2)] with
    | .ok s => pure s
    | .error err => throw (IO.userError err)
  writeOrCheck opts.checkOnly outDir [("FullNvCert.lean", certSrc)]
  let mode := if opts.checkOnly then "CHECK OK" else "GENERATED"
  IO.println s!"[{mode}] arisca -> {outDir}/FullNvCert.lean \
    (fns={cu.sigs.length}, used={usedIds.length}, \
    rejShards={plansRej.length}/{profRej.totalSteps}steps, \
    mul2Shards={plansMul2.length}/{profMul2.totalSteps}steps)"

/-! ## Target 2: Kissat `3v8c` CDCL (`kissat`) -/

private def kissatSrcModules : List (String × List Fn) :=
  LeanQbeTest.T.KissatOracleSegs.kissatSegSpecs.map fun (nm, _, fs) => (nm, fs)

private def kissatSuiteCfg : NvSuiteCfg :=
  { nsName := "LeanQbe.T.Examples.Kissat.NvCdcl"
  , modImport := "LeanQbe.T.Examples.Kissat.Src.Full"
  , openModules := ["LeanQbe.T.Examples.Kissat.Src.Full"]
  , sigsExtraOpens := ["LeanQbe.T.Examples.Kissat"]
  , srcPrefix := "Src."
  , modExpr := "kissatModule"
  , modDisp := "Src.Full.kissatModule"
  , modWfExpr := "kissatModule_wf"
  , sigsName := "kissatSigs"
  , utblName := "cdclUTbl"
  , selfThmName := "kissatFns_self"
  , title := "Kissat.NvCdcl"
  , shortNs := "NvCdcl"
  , suiteLabel := "Kissat"
  , noProofTag := "Kissat.Proof.*"
  , shardNoProofTag := "Proof.*"
  , shardTitlePfx := "`3v8c` CDCL Checkpointed Shard"
  , runDesc := "the `3v8c` CDCL run" }

private def loadU64Req (slab : WSlab) (addr : BitVec 64) (label : String) : IO Nat := do
  match slab.load 8 addr.toNat with
  | some v => return v
  | none => throw (IO.userError s!"failed to load {label} at {addr}")

private def runKissatTarget (opts : CliOpts) : IO Unit := do
  let outDir : System.FilePath := opts.outDir.getD "LeanQbe/T/Examples/Kissat/NvCdcl"
  let budget := opts.budget.getD 15000
  let maxFuel := opts.maxFuel.getD 2048
  let locs := buildFnLocs kissatSrcModules
  if (locs.toList.map (·.fn.name)) != (kissatModule.fns.map Fn.name) then
    throw (IO.userError "kissatSrcModules does not match kissatModule.fns")
  let some solveLoc := findFnIdByName locs "kissat_solve_bytes"
    | throw (IO.userError "kissat_solve_bytes not found in kissatModule")
  let cu ←
    match compileModuleU kissatModule with
    | .ok c => pure c
    | .error err => throw (IO.userError s!"compileModuleU failed: {err}")
  let entryArgs : List Nat :=
    [nvM6CnfPtr.toNat, cdclBytes.length, cdclWorkPtr.toNat, m6NvWorkLen, 1024]
  let some prof := profileCall cu.tblD cu.utbl maxFuel solveLoc.fnId entryArgs cdclInitSlab
    | throw (IO.userError s!"profileCall failed (maxFuel={maxFuel})")
  if prof.rets != [20] then
    throw (IO.userError s!"unexpected return from kissat_solve_bytes: {prof.rets}")
  let usedIds := collectUsedFns prof
  let sub := subsetUTbl cu usedIds
  let allPlans := planShards cu.sigs budget prof
  let shardPlans :=
    match allPlans.reverse with
    | root :: revRest =>
      if root.fnId == solveLoc.fnId && root.deps.length == 1 then revRest.reverse else allPlans
    | [] => []
  let entryMap : Std.HashMap Nat UFlat :=
    sub.entries.foldl (fun m (id, uf) => m.insert id uf) {}
  let leafBlocks := usedIds.filterMap fun fnId =>
    match locs[fnId]?, entryMap[fnId]? with
    | some loc, some uf => some (renderSuiteLeafEntry kissatSuiteCfg loc uf)
    | _, _ => none
  let leafParts := partitionLeaves opts.maxLeafBytes 1120 leafBlocks
  let mut outFiles : List (String × String) :=
    [("Sigs.lean", renderSuiteSigsFile kissatSuiteCfg cu.sigs kissatSrcModules)]
  let mut partIdx := 1
  for part in leafParts do
    let src := renderSuiteLeafFile kissatSuiteCfg
      "LeanQbe.T.Examples.Kissat.NvCdcl.Sigs" partIdx part
    outFiles := outFiles ++ [(s!"UTblLeaf{partIdx}.lean", src)]
    partIdx := partIdx + 1
  outFiles := outFiles ++
    [("UTbl.lean", renderSuiteUTblFile kissatSuiteCfg
      "LeanQbe.T.Examples.Kissat.NvCdcl.Sigs"
      "LeanQbe.T.Examples.Kissat.NvCdcl.UTblLeaf"
      leafParts.length usedIds.length sub.tblD sub.utbl)]
  let mut known : List SlabRef :=
    [{ expr := "cdclInitSlab"
     , impMod := some "LeanQbe.T.Examples.Kissat.NvCdcl.Input"
     , slab := cdclInitSlab }]
  let mut maxSteps := 0
  for sp in shardPlans do
    if sp.steps > maxSteps then maxSteps := sp.steps
    let (src, known') := renderSuiteShardFile kissatSuiteCfg
      "LeanQbe.T.Examples.Kissat.NvCdcl.UTbl"
      "LeanQbe.T.Examples.Kissat.NvCdcl.Shard"
      sub.tblD cu.sigs known sp
    outFiles := outFiles ++ [(s!"Shard{sp.id}.lean", src)]
    known := known'
  if opts.emitFull then
    let some lastSp := shardPlans.getLast?
      | throw (IO.userError "planShards produced 0 shards")
    let some preprocSp := shardPlans.find? fun sp => sp.fnName == "kissat_preprocess"
      | throw (IO.userError "no kissat_preprocess shard found in plan")
    let conflicts ← loadU64Req lastSp.memOut (cdclHdrPtr + 336#64) "conflicts"
    let drState ← loadU64Req lastSp.memOut (cdclWorkBase + 8#64) "dr_state"
    let learnedLits ← loadU64Req lastSp.memOut (cdclHdrPtr + 344#64) "learned_lits"
    let searchTicks ← loadU64Req lastSp.memOut (cdclHdrPtr + 600#64) "search_ticks"
    let probings ← loadU64Req lastSp.memOut (cdclHdrPtr + 984#64) "probings"
    let inconsistent ← loadU64Req lastSp.memOut (cdclHdrPtr + 1024#64) "inconsistent"
    let preprocInc ← loadU64Req preprocSp.memOut (cdclHdrPtr + 1024#64) "preproc.inconsistent"
    let counters : CdclCounters :=
      { conflicts := conflicts, drState := drState, decisions := drState % (2 ^ 56)
      , learnedLits := learnedLits, searchTicks := searchTicks, probings := probings
      , inconsistent := inconsistent, preprocInconsistent := preprocInc }
    let rootFuel :=
      let lastMemo : UCallMemo :=
        { fnId := lastSp.fnId, args := lastSp.args, memIn := lastSp.memIn
        , rets := lastSp.rets, memOut := lastSp.memOut }
      let ufRoot := (UTbl.get sub.tblD sub.utbl solveLoc.fnId).getD .hlt
      match interpUMemo sub.tblD sub.utbl [lastMemo] 1 [] (pushListRev entryArgs [])
              ufRoot cdclInitSlab with
      | some _ => 1
      | none => prof.fuelUsed + 1
    let needPreprocImp := !lastSp.deps.contains preprocSp.id && preprocSp.id != lastSp.id
    let fullSrc := renderFullNvCdclFile sub.tblD usedIds.length shardPlans.length
      prof.totalSteps maxSteps solveLoc lastSp.id preprocSp.id needPreprocImp rootFuel counters
    outFiles := outFiles ++ [("FullNvCdcl.lean", fullSrc)]
  writeOrCheck opts.checkOnly outDir outFiles
  if !opts.checkOnly then
    cleanupStale outDir "UTblLeaf" leafParts.length
    cleanupStale outDir "Shard" shardPlans.length
  let mode := if opts.checkOnly then "CHECK OK" else "GENERATED"
  IO.println s!"[{mode}] kissat -> {outFiles.length} files in {outDir} \
    (fns={cu.sigs.length}, used={usedIds.length}, leafParts={leafParts.length}, \
    shards={shardPlans.length}, steps={prof.totalSteps})"

def main (args : List String) : IO Unit := do
  let opts ←
    match parseCli args {} with
    | .error msg => throw (IO.userError s!"{msg}\n{usageText}")
    | .ok none => IO.println usageText; return
    | .ok (some o) => pure o
  if opts.listTargets then
    IO.println "arisca"
    IO.println "kissat"
    return
  match opts.target with
  | some "arisca" => runAriscaTarget opts
  | some "kissat" => runKissatTarget opts
  | some t => throw (IO.userError s!"unknown target '{t}' (supported: arisca, kissat)")
  | none => throw (IO.userError s!"missing --target\n{usageText}")
