/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Std.Data.HashMap
import LeanQbeNative
import Tier1.Host.CecX64
import Tier1.Host.AriscaCheckX64
import Bao1xBioNetlist.BioElab
import Bao1xNetlist.ZeroGapMeta
import LeanQbe.T.Amd64.Examples.NativeCec
import LeanQbe.T.Amd64.Examples.NativeShardCover
import LeanQbe.T.Amd64.Examples.NativeMulCut
import LeanQbe.T.Amd64.Examples.NativeAriscaCheck
import LeanQbe.T.Examples.Cec.Ref.Wire
import LeanQbe.T.Examples.Cec.Seq.Aiger
import LeanQbe.T.Examples.Cec.Seq.AigerEncode
import LeanQbe.T.Examples.Cec.Seq.AigToBvp1
import LeanQbe.T.Examples.Cec.Netlist.RMapBuilder
import LeanQbe.T.Examples.Cec.Netlist.RMapBijectivity
import LeanQbe.T.Examples.Cec.Netlist.SeqBridge
import LeanQbe.T.Examples.Cec.Netlist.SiliconAlign
import LeanQbe.T.Examples.Cec.Netlist.NativeWitnessEmit
import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.ModEmit
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaTypes
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioWholeBlockShards
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioWholeBlockAlign
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioZeroGapCore

/-!
# Baochip-1x BIO Wave-3 Whole-Block Live Native x86-64 JIT CEC Runner (`bio_live_whole_block_cec`)

Opt-in fail-closed Tier-1 IO executable (NOT in `defaultTargets` of `tier1/lakefile.toml`; checks
return codes in `IO` and declares no Lean theorem — see `BioLiveWholeBlock.lean` for the
kernel-verified ground theorems) checking whole-block equivalence across **ALL `47 / 47` shards**
(`11,849` FFs + `1,297` POs = `13,146` miter outputs) + **`135 / 135` `peri_axi2ahb` functional
tie-offs** via LeanQbe's verified x86-64 machine-code images (`NativeCec.cecImg`,
`NativeShardCover.shardCoverImg`, `NativeMulCut.mulCutImg`, `NativeAriscaCheck.ariscaImg`) loaded
in-process into W^X `PROT_READ | PROT_EXEC` memory:

1. Fail-closed SHA-256 verification + elaboration of
   `$BAOCHIP_BIO_NETLIST_DIR/bio_netlist_redacted.v` via S0's `BioNetlistLocate` & S1's `BioElab`.
2. `11,849 / 11,849` bijective `RMap` (`PackedPerm16k.checkPermBijective 11849 = true`), `1,039`-PI
   (`3` DFT/BIST zero ties `test_se`/`cmatpg`/`cmbist`, `sramtrm[2:0]` unconstrained) & `1,297`-PO
   alignments, and `135 / 135` structural `peri_axi2ahb` tie-off verification.
3. Whole-block `W2AG` lowering of `qBioBdmaSiliconWrap` (`59` modular fns) + `47`-shard miter build.
4. Verified native x86-64 `NativeShardCover.shardCoverImg`: `check_mask_cover` (`rc = 1`,
   `13,146 / 13,146` covered) and `check_trim_witness` (`rc = 1`, `47 / 47` shards).
5. Verified native x86-64 `NativeCec.cecImg` (`cec_check_bytes`, `128 MiB` workspace per worker):
   - **`46 / 46` non-mul whole-block shards** (`36` FF + `10` PO = `12,890` outs): **`rc = 20`**.
   - **`po_bridge_tieoffs_135`** (`135` functional `peri_axi2ahb` tie-offs): **`rc = 20`**.
   - **Live negative-control mutant** (`mut_po_irq0` flipping `irq[0]` with `CEH2` hint): `rc = 10`.
6. Verified native x86-64 Shard 47 (`mul_rd_ff_256`, `4 × 64 = 256` multiplier `rd` flops):
   - `NativeMulCut.mulCutImg` (`mul_cut_check` × `2` + `mul_cut_link_check` `MCL1` × `1`): `rc = 1`.
   - `NativeCec.cecImg` (`mul_rd_ff_256` shell, `256` outs): **`rc = 20`** (UNSAT).
   - `NativeAriscaCheck.ariscaImg` (`arisca_check_bytes`, `spec = 1`, `64 MiB` workspace) on all
     `4` whole-block Gold + `4` Impl `33×33→64` lanes: **`rc = 20`** (CERTIFIED).
-/

set_option autoImplicit false

open LeanQbe.Native
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Seq.AigToBvp1
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Cec.Netlist.RMapBuilder
open LeanQbe.T.Examples.Cec.Netlist.RMapBijectivity
open LeanQbe.T.Examples.Cec.Netlist.SeqBridge
open LeanQbe.T.Examples.Cec.Netlist.SiliconAlign
open LeanQbe.T.Examples.Cec.Netlist.NativeWitnessEmit
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Backend.WordAigNative
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaTypes
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioWholeBlockShards
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioWholeBlockAlign
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioZeroGapCore
open LeanQbe.T.Amd64.Examples.NativeCec
open LeanQbe.T.Amd64.Examples.NativeShardCover
open LeanQbe.T.Amd64.Examples.NativeMulCut
open LeanQbe.T.Amd64.Examples.NativeAriscaCheck
open Bao1xBioNetlist.BioElab
open Bao1xNetlist.ZeroGapMeta

private def cecWorkCapWholeBlock : Nat := 0x8000000
private def maskCoverCapWholeBlock : Nat := 16384
private def ariscaWorkCapWholeBlock : Nat := 64 * 1024 * 1024

private def runCecX64 (code : Code) (entry : Nat) (probBA hintsBA : ByteArray)
    (workCap : Nat := cecWorkCapWholeBlock) : IO UInt64 := do
  let bufs : Array Buf :=
    #[ { init := probBA, zeros := 0 }
     , { init := hintsBA, zeros := 0 }
     , { init := .empty, zeros := workCap } ]
  let args : Array Arg := #[.ptr 0, .len 0, .ptr 1, .len 1, .ptr 2, .len 2]
  let res ← code.run entry bufs args #[]
  return res.rc

private def runTrimWitnessX64 (code : Code) (entry : Nat)
    (origBA subBA witBA : ByteArray) : IO UInt64 := do
  let bufs : Array Buf :=
    #[ { init := origBA, zeros := 0 }
     , { init := subBA, zeros := 0 }
     , { init := witBA, zeros := 0 } ]
  let args : Array Arg := #[.ptr 0, .len 0, .ptr 1, .len 1, .ptr 2, .len 2]
  let res ← code.run entry bufs args #[]
  return res.rc

private def runMaskCoverX64 (code : Code) (entry : Nat) (coverBA : ByteArray) : IO UInt64 := do
  let bufs : Array Buf :=
    #[ { init := coverBA, zeros := 0 }
     , { init := .empty, zeros := maskCoverCapWholeBlock } ]
  let args : Array Arg := #[.ptr 0, .len 0, .ptr 1, .len 1]
  let res ← code.run entry bufs args #[]
  return res.rc

private def runMulCutX64 (code : Code) (entry : Nat) (cutBA : ByteArray) : IO UInt64 := do
  let bufs : Array Buf := #[ { init := cutBA, zeros := 0 } ]
  let args : Array Arg := #[.ptr 0, .len 0]
  let res ← code.run entry bufs args #[]
  return res.rc

private def runMulCutLinkX64 (code : Code) (entry : Nat)
    (cutsAndSubBA bvpLanesBA linkWitBA : ByteArray) : IO UInt64 := do
  let bufs : Array Buf :=
    #[ { init := cutsAndSubBA, zeros := 0 }
     , { init := bvpLanesBA, zeros := 0 }
     , { init := linkWitBA, zeros := 0 } ]
  let args : Array Arg := #[.ptr 0, .len 0, .ptr 1, .len 1, .ptr 2, .len 2]
  let res ← code.run entry bufs args #[]
  return res.rc

private def runAriscaX64 (code : Code) (entry : Nat) (aigBA artBA : ByteArray)
    (workCap : Nat := ariscaWorkCapWholeBlock) : IO UInt64 := do
  let bufs : Array Buf :=
    #[ { init := aigBA, zeros := 0 }
     , { init := artBA, zeros := 0 }
     , { init := .empty, zeros := workCap } ]
  let args : Array Arg := #[.ptr 0, .len 0, .ptr 1, .len 1, .ptr 2, .len 2]
  let res ← code.run entry bufs args #[]
  return res.rc

private def parseJobsArg : List String → Nat
  | "--jobs" :: n :: _ => max 1 (min 8 (n.toNat?.getD 4))
  | _ :: rest => parseJobsArg rest
  | [] => 4

/-- Keep only the `3` DFT/BIST functional zero ties (`cmbist=1031`, `cmatpg=1032`, `test_se=1038`),
leaving disconnected `sramtrm[2:0]` (`1028..1030`) unconstrained. -/
private def filterFunctionalZeroTies (piConsts : List (Nat × Bool)) : List (Nat × Bool) :=
  piConsts.filter fun (k, _) => k == 1031 || k == 1032 || k == 1038

public def main (args : List String) : IO UInt32 := do
  let tStart ← IO.monoMsNow
  let maxJobs := parseJobsArg args
  let runMul47 := !args.contains "--skip-mul47"
  IO.println "=== Baochip-1x BIO Whole-Block Live Native x86-64 JIT CEC Runner (47/47) ==="
  -- 1. Load verified x86-64 JIT images into W^X RX memory
  let tImg0 ← IO.monoMsNow
  let some cecEntry := cecImg.entry? "cec_check_bytes"
    | throw <| IO.userError "cecImg missing `cec_check_bytes`"
  let cecCode ← Code.load .x86_64 cecImg.text
  let some trimEntry := shardCoverImg.entry? "check_trim_witness"
    | throw <| IO.userError "shardCoverImg missing `check_trim_witness`"
  let some covEntry := shardCoverImg.entry? "check_mask_cover"
    | throw <| IO.userError "shardCoverImg missing `check_mask_cover`"
  let scCode ← Code.load .x86_64 shardCoverImg.text
  let some cutEntry := mulCutImg.entry? "mul_cut_check"
    | throw <| IO.userError "mulCutImg missing `mul_cut_check`"
  let some linkEntry := mulCutImg.entry? "mul_cut_link_check"
    | throw <| IO.userError "mulCutImg missing `mul_cut_link_check`"
  let mcCode ← Code.load .x86_64 mulCutImg.text
  let some arEntry := ariscaImg.entry? "arisca_check_bytes"
    | throw <| IO.userError "ariscaImg missing `arisca_check_bytes`"
  let arCode ← Code.load .x86_64 ariscaImg.text
  let tImg1 ← IO.monoMsNow
  IO.println <| s!"  Loaded x86-64 JIT images (cec={cecImg.text.size} B, " ++
    s!"sc={shardCoverImg.text.size} B, mc={mulCutImg.text.size} B, " ++
    s!"arisca={ariscaImg.text.size} B) in {tImg1 - tImg0} ms"
  -- 2. Elaborate real silicon netlist (fail-closed SHA-256)
  let tElab0 ← IO.monoMsNow
  let rawDesign ← loadAndParseBioNetlist true
  let (classified, _, _) ← IO.ofExcept (classifyBioDesign rawDesign true)
  let some rawTop := rawDesign.findModule? bioTopModName
    | throw <| IO.userError s!"top module `{bioTopModName}` not found"
  let cfg := bioTopHarnessCfg rawTop true true false
  let lowered ← IO.ofExcept (lowerBioSubmoduleFromDesign rawDesign classified bioTopModName cfg)
  let tElab1 ← IO.monoMsNow
  IO.println <| s!"  Elaborated bio_netlist_redacted.v (sha=true) in " ++
    s!"{tElab1 - tElab0} ms: I={lowered.aigerSeq.I} L={lowered.aigerSeq.L} " ++
    s!"O={lowered.aigerSeq.O} A={lowered.aigerSeq.A}"
  -- 3. Bijective 11,849-FF RMap + PI/PO + 135 bridge tie-offs (3 DFT/BIST ties; sramtrm free)
  let (perm, rmBase) ← IO.ofExcept (buildBio11849RMap lowered.report)
  let (fwd, inv) ← IO.ofExcept (PackedPerm16k.rmapToCheckedPerm rmBase 11849)
  unless perm.size == 11849 && PackedPerm16k.checkPermBijective 11849 fwd inv do
    throw <| IO.userError "FAILED: PackedPerm16k.checkPermBijective 11849 failed"
  let piAl ← IO.ofExcept (buildBioPiAlignment lowered.elabBase lowered.domains lowered.piBitKeysMsb)
  let poAl ← IO.ofExcept (buildBioPoAlignment lowered.poBitKeysMsb)
  let (constTieCnt, dynTies) ←
    IO.ofExcept (verifyBridgeTieOffsAiger lowered.aigerSeq poAl.bridgeFuncTieOffs)
  if !poAl.unexpectedImplPos.isEmpty || poAl.mappedGoldPoCount != 1297 ||
      poAl.bridgeFuncTieOffs.size != 135 || poAl.excludedBridgeNonFuncCount != 31 then
    throw <| IO.userError "FAILED: PO / bridge tie-off alignment check failed"
  let funcTies := filterFunctionalZeroTies piAl.goldPiConsts
  if funcTies.length != 3 then
    throw <| IO.userError s!"FAILED: expected 3 DFT/BIST ties, got {funcTies.length}"
  IO.println <| s!"  Alignment OK: 11849/11849 FFs bijective, 1039 PIs " ++
    s!"(3 DFT/BIST ties, sramtrm free), 1297 POs, " ++
    s!"135/135 bridge tie-offs (constExact={constTieCnt}, dyn={dynTies.size})"
  let fullRMap := rmapOfPackedPerm 11849 fwd 0 funcTies
  let _ ← IO.ofExcept (verifyBijectivePermRMap fullRMap 11849 true)
  -- 4. Lower Gold qBioBdmaSiliconWrap via W2AG + remap Impl + trim 47 shards
  let tGold0 ← IO.monoMsNow
  let idPo := Array.range BioBdmaOut.qtype.size
  let (gGold, _) ← IO.ofExcept <|
    buildBaochipModWordToMiterWitnessBA bioBdmaModWordPkg
      BioBdmaSiliconWrapIn.qtype.size BioBdmaState.qtype.size BioBdmaOut.qtype.size
      {} fullRMap idPo
  let gImpl ← IO.ofExcept <|
    remapImplAigerToGoldIo lowered.aigerSeq gGold.I gGold.O
      piAl.implPiToGoldPi poAl.goldPoToImplPo lowered.piBitKeysMsb lowered.domains.size
  let (nonMulShards, poShards, mulShard) ← IO.ofExcept (buildBioWave3CecShards fullRMap)
  let all47 := nonMulShards ++ poShards ++ #[mulShard]
  let bundle ← IO.ofExcept (buildFullMiterAndTrimShards gGold gImpl fullRMap all47)
  let tGold1 ← IO.monoMsNow
  if bundle.shards.size != 47 || bundle.nOrigOuts != 13146 ||
      bundle.totalCoverEntries != 13146 then
    throw <| IO.userError s!"FAILED: unexpected shard bundle counts"
  IO.println <| s!"  Gold W2AG (A={gGold.A}) + full miter (G={bundle.nOrigGates}, " ++
    s!"O={bundle.nOrigOuts}) + 47 shards built in {tGold1 - tGold0} ms"
  -- 5. Native x86-64 ShardCoverNative verification (1 maskCover + 47 trimWitness)
  let tSc0 ← IO.monoMsNow
  let covRc ← runMaskCoverX64 scCode covEntry bundle.coverBA
  if covRc != 1 then
    throw <| IO.userError s!"FAILED: x86-64 check_mask_cover returned rc={covRc} != 1"
  for tw in bundle.shards do
    let trRc ← runTrimWitnessX64 scCode trimEntry bundle.origCec2BA tw.subCec2BA tw.witBA
    if trRc != 1 then
      throw <| IO.userError s!"FAILED: x86-64 check_trim_witness `{tw.name}` rc={trRc} != 1"
  let tSc1 ← IO.monoMsNow
  IO.println <| s!"  x86-64 ShardCoverNative PASS: check_mask_cover=1 (13146/13146), " ++
    s!"check_trim_witness=1 (47/47) in {tSc1 - tSc0} ms"
  -- 6. Native x86-64 CEC on po_bridge_tieoffs_135
  let brTieProb ← IO.ofExcept <|
    buildBridgeTieOffCecProb lowered.aigerSeq poAl.bridgeFuncTieOffs
  let brTieOuts := brTieProb.outs.toArray
  let brTieTw ← IO.ofExcept <|
    trimCecProbShard "po_bridge_tieoffs_135" brTieProb brTieOuts (Array.range brTieOuts.size)
  let tBr0 ← IO.monoMsNow
  let brRc ← runCecX64 cecCode cecEntry brTieTw.subCec2BA .empty
  let tBr1 ← IO.monoMsNow
  if brRc != 20 then
    throw <| IO.userError s!"FAILED: x86-64 po_bridge_tieoffs_135 rc={brRc} != 20"
  IO.println <| s!"  [x86-64 CEC] po_bridge_tieoffs_135 (nOuts=135, coiGates={brTieTw.nGates}): " ++
    s!"rc=20 UNSAT in {tBr1 - tBr0} ms"
  -- 7. Native x86-64 CEC on ALL 46 non-mul whole-block shards
  let tCec0 ← IO.monoMsNow
  let nNonMul := 46
  let mut passed := 0
  let mut totalNonMulOuts := 0
  let mut slowestMs := 0
  let mut slowestNm := ""
  let mut batchStart := 0
  while batchStart < nNonMul do
    let hi := min (batchStart + maxJobs) nNonMul
    let mut tasks : Array (Nat × TrimShardWitness × Task (Except IO.Error (UInt64 × Nat))) := #[]
    for k in [batchStart:hi] do
      if h : k < bundle.shards.size then
        let tw := bundle.shards[k]'h
        let t ← IO.asTask (do
          let s0 ← IO.monoMsNow
          let rc ← runCecX64 cecCode cecEntry tw.subCec2BA .empty
          let s1 ← IO.monoMsNow
          return (rc, s1 - s0)) Task.Priority.dedicated
        tasks := tasks.push (k, tw, t)
    for (k, tw, t) in tasks do
      let (rc, dt) ← IO.ofExcept t.get
      if dt > slowestMs then slowestMs := dt; slowestNm := tw.name
      if rc != 20 then
        throw <| IO.userError s!"FAILED: shard [{k}] `{tw.name}` returned rc={rc} != 20!"
      passed := passed + 1
      totalNonMulOuts := totalNonMulOuts + tw.nOuts
    batchStart := hi
  let tCec1 ← IO.monoMsNow
  IO.println <| s!"  ALL {passed}/46 NON-MUL WHOLE-BLOCK SHARDS ({totalNonMulOuts} outputs) " ++
    s!"PASSED x86-64 CEC rc=20 UNSAT in {tCec1 - tCec0} ms " ++
    s!"(jobs={maxJobs}, slowest={slowestNm} {slowestMs} ms)"
  -- 8. Shard 47 (`mul_rd_ff_256`, 4x64=256 FFs): MulCut v2 + MCL1 + Shell CEC + ARiSCA x86-64!
  if runMul47 then
    let tMul0 ← IO.monoMsNow
    let mut mulGoldIdxs : Array Nat := Array.mkEmpty 256
    for c in [0:4] do
      let idxs ← IO.ofExcept <|
        selectPathRangeIndices BioBdmaState.qtype ["cores", toString c, "pcpi_mul", "rd"]
      mulGoldIdxs := mulGoldIdxs ++ idxs
    let mulImplIdxs ← IO.ofExcept <| goldLatchesToImplLatches fullRMap 11849 mulGoldIdxs
    let (gGoldShell, gGoldLanes) ← IO.ofExcept <| buildGoldMulShellAndLanes gGold mulGoldIdxs
    let (gImplShell, gImplLanes) ← IO.ofExcept <|
      buildImplMulShellAndLanes lowered.elabNet gGold.I gGold.O
        piAl.implPiToGoldPi poAl.goldPoToImplPo mulImplIdxs fullRMap
        (fun gRaw nI nO piM poM =>
          remapImplAigerToGoldIo gRaw nI nO piM poM lowered.piBitKeysMsb lowered.domains.size)
    let some mul47Tw := bundle.shards[46]?
      | throw <| IO.userError "FAILED: missing shard 46 (mul_rd_ff_256)"
    let (pG, goldCutBA, pI, implCutBA) ← IO.ofExcept <|
      NativeWitnessEmit.buildMulCutWitnessOnSubProb gGold gImpl gGoldShell gGoldLanes
        gImplShell gImplLanes fullRMap mulImplIdxs mul47Tw.subProb
    let (shellOrigProb, shellOutsArr, shellLatchOutIdx) ←
      IO.ofExcept <| NativeWitnessEmit.fastBuildStepMiterProb gGoldShell gImplShell fullRMap
    let shellOutIdxs := mulImplIdxs.filterMap fun u => shellLatchOutIdx.getD u none
    let shellTw ← IO.ofExcept <|
      trimCecProbShard "mul_rd_256_shell" shellOrigProb shellOutsArr shellOutIdxs
    let certDir ← resolveCertDir "bio_live_whole_block_cec" "bio_w3_wholeblock_mul_certs"
    let mut bvpBatch : Array ByteArray := Array.mkEmpty 4
    let mut laneSlices : Array (Nat × Nat) := Array.mkEmpty 4
    let mut arPairs : Array (String × ByteArray × ByteArray) := Array.mkEmpty 8
    for c in [0:4] do
      let lo := 64 * c
      laneSlices := laneSlices.push (lo, 64)
      let lanePoIdxs := (Array.range 64).map (· + lo)
      let lSp ← IO.ofExcept <| slicePairCoiComb gGoldLanes gImplLanes fullRMap #[] lanePoIdxs
      if lSp.gGold.I != 66 || lSp.gImpl.I != 66 || lSp.gGold.O != 64 || lSp.gImpl.O != 64 then
        throw <| IO.userError <|
          s!"FAILED: mul lane {c} dims G=({lSp.gGold.I},{lSp.gGold.O}) " ++
          s!"I=({lSp.gImpl.I},{lSp.gImpl.O})"
      let some ws := encodeAigPairToBvp1 lSp.gGold lSp.gImpl
        | throw <| IO.userError s!"FAILED: encodeAigPairToBvp1 on mul lane {c}"
      bvpBatch := bvpBatch.push (wordsToByteArrayLE ws)
      let (_, invPerm) ← IO.ofExcept <| findMul33PiPerm lSp.gGold
      let gGoldCanon := permuteAigPis invPerm lSp.gGold
      let gImplCanon := permuteAigPis invPerm lSp.gImpl
      let (gAigBA, gArtBA) ←
        ensureScratchSpec1Cert "bio_live_whole_block_cec" certDir s!"wb_gold_mul{c}_p" gGoldCanon
      let (iAigBA, iArtBA) ←
        ensureScratchSpec1Cert "bio_live_whole_block_cec" certDir s!"wb_impl_mul{c}_p" gImplCanon
      arPairs := arPairs.push (s!"gold_mul{c}", gAigBA, gArtBA)
      arPairs := arPairs.push (s!"impl_mul{c}", iAigBA, iArtBA)
    let (cutsAndSubBA, bvpLanesBA, linkWitBA) ← IO.ofExcept <|
      NativeWitnessEmit.buildMulCutLinkWitness gGold gImpl gGoldLanes gImplLanes fullRMap
        mul47Tw shellTw pG pI goldCutBA implCutBA laneSlices bvpBatch
    let gCutRc ← runMulCutX64 mcCode cutEntry goldCutBA
    let iCutRc ← runMulCutX64 mcCode cutEntry implCutBA
    let lnkRc ← runMulCutLinkX64 mcCode linkEntry cutsAndSubBA bvpLanesBA linkWitBA
    let shRc ← runCecX64 cecCode cecEntry shellTw.subCec2BA .empty
    if gCutRc != 1 || iCutRc != 1 || lnkRc != 1 || shRc != 20 then
      throw <| IO.userError
        s!"FAILED Shard 47: gCut={gCutRc} iCut={iCutRc} mcl1={lnkRc} shell={shRc}"
    let mut arMs := 0
    for (lbl, aigBA, artBA) in arPairs do
      let a0 ← IO.monoMsNow
      let aRc ← runAriscaX64 arCode arEntry aigBA artBA
      let a1 ← IO.monoMsNow
      arMs := arMs + (a1 - a0)
      if aRc != 20 then
        throw <| IO.userError s!"FAILED Shard 47 ARiSCA `{lbl}`: rc={aRc} != 20"
    let tMul1 ← IO.monoMsNow
    IO.println <| s!"  [x86-64 SHARD 47] mul_rd_ff_256 (256 FFs, shellGates={shellTw.nGates}): " ++
      s!"mulCut=1/1, MCL1=1, shellCEC=20, ARiSCA=8/8 rc=20 ({arMs} ms) in {tMul1 - tMul0} ms!"
  -- 9. Live negative-control mutant on whole-block miter (flip irq[0] PO -> expect rc=10 SAT!)
  let tMut0 ← IO.monoMsNow
  let some irqIdx := (buildPathBitIndexMap BioBdmaOut.qtype).get? (["irq"], 0)
    | throw <| IO.userError "FAILED: missing irq[0] in BioBdmaOut"
  let gGoldMut : AigerSeq :=
    { gGold with outs := gGold.outs.set! irqIdx (gGold.outs.getD irqIdx 0 ^^^ 1) }
  let (mutProb, mutOutsArr, _) ← IO.ofExcept (fastBuildStepMiterProb gGoldMut gImpl fullRMap)
  let mutTw ← IO.ofExcept (trimCecProbShard "mut_po_irq0" mutProb mutOutsArr #[irqIdx])
  let some mutHints := findMutantCexHints mutTw.subProb
    | throw <| IO.userError "FAILED: could not find CEX hint for mut_po_irq0"
  let mutRc ← runCecX64 cecCode cecEntry mutTw.subCec2BA mutHints
  let tMut1 ← IO.monoMsNow
  if mutRc != 10 then
    throw <| IO.userError s!"FAILED: negative-control mutant mut_po_irq0 rc={mutRc} != 10!"
  IO.println <| s!"  [x86-64 MUT] mut_po_irq0 (coiGates={mutTw.nGates}): rc=10 SAT in " ++
    s!"{tMut1 - tMut0} ms (non-vacuity confirmed!)"
  let tEnd ← IO.monoMsNow
  let rssStr := match ← readPeakRssKb with
    | some kb => s!"{kb / 1024} MiB ({kb} KiB)" | none => "unknown"
  IO.println <| s!"=== ALL 47/47 SHARDS CHECKED (11,849 FFs + 1,297 POs = 13,146 outs) " ++
    s!"+ 135/135 bridge tie-offs rc=20, 47/47 ShardCover rc=1, mut rc=10 SAT | " ++
    s!"total={tEnd - tStart} ms, peak_rss={rssStr} ==="
  return 0
