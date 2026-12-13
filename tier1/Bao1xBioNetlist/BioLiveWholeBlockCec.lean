/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Std.Data.HashMap
import LeanQbeNative
import Tier1.Host.CecX64
import Bao1xBioNetlist.BioElab
import LeanQbe.T.Amd64.Examples.NativeCec
import LeanQbe.T.Amd64.Examples.NativeShardCover
import LeanQbe.T.Examples.Cec.Ref.Wire
import LeanQbe.T.Examples.Cec.Seq.Aiger
import LeanQbe.T.Examples.Cec.Netlist.RMapBuilder
import LeanQbe.T.Examples.Cec.Netlist.RMapBijectivity
import LeanQbe.T.Examples.Cec.Netlist.SiliconAlign
import LeanQbe.T.Examples.Cec.Netlist.NativeWitnessEmit
import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.ModEmit
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaTypes
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioWholeBlockShards
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioWholeBlockAlign

/-!
# Baochip-1x BIO Wave-3 Whole-Block Live Native x86-64 JIT CEC Driver (`bio_live_whole_block_cec`)

Opt-in fail-closed Tier-1 executable (NOT in `defaultTargets` of `tier1/lakefile.toml`) proving
whole-block equivalence across **ALL `46 / 46` non-multiplier shards** (`11,593` FFs + `1,297` POs
= `12,890` miter outputs) + **`135 / 135` `peri_axi2ahb` functional tie-offs** directly via
LeanQbe's kernel-verified x86-64 machine-code images (`NativeCec.cecImg` &
`NativeShardCover.shardCoverImg`) loaded in-process into W^X `PROT_READ | PROT_EXEC` memory:

1. Fail-closed SHA-256 verification + elaboration of
   `$BAOCHIP_BIO_NETLIST_DIR/bio_netlist_redacted.v` via S0's `BioNetlistLocate` & S1's `BioElab`.
2. `11,849 / 11,849` bijective `RMap` (`PackedPerm16k.checkPermBijective 11849 = true`), `1,039`-PI
   & `1,297`-PO alignments, and `135 / 135` structural `peri_axi2ahb` tie-off verification.
3. Whole-block `W2AG` lowering of `qBioBdmaSiliconWrap` (`59` modular fns) + `47`-shard miter build.
4. Verified native x86-64 `NativeShardCover.shardCoverImg`: `check_mask_cover` (`rc = 1`,
   `13,146 / 13,146` covered) and `check_trim_witness` (`rc = 1`, `47 / 47` shards).
5. Verified native x86-64 `NativeCec.cecImg` (`cec_check_bytes`, `128 MiB` workspace per worker,
   4 parallel workers):
   - **`46 / 46` non-mul whole-block shards** (`36` FF + `10` PO): **`rc = 20` (UNSAT)**.
   - **`po_bridge_tieoffs_135`** (`135` functional `peri_axi2ahb` tie-offs): **`rc = 20` (UNSAT)**.
   - **Live whole-block negative-control mutant** (`mut_po_irq0` flipping `irq[0]` on the full
     miter with concrete `CEH2` `CEX_PI` hint): **`rc = 10` (SAT)**, confirming non-vacuity!
-/

set_option autoImplicit false

open LeanQbe.Native
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Cec.Netlist.RMapBuilder
open LeanQbe.T.Examples.Cec.Netlist.RMapBijectivity
open LeanQbe.T.Examples.Cec.Netlist.SiliconAlign
open LeanQbe.T.Examples.Cec.Netlist.NativeWitnessEmit
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Backend.WordAigNative
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaTypes
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioWholeBlockShards
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioWholeBlockAlign
open LeanQbe.T.Amd64.Examples.NativeCec
open LeanQbe.T.Amd64.Examples.NativeShardCover
open Bao1xBioNetlist.BioElab

private def cecWorkCapWholeBlock : Nat := 0x8000000
private def maskCoverCapWholeBlock : Nat := 16384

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

private def nextRand64 (s : UInt64) : UInt64 :=
  s * 6364136223846793005 + 1442695040888963407

/-- Fast 64-way bit-parallel `CEH2` `CEX_PI` hint finder for negative-control mutant check. -/
private def findMutantCexHints64 (p : CecProb) : Option ByteArray := Id.run do
  let nPi := p.orig.A
  let nG := p.orig.nodes.size
  let total := nPi + 1 + nG
  let mut vals : Array UInt64 := Array.replicate total 0
  let mut rng : UInt64 := 0x9e3779b97f4a7c15
  for round in [0:32] do
    vals := vals.set! 0 0
    for k in [0:nPi] do
      rng := nextRand64 rng
      let w : UInt64 :=
        if round == 0 then rng ||| nextRand64 rng
        else if round == 1 then rng &&& nextRand64 rng
        else rng
      vals := vals.set! (k + 1) w
    for i in [0:nG] do
      let (la, lb) := p.orig.nodes[i]!
      let va := vals.getD (la >>> 1).toNat 0
      let vb := vals.getD (lb >>> 1).toNat 0
      let ea := if (la &&& 1) == 1 then ~~~va else va
      let eb := if (lb &&& 1) == 1 then ~~~vb else vb
      vals := vals.set! (nPi + 1 + i) (ea &&& eb)
    let mut diff : UInt64 := 0
    for (l1, l2) in p.outs do
      let v1 := vals.getD (l1 >>> 1).toNat 0
      let v2 := vals.getD (l2 >>> 1).toNat 0
      let e1 := if (l1 &&& 1) == 1 then ~~~v1 else v1
      let e2 := if (l2 &&& 1) == 1 then ~~~v2 else v2
      diff := diff ||| (e1 ^^^ e2)
    if diff != 0 then
      let mut lane : Nat := 0
      for b in [0:64] do
        if ((diff >>> b.toUInt64) &&& 1) == 1 then lane := b; break
      let nWords := (nPi + 31) / 32
      let mut piWords : Array UInt32 := Array.replicate nWords 0
      for k in [0:nPi] do
        let w := vals.getD (k + 1) 0
        if ((w >>> lane.toUInt64) &&& 1) == 1 then
          let wi := k / 32
          let bit := (1 : UInt32) <<< (k % 32).toUInt32
          piWords := piWords.set! wi (piWords[wi]! ||| bit)
      return some (ByteArray.mk (encodeCecHints [.cexPi piWords]).toArray)
  return none

private def parseJobsArg : List String → Nat
  | "--jobs" :: n :: _ => max 1 (min 8 (n.toNat?.getD 4))
  | _ :: rest => parseJobsArg rest
  | [] => 4

public def main (args : List String) : IO UInt32 := do
  let tStart ← IO.monoMsNow
  let maxJobs := parseJobsArg args
  IO.println "=== W3-A M1: Baochip-1x BIO Whole-Block Live Native x86-64 JIT CEC ==="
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
  let tImg1 ← IO.monoMsNow
  IO.println <| s!"  Loaded x86-64 JIT images (cecImg={cecImg.text.size} B, " ++
    s!"shardCoverImg={shardCoverImg.text.size} B) in {tImg1 - tImg0} ms"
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
  -- 3. Bijective 11,849-FF RMap + PI/PO + 135 bridge tie-offs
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
  IO.println <| s!"  Alignment OK: 11849/11849 FFs bijective, 1039 PIs, 1297 POs, " ++
    s!"135/135 bridge tie-offs (constExact={constTieCnt}, dyn={dynTies.size})"
  let fullRMap := rmapOfPackedPerm 11849 fwd 0 piAl.goldPiConsts
  let _ ← IO.ofExcept (verifyBijectivePermRMap fullRMap 11849 true)
  -- 4. Lower Gold qBioBdmaSiliconWrap via W2AG + remap Impl + trim 47 shards
  let tGold0 ← IO.monoMsNow
  let idPo := Array.range BioBdmaOut.qtype.size
  let idRmap := Array.ofFn (n := BioBdmaState.qtype.size) fun i => UInt32.ofNat (2 * i.val)
  let (gGold, _) ← IO.ofExcept <|
    compileModWordPkgToGoldAndMwwBA bioBdmaModWordPkg
      BioBdmaSiliconWrapIn.qtype.size BioBdmaState.qtype.size BioBdmaOut.qtype.size
      {} piAl.goldPiConsts idPo idRmap 0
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
  -- 6. Native x86-64 CEC on po_bridge_tieoffs_135 (135 functional bridge tie-offs)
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
  -- 7. Native x86-64 CEC on ALL 46 non-mul whole-block shards (4-way parallel batches)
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
      IO.println <| s!"    [{k}/46] {tw.name}: nOuts={tw.nOuts}, coiGates={tw.nGates}, " ++
        s!"rc={rc} in {dt} ms"
      if rc != 20 then
        throw <| IO.userError s!"FAILED: shard [{k}] `{tw.name}` returned rc={rc} != 20!"
      passed := passed + 1
      totalNonMulOuts := totalNonMulOuts + tw.nOuts
    batchStart := hi
  let tCec1 ← IO.monoMsNow
  IO.println <| s!"  ALL {passed}/46 NON-MUL WHOLE-BLOCK SHARDS ({totalNonMulOuts} outputs) " ++
    s!"PASSED x86-64 CEC rc=20 UNSAT in {tCec1 - tCec0} ms " ++
    s!"(jobs={maxJobs}, slowest={slowestNm} {slowestMs} ms)"
  -- 8. Live negative-control mutant on whole-block miter (flip irq[0] PO -> expect rc=10 SAT!)
  let tMut0 ← IO.monoMsNow
  let some irqIdx := (buildPathBitIndexMap BioBdmaOut.qtype).get? (["irq"], 0)
    | throw <| IO.userError "FAILED: missing irq[0] in BioBdmaOut"
  let gGoldMut : AigerSeq :=
    { gGold with outs := gGold.outs.set! irqIdx (gGold.outs.getD irqIdx 0 ^^^ 1) }
  let (mutProb, mutOutsArr, _) ← IO.ofExcept (fastBuildStepMiterProb gGoldMut gImpl fullRMap)
  let mutTw ← IO.ofExcept (trimCecProbShard "mut_po_irq0" mutProb mutOutsArr #[irqIdx])
  let some mutHints := findMutantCexHints64 mutTw.subProb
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
  IO.println <| s!"=== M1 COMPLETE: 46/46 non-mul shards (11,593 FFs + 1,297 POs = 12,890 outs) " ++
    s!"+ 135/135 bridge tie-offs rc=20 UNSAT, 47/47 ShardCover rc=1, mut rc=10 SAT | " ++
    s!"total={tEnd - tStart} ms, peak_rss={rssStr} ==="
  return 0
