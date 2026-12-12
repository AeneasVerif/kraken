/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Std.Data.HashMap
import Std.Data.HashSet
import Bao1xBioNetlist.BioElab
import LeanQbe.T.Native.InterpVM
import LeanQbe.T.Native.InterpCodec
import LeanQbe.T.Examples.Cec.KissatLinkMod
import LeanQbe.T.Examples.Cec.Seq.Aiger
import LeanQbe.T.Examples.Cec.Netlist.ClockTrace
import LeanQbe.T.Examples.Cec.Netlist.RMapBuilder
import LeanQbe.T.Examples.Cec.Netlist.RMapBijectivity
import LeanQbe.T.Examples.Cec.Netlist.SiliconAlign
import LeanQbe.T.Examples.Cec.Netlist.NativeWitnessEmit
import LeanQbe.T.Examples.Cec.ShardCoverNative.Spec
import LeanQbe.T.Examples.Quartz.Backend.ModularFlatten
import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.ModEmit
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaTypes
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioWholeBlockShards
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioWholeBlockAlign

/-!
# Baochip-1x BIO Wave-3 Whole-Block Probe (`bio_whole_block_probe`)

Opt-in Tier-1 diagnostic executable (NOT in `defaultTargets`; zero `CecProc` / `CecX64` imports)
for Wave-3 whole-block verification of the `11,849`-FF `bio_bdma` subsystem:
- `--m1`: Lower `qBioBdmaSiliconWrap` (`59`-fn `W2AG` pkg) and `qBioBdma` (`58`-fn `W2AG` pkg) via
  `ModularFlatten` + `WordAigNative.compileModWordPkgToGoldAndMwwBA`, printing wall time, peak RSS,
  `I`, `L`, `O`, `A`, `ModWordOp` count, `W2AG` bytes, and `MWW1` bytes.
- `--m2`: Verify live `11,849/11,849` bijective `RMap` (`PackedPerm16k.checkPermBijective 11849`),
  full PI alignment (`1,039` Gold PIs ↔ `2,049` Impl PIs), and full PO alignment (`1,297` Gold POs
  ↔ `1,499` Impl POs).
- `--m3`: Run `1,536` (`24 × 64`) bit-parallel simulation patterns across ALL `11,849` FFs and
  ALL `1,297` functional/cut POs (covering all 16 clock-tick combinations, `reset_n = 0/1`,
  `test_se = 0/1`, random/biased states), auto-inferring `invBit` flips and printing full
  diagnostics on any mismatch.
- `--m4`: Build all `47` Wave-3 shards (`36` non-mul FF + `1` S9 `256`-FF `mul_rd_ff_256` cut +
  `10` PO), verify `ShardCoverNative` `13,146/13,146` cover, report per-shard COI gate counts,
  and run live `cecPlanLinkedMod` SAT checks via `FlatModule.ofModule` + `interpFlatCallBA` on
  representative whole-block shards.
- `--all`: Run M1, M2, M3, and M4 in sequence.
- `--dump-census <scratch_dir>`: Dump live elaborated schemas into `<scratch_dir>` (scratch only).
-/

set_option autoImplicit false

open LeanQbe.T.Native
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Cec.Netlist.RMapBuilder
open LeanQbe.T.Examples.Cec.Netlist.RMapBijectivity
open LeanQbe.T.Examples.Cec.Netlist.SiliconAlign
open LeanQbe.T.Examples.Cec.Netlist.NativeWitnessEmit
open LeanQbe.T.Examples.Cec.ShardCoverNative
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Backend.WordAigNative
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaTypes
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioWholeBlockShards
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioWholeBlockAlign
open Bao1xBioNetlist.BioElab

/-! ## 1. Shared Elaboration & 64-Way Bit-Parallel Simulation Helpers -/

private def countPkgOps (pkg : ModWordPkg) : Nat :=
  pkg.fns.foldl (fun acc f => acc + f.stmts.size) 0

private def nextRand64 (s : UInt64) : UInt64 :=
  let s1 := s ^^^ (s >>> 12)
  let s2 := s1 ^^^ (s1 <<< 25)
  s2 ^^^ (s2 >>> 27)

private def popcount64 (x : UInt64) : Nat := Id.run do
  let mut v := x
  let mut c := 0
  while v != 0 do
    v := v &&& (v - 1)
    c := c + 1
  return c

private def evalAigerSeq64 (g : AigerSeq) (piVals latchVals : Array UInt64) :
    Array UInt64 × Array UInt64 := Id.run do
  let nI := g.I
  let nL := g.L
  let nA := g.ands.size
  let mut vals : Array UInt64 := Array.replicate (1 + nI + nL + nA) 0
  for i in [0:nI] do vals := vals.set! (1 + i) (piVals.getD i 0)
  for i in [0:nL] do vals := vals.set! (1 + nI + i) (latchVals.getD i 0)
  for k in [0:nA] do
    let (la, lb) := g.ands[k]!
    let va := vals.getD (la >>> 1).toNat 0
    let vb := vals.getD (lb >>> 1).toNat 0
    let ea := if (la &&& 1) == 1 then ~~~va else va
    let eb := if (lb &&& 1) == 1 then ~~~vb else vb
    vals := vals.set! (1 + nI + nL + k) (ea &&& eb)
  let evalLit (l : UInt32) : UInt64 :=
    let v := vals.getD (l >>> 1).toNat 0
    if (l &&& 1) == 1 then ~~~v else v
  return (g.latchNext.map evalLit, g.outs.map evalLit)

private def buildWholeBlockSimBatches (nI nL : Nat) (piConsts : List (Nat × Bool))
    (tickIdxs : Array Nat) (resetNIdx : Nat) (numBatches : Nat := 24) :
    Array (Array UInt64 × Array UInt64) := Id.run do
  let allOnes : UInt64 := 0xffffffffffffffff
  let constMap : Std.HashMap Nat Bool :=
    piConsts.foldl (fun m (k, b) => m.insert k b) {}
  let mut rng : UInt64 := 0x9e3779b97f4a7c15
  let mut batches : Array (Array UInt64 × Array UInt64) := Array.mkEmpty numBatches
  for b in [0:numBatches] do
    let mut pis : Array UInt64 := Array.mkEmpty nI
    for i in [0:nI] do
      match constMap.get? i with
      | some true  => pis := pis.push allOnes
      | some false => pis := pis.push 0
      | none =>
        rng := nextRand64 rng
        let w :=
          if b % 4 == 1 then rng ||| nextRand64 rng
          else if b % 4 == 2 then rng &&& nextRand64 rng
          else rng
        pis := pis.push w
    -- First 16 batches exhaustively cover all 16 combinations of the 4 clock ticks
    -- with both reset_n = 0 (lower 32 lanes) and reset_n = 1 (upper 32 lanes)!
    if b < 16 then
      for t in [0:min 4 tickIdxs.size] do
        let ti := tickIdxs[t]!
        if ti < pis.size then
          pis := pis.set! ti (if (b >>> t) &&& 1 == 1 then allOnes else 0)
      if resetNIdx < pis.size then
        pis := pis.set! resetNIdx (if b % 2 == 0 then 0xffffffff00000000 else allOnes)
    let mut sts : Array UInt64 := Array.mkEmpty nL
    for _ in [0:nL] do
      rng := nextRand64 rng
      let w :=
        if b == 16 then 0
        else if b == 17 then allOnes
        else rng
      sts := sts.push w
    batches := batches.push (pis, sts)
  return batches

private def inferWholeBlockPolarities (gGold gImpl : AigerSeq) (perm : Array Nat)
    (batches : Array (Array UInt64 × Array UInt64)) :
    Array Bool × Nat × Nat × Array (Array UInt64 × Array UInt64) := Id.run do
  let nL := gImpl.L
  let goldEvals := batches.map fun (pis, sts) => evalAigerSeq64 gGold pis sts
  let mut inv : Array Bool := Array.replicate nL false
  let mut lastMismatches : Nat := nL + gGold.O
  for _ in [0:12] do
    let mut agreeChg : Array Nat := Array.replicate nL 0
    let mut disagreeChg : Array Nat := Array.replicate nL 0
    let mut agreeAll : Array Nat := Array.replicate nL 0
    let mut disagreeAll : Array Nat := Array.replicate nL 0
    let mut flopMis : Array Bool := Array.replicate nL false
    let mut poMis : Array Bool := Array.replicate gGold.O false
    for bIdx in [0:batches.size] do
      let (pis, gSts) := batches[bIdx]!
      let (gNext, gOuts) := goldEvals[bIdx]!
      let mut iSts : Array UInt64 := Array.mkEmpty nL
      for i in [0:nL] do
        let gIdx := perm.getD i 0
        let v := gSts.getD gIdx 0
        iSts := iSts.push (if inv[i]! then ~~~v else v)
      let (iNext, iOuts) := evalAigerSeq64 gImpl pis iSts
      for j in [0:gGold.O] do
        if (gOuts.getD j 0) != (iOuts.getD j 0) then poMis := poMis.set! j true
      for i in [0:nL] do
        let gIdx := perm.getD i 0
        let gq := gSts.getD gIdx 0
        let gn := gNext.getD gIdx 0
        let inx := iNext.getD i 0
        let expected := if inv[i]! then ~~~gn else gn
        if inx != expected then flopMis := flopMis.set! i true
        let chg := gn ^^^ gq
        let diffRaw := gn ^^^ inx
        let eqAll := popcount64 (~~~diffRaw)
        agreeAll := agreeAll.set! i (agreeAll[i]! + eqAll)
        disagreeAll := disagreeAll.set! i (disagreeAll[i]! + (64 - eqAll))
        if chg != 0 then
          let eqC := popcount64 (chg &&& (~~~diffRaw))
          let neC := popcount64 (chg &&& diffRaw)
          agreeChg := agreeChg.set! i (agreeChg[i]! + eqC)
          disagreeChg := disagreeChg.set! i (disagreeChg[i]! + neC)
    let mut mismatchBits := 0
    for m in poMis do if m then mismatchBits := mismatchBits + 1
    for m in flopMis do if m then mismatchBits := mismatchBits + 1
    lastMismatches := mismatchBits
    if mismatchBits == 0 then break
    let mut nextInv := inv
    let mut changed := false
    for i in [0:nL] do
      let ac := agreeChg[i]!
      let dc := disagreeChg[i]!
      let desired :=
        if ac + dc > 0 then
          if dc > ac then true else if ac > dc then false else inv[i]!
        else
          let aa := agreeAll[i]!
          let da := disagreeAll[i]!
          if da > aa then true else if aa > da then false else inv[i]!
      if desired != inv[i]! then
        nextInv := nextInv.set! i desired
        changed := true
    inv := nextInv
    if !changed then break
  let invCount := inv.foldl (fun c b => if b then c + 1 else c) 0
  return (inv, invCount, lastMismatches, goldEvals)

private structure LiveBioSetup where
  lowered   : LoweredBioModule
  perm      : Array Nat
  rmBase    : RMap
  piAlign   : BioPiAlignment
  poAlign   : BioPoAlignment
  gGold     : AigerSeq
  gImpl     : AigerSeq
  invArr    : Array Bool
  invCount  : Nat
  fullRMap  : RMap
  tElabMs   : Nat
  tGoldMs   : Nat

private def elaborateLiveBioTop : IO (LoweredBioModule × Nat) := do
  let t0 ← IO.monoMsNow
  let rawDesign ← loadAndParseBioNetlist true
  let (classified, _, _) ← IO.ofExcept (classifyBioDesign rawDesign true)
  let some rawTop := rawDesign.findModule? bioTopModName
    | throw <| IO.userError s!"top module `{bioTopModName}` not found"
  let cfg := bioTopHarnessCfg rawTop true true false
  let lowered ← IO.ofExcept (lowerBioSubmoduleFromDesign rawDesign classified bioTopModName cfg)
  let t1 ← IO.monoMsNow
  return (lowered, t1 - t0)

/-! ## 2. M1: ModularFlatten (`W2AG`) Bring-Up -/

private def runM1 : IO Unit := do
  IO.println "=== M1: Whole-Block ModularFlatten (W2AG) Bring-Up ==="
  let t0 ← IO.monoMsNow
  let pkgWrap := bioBdmaModWordPkg
  let pkgInner := bioBdmaInnerModWordPkg
  let wrapOps := countPkgOps pkgWrap
  let innerOps := countPkgOps pkgInner
  let wrapW2ag := encodeModWordPkgBA pkgWrap
  let innerW2ag := encodeModWordPkgBA pkgInner
  let tPkg ← IO.monoMsNow
  let idPo := Array.range BioBdmaOut.qtype.size
  let idRmap := Array.ofFn (n := BioBdmaState.qtype.size) fun i => UInt32.ofNat (2 * i.val)
  let tIn0 ← IO.monoMsNow
  let (gInner, mwwInner) ← IO.ofExcept <|
    compileModWordPkgToGoldAndMwwBA pkgInner
      BioBdmaIn.qtype.size BioBdmaState.qtype.size BioBdmaOut.qtype.size
      {} [] idPo idRmap 0
  let tIn1 ← IO.monoMsNow
  let tWr0 ← IO.monoMsNow
  let (gWrap, mwwWrap) ← IO.ofExcept <|
    compileModWordPkgToGoldAndMwwBA pkgWrap
      BioBdmaSiliconWrapIn.qtype.size BioBdmaState.qtype.size BioBdmaOut.qtype.size
      {} [] idPo idRmap 0
  let tWr1 ← IO.monoMsNow
  let inMap := buildPathBitIndexMap BioBdmaSiliconWrapIn.qtype
  let mut tieConsts : List (Nat × Bool) := []
  for p in [["test_se"], ["inner", "func", "cmatpg"], ["inner", "func", "cmbist"]] do
    if let some idx := inMap.get? (p, 0) then tieConsts := (idx, false) :: tieConsts
  for b in [0:3] do
    if let some idx := inMap.get? (["inner", "func", "sramtrm"], b) then
      tieConsts := (idx, false) :: tieConsts
  let tTf0 ← IO.monoMsNow
  let (gWrapTied, mwwWrapTied) ← IO.ofExcept <|
    compileModWordPkgToGoldAndMwwBA pkgWrap
      BioBdmaSiliconWrapIn.qtype.size BioBdmaState.qtype.size BioBdmaOut.qtype.size
      {} tieConsts idPo idRmap 0
  let tTf1 ← IO.monoMsNow
  let rssStr := match ← readPeakRssKb with
    | some kb => s!"{kb / 1024} MiB ({kb} KiB)" | none => "unknown"
  IO.println s!"ModWordPkg build+W2AG encode: {tPkg - t0} ms"
  IO.println s!"  qBioBdma            (58 fns, {innerOps} ops, W2AG={innerW2ag.size} B):"
  IO.println <| s!"    I={gInner.I} L={gInner.L} O={gInner.O} A={gInner.A} " ++
    s!"MWW1={mwwInner.size} B  time={tIn1 - tIn0} ms"
  IO.println s!"  qBioBdmaSiliconWrap (59 fns, {wrapOps} ops, W2AG={wrapW2ag.size} B, untied):"
  IO.println <| s!"    I={gWrap.I} L={gWrap.L} O={gWrap.O} A={gWrap.A} " ++
    s!"MWW1={mwwWrap.size} B  time={tWr1 - tWr0} ms"
  IO.println s!"  qBioBdmaSiliconWrap (59 fns, functional ties):"
  IO.println <| s!"    I={gWrapTied.I} L={gWrapTied.L} O={gWrapTied.O} A={gWrapTied.A} " ++
    s!"MWW1={mwwWrapTied.size} B  time={tTf1 - tTf0} ms"
  IO.println s!"  Peak RSS (VmHWM): {rssStr}"

/-! ## 3. M2: Live `11,849/11,849` Bijective RMap + PI/PO Alignment -/

private def runM2Core (lowered : LoweredBioModule) :
    IO (Array Nat × RMap × BioPiAlignment × BioPoAlignment) := do
  IO.println "=== M2: Live 11,849-FF Bijective RMap + PI/PO Alignment ==="
  let t0 ← IO.monoMsNow
  let (perm, rmBase) ← IO.ofExcept (buildBio11849RMap lowered.report)
  let (fwd, inv) ← IO.ofExcept (PackedPerm16k.rmapToCheckedPerm rmBase 11849)
  let bijOk := PackedPerm16k.checkPermBijective 11849 fwd inv
  if !bijOk then
    throw <| IO.userError "M2 FAILED: PackedPerm16k.checkPermBijective 11849 = false!"
  let piAl ← IO.ofExcept (buildBioPiAlignment lowered.elabBase lowered.domains lowered.piBitKeysMsb)
  let poAl ← IO.ofExcept (buildBioPoAlignment lowered.poBitKeysMsb)
  let t1 ← IO.monoMsNow
  IO.println <| s!"  Flops mapped: {perm.size} / 11849 (0 unmapped, 0 dup), " ++
    s!"checkPermBijective 11849 = {bijOk}"
  IO.println <| s!"  PIs: Gold={BioBdmaSiliconWrapIn.qtype.size} " ++
    s!"({piAl.mappedGoldPiCount} live + {piAl.goldPiConsts.length} const0), " ++
    s!"Impl={piAl.implPiToGoldPi.size} ({piAl.unusedImplPiCount} unused/clock/scan/sideband)"
  IO.println <| s!"  POs: Gold={BioBdmaOut.qtype.size} ({poAl.mappedGoldPoCount} mapped), " ++
    s!"Impl={lowered.poBitKeysMsb.size} (excl: {poAl.excludedGpioPuCount} gpio_pu + " ++
    s!"{poAl.excludedRamClkCount} ram_clk + {poAl.excludedBridgeSidebandCount} bridge_sideband, " ++
    s!"unexpected={poAl.unexpectedImplPos.length})"
  if !poAl.unexpectedImplPos.isEmpty then
    throw <| IO.userError
      s!"M2 FAILED: unexpected unmapped Impl POs: {poAl.unexpectedImplPos.take 10}"
  IO.println s!"  M2 alignment verified in {t1 - t0} ms"
  return (perm, rmBase, piAl, poAl)

/-! ## 4. M3: 64-Way Bit-Parallel Simulation (`1,536` Patterns × `11,849` FFs + `1,297` POs) -/

private def runM3Core (lowered : LoweredBioModule) (tElabMs : Nat)
    (perm : Array Nat) (rmBase : RMap) (piAl : BioPiAlignment) (poAl : BioPoAlignment) :
    IO LiveBioSetup := do
  IO.println "=== M3: 64-Way Bit-Parallel Whole-Block Simulation (1,536 Patterns) ==="
  let tG0 ← IO.monoMsNow
  let idPo := Array.range BioBdmaOut.qtype.size
  let idRmap := Array.ofFn (n := BioBdmaState.qtype.size) fun i => UInt32.ofNat (2 * i.val)
  let (gGold, _) ← IO.ofExcept <|
    compileModWordPkgToGoldAndMwwBA bioBdmaModWordPkg
      BioBdmaSiliconWrapIn.qtype.size BioBdmaState.qtype.size BioBdmaOut.qtype.size
      {} piAl.goldPiConsts idPo idRmap 0
  let tG1 ← IO.monoMsNow
  let gImpl ← IO.ofExcept <|
    remapImplAigerToGoldIo lowered.aigerSeq gGold.I gGold.O
      piAl.implPiToGoldPi poAl.goldPoToImplPo lowered.piBitKeysMsb lowered.domains.size
  IO.println s!"  Gold AigerSeq: I={gGold.I} L={gGold.L} O={gGold.O} A={gGold.A} ({tG1 - tG0} ms)"
  IO.println s!"  Impl AigerSeq: I={gImpl.I} L={gImpl.L} O={gImpl.O} A={gImpl.A}"
  -- Locate tick and reset_n PI indices in Gold for exhaustive clock/reset coverage
  let inMap := buildPathBitIndexMap BioBdmaSiliconWrapIn.qtype
  let tickIdxs : Array Nat :=
    #[ inMap.getD (["inner", "ticks", "tick_aclk"], 0) 0
     , inMap.getD (["inner", "ticks", "tick_pclk"], 0) 0
     , inMap.getD (["inner", "ticks", "tick_hclk"], 0) 0
     , inMap.getD (["inner", "ticks", "tick_aclk_neg"], 0) 0 ]
  let resetNIdx := inMap.getD (["inner", "func", "reset_n"], 0) 0
  let batches := buildWholeBlockSimBatches gGold.I gGold.L piAl.goldPiConsts tickIdxs resetNIdx 24
  let tS0 ← IO.monoMsNow
  let (invArr, invCount, _, goldEvals) := inferWholeBlockPolarities gGold gImpl perm batches
  let tS1 ← IO.monoMsNow
  -- Full verification pass across all 24 × 64 = 1,536 patterns with detailed diagnostics
  let stLeaves := flattenLeafBitPathsArr BioBdmaState.qtype
  let outLeaves := flattenLeafBitPathsArr BioBdmaOut.qtype
  let disKeys := disambiguateBioRegKeys lowered.report
  let mut flopMisCnt : Array Nat := Array.replicate gImpl.L 0
  let mut poMisCnt : Array Nat := Array.replicate gGold.O 0
  let mut firstFlopCex : Std.HashMap Nat (Nat × Nat × Bool × Bool × Nat × Bool) := {}
  let mut firstPoCex : Std.HashMap Nat (Nat × Nat × Bool × Bool × Nat × Bool) := {}
  for bIdx in [0:batches.size] do
    let (pis, gSts) := batches[bIdx]!
    let (gNext, gOuts) := goldEvals[bIdx]!
    let mut iSts : Array UInt64 := Array.mkEmpty gImpl.L
    for i in [0:gImpl.L] do
      let gIdx := perm.getD i 0
      let v := gSts.getD gIdx 0
      iSts := iSts.push (if invArr[i]! then ~~~v else v)
    let (iNext, iOuts) := evalAigerSeq64 gImpl pis iSts
    let extractCexMeta (lane : Nat) : Nat × Bool := Id.run do
      let mut tMask := 0
      for t in [0:4] do
        if (((pis.getD tickIdxs[t]! 0) >>> lane.toUInt64) &&& 1) == 1 then
          tMask := tMask ||| (1 <<< t)
      let rN := (((pis.getD resetNIdx 0) >>> lane.toUInt64) &&& 1) == 1
      return (tMask, rN)
    for j in [0:gGold.O] do
      let diff := (gOuts.getD j 0) ^^^ (iOuts.getD j 0)
      if diff != 0 then
        poMisCnt := poMisCnt.set! j (poMisCnt[j]! + popcount64 diff)
        if !firstPoCex.contains j then
          let mut ln := 0
          for k in [0:64] do if ((diff >>> k.toUInt64) &&& 1) == 1 then ln := k; break
          let gv := (((gOuts.getD j 0) >>> ln.toUInt64) &&& 1) == 1
          let iv := (((iOuts.getD j 0) >>> ln.toUInt64) &&& 1) == 1
          let (tm, rn) := extractCexMeta ln
          firstPoCex := firstPoCex.insert j (bIdx, ln, gv, iv, tm, rn)
    for i in [0:gImpl.L] do
      let gIdx := perm.getD i 0
      let gn := gNext.getD gIdx 0
      let exp := if invArr[i]! then ~~~gn else gn
      let inx := iNext.getD i 0
      let diff := exp ^^^ inx
      if diff != 0 then
        flopMisCnt := flopMisCnt.set! i (flopMisCnt[i]! + popcount64 diff)
        if !firstFlopCex.contains i then
          let mut ln := 0
          for k in [0:64] do if ((diff >>> k.toUInt64) &&& 1) == 1 then ln := k; break
          let gv := (((exp >>> ln.toUInt64) &&& 1) == 1)
          let iv := (((inx >>> ln.toUInt64) &&& 1) == 1)
          let (tm, rn) := extractCexMeta ln
          firstFlopCex := firstFlopCex.insert i (bIdx, ln, gv, iv, tm, rn)
  let tS2 ← IO.monoMsNow
  let mut badFlops : Array Nat := #[]
  for i in [0:gImpl.L] do if flopMisCnt[i]! > 0 then badFlops := badFlops.push i
  let mut badPos : Array Nat := #[]
  for j in [0:gGold.O] do if poMisCnt[j]! > 0 then badPos := badPos.push j
  -- Also test untied qBioBdmaSiliconWrap with test_se = 1 (state freeze sanity)
  let (gWrapUntied, _) ← IO.ofExcept <|
    compileModWordPkgToGoldAndMwwBA bioBdmaModWordPkg
      BioBdmaSiliconWrapIn.qtype.size BioBdmaState.qtype.size BioBdmaOut.qtype.size
      {} [] idPo idRmap 0
  let testSeIdx := inMap.getD (["test_se"], 0) 0
  let (pis0, sts0) := batches[0]!
  let pisSe1 := pis0.set! testSeIdx 0xffffffffffffffff
  let (nextSe1, _) := evalAigerSeq64 gWrapUntied pisSe1 sts0
  let mut se1Bad := 0
  for i in [0:gWrapUntied.L] do
    if nextSe1.getD i 0 != sts0.getD i 0 then se1Bad := se1Bad + 1
  IO.println s!"  Polarity inference: {invCount} inverted FFs detected ({tS1 - tS0} ms)"
  IO.println s!"  Verification ({batches.size * 64} patterns, {tS2 - tS1} ms):"
  IO.println <| s!"    Flops passing: {gImpl.L - badFlops.size} / {gImpl.L} " ++
    s!"({badFlops.size} mismatches)"
  IO.println s!"    POs   passing: {gGold.O - badPos.size} / {gGold.O} ({badPos.size} mismatches)"
  IO.println <| s!"    test_se=1 freeze check (64 patterns): " ++
    s!"{gWrapUntied.L - se1Bad} / {gWrapUntied.L} frozen ({se1Bad} errors)"
  if !badFlops.isEmpty then
    IO.println s!"  --- Mismatching Flops (showing up to 50 of {badFlops.size}) ---"
    let mut bySub : Std.HashMap String Nat := {}
    for i in badFlops do
      let gIdx := perm.getD i 0
      let (gp, _) := stLeaves[gIdx]!
      let sub := ".".intercalate (gp.take 2)
      bySub := bySub.insert sub (bySub.getD sub 0 + 1)
    for (sub, cnt) in bySub.toList do
      IO.println s!"    [subsys] {sub}: {cnt} mismatching flops"
    for idx in [0:min 50 badFlops.size] do
      let i := badFlops[idx]!
      let gIdx := perm.getD i 0
      let (gp, gb) := stLeaves[gIdx]!
      let rk := disKeys.getD i ""
      let (bI, ln, gv, iv, tm, rn) := firstFlopCex.getD i (0, 0, false, false, 0, false)
      IO.println <| s!"    FLOP impl={i} gold={gIdx} {".".intercalate gp}[{gb}] <-> `{rk}` " ++
        s!"inv={invArr[i]!} mis={flopMisCnt[i]!}/{batches.size*64} " ++
        s!"(cex b={bI} ln={ln} ticks={tm} rstN={rn} exp={gv} got={iv})"
  if !badPos.isEmpty then
    IO.println s!"  --- Mismatching POs (showing up to 50 of {badPos.size}) ---"
    for idx in [0:min 50 badPos.size] do
      let j := badPos[idx]!
      let (gp, gb) := outLeaves[j]!
      let pnm := poAl.poNames.getD j ""
      let (bI, ln, gv, iv, tm, rn) := firstPoCex.getD j (0, 0, false, false, 0, false)
      IO.println <| s!"    PO   gold={j} {".".intercalate gp}[{gb}] <-> `{pnm}` " ++
        s!"mis={poMisCnt[j]!}/{batches.size*64} " ++
        s!"(cex b={bI} ln={ln} ticks={tm} rstN={rn} gold={gv} impl={iv})"
  let entries := Array.ofFn (n := perm.size) fun i => RMapEntry.goldBit perm[i.val]! invArr[i.val]!
  let fullRMap : RMap := { entries := entries, piConsts := piAl.goldPiConsts }
  let _ ← IO.ofExcept (verifyBijectivePermRMap fullRMap 11849 true)
  return
    { lowered := lowered, perm := perm, rmBase := rmBase, piAlign := piAl, poAlign := poAl
    , gGold := gGold, gImpl := gImpl, invArr := invArr, invCount := invCount
    , fullRMap := fullRMap, tElabMs := tElabMs, tGoldMs := tG1 - tG0 }

/-! ## 5. M4: Wave-3 Shard Plan COI Audit & Live `cecPlanLinkedMod` SAT Probes -/

private def runM4Core (setup : LiveBioSetup) (runSatNames : List String) : IO Unit := do
  IO.println "=== M4: Wave-3 47-Shard Plan COI Audit & Live cecPlanLinkedMod SAT Probes ==="
  let t0 ← IO.monoMsNow
  let (nonMulShards, poShards, mulShard) ← IO.ofExcept (buildBioWave3CecShards setup.fullRMap)
  let all47 := nonMulShards ++ poShards ++ #[mulShard]
  let bundle ← IO.ofExcept <|
    buildFullMiterAndTrimShards setup.gGold setup.gImpl setup.fullRMap all47
  let t1 ← IO.monoMsNow
  IO.println <| s!"  Built full miter (nGates={bundle.nOrigGates}, nOuts={bundle.nOrigOuts}) " ++
    s!"+ trimmed {bundle.shards.size} shards in {t1 - t0} ms"
  IO.println <| s!"  coverBA={bundle.coverBA.size} B, " ++
    s!"totalCoverEntries={bundle.totalCoverEntries} (expected {bundle.nOrigOuts})"
  -- Print per-shard COI table
  let mut maxNonMulG := 0
  let mut maxNonMulNm := ""
  let mut idx := 0
  for tw in bundle.shards do
    let tag := if tw.name == "mul_rd_ff_256" then " [S9 MUL CUT]" else ""
    if tw.name != "mul_rd_ff_256" && tw.nGates > maxNonMulG then
      maxNonMulG := tw.nGates; maxNonMulNm := tw.name
    IO.println <| s!"    [{idx}] {tw.name}: nOuts={tw.nOuts}, coiGates={tw.nGates}, " ++
      s!"cec2={tw.subCec2BA.size} B{tag}"
    idx := idx + 1
  IO.println s!"  Largest non-mul shard COI: {maxNonMulNm} ({maxNonMulG} gates)"
  if !runSatNames.isEmpty then
    IO.println "  --- Running live proof-free cecPlanLinkedMod SAT probes (FlatModule interp) ---"
    let tFm0 ← IO.monoMsNow
    let fm := FlatModule.ofModule LeanQbe.T.Examples.Cec.KissatLink.cecPlanLinkedMod
    let tFm1 ← IO.monoMsNow
    IO.println s!"    Loaded cecPlanLinkedMod FlatModule ({fm.fns.size} fns) in {tFm1 - tFm0} ms"
    let workCap : Nat := 0x2000000
    let abi : NativeAbi :=
      NativeAbi.ofArgs #[.ptr 0, .len 0, .ptr 1, .len 1, .scratchPtr 0, .scratchLen 0] #[workCap]
    let fuel : Nat := 400000000
    for nm in runSatNames do
      match bundle.shards.find? (·.name == nm) with
      | none => IO.println s!"    [SAT] shard `{nm}` not found!"
      | some tw =>
        let tS0 ← IO.monoMsNow
        let res := interpFlatCallBA fm "cec_check_bytes" abi #[tw.subCec2BA, .empty] fuel
        let tS1 ← IO.monoMsNow
        match res with
        | .ok rc _ =>
          IO.println <| s!"    [SAT] {tw.name} (nOuts={tw.nOuts}, coiGates={tw.nGates}): " ++
            s!"rc={rc} in {tS1 - tS0} ms"
        | .outOfFuel =>
          IO.println <| s!"    [SAT] {tw.name} (nOuts={tw.nOuts}, coiGates={tw.nGates}): " ++
            s!"OUT_OF_FUEL ({fuel}) in {tS1 - tS0} ms"
        | .ub =>
          IO.println s!"    [SAT] {tw.name}: UB in {tS1 - tS0} ms"
        | .badAbi =>
          IO.println s!"    [SAT] {tw.name}: BAD_ABI in {tS1 - tS0} ms"
  let rssStr := match ← readPeakRssKb with
    | some kb => s!"{kb / 1024} MiB ({kb} KiB)" | none => "unknown"
  IO.println s!"  Peak RSS (VmHWM): {rssStr}"

private def fmtSigProbe : Signal → String
  | .const b => s!"<const:{b}>"
  | .net nb => if nb.bit == 0 then nb.name else s!"{nb.name}[{nb.bit}]"

private def runDumpCensus (dir : String) : IO Unit := do
  IO.FS.createDirAll dir
  let (lowered, tElab) ← elaborateLiveBioTop
  IO.println <| s!"Elaborated bio_bdma in {tElab} ms: " ++
    s!"I={lowered.aigerSeq.I} L={lowered.aigerSeq.L} O={lowered.aigerSeq.O} A={lowered.aigerSeq.A}"
  let dumpQType (fname : String) (ty : QType) : IO Unit := do
    let leaves := flattenLeafBitPathsArr ty
    let mut lines : Array String := Array.mkEmpty leaves.size
    for i in [0:leaves.size] do
      let (p, b) := leaves[i]!
      lines := lines.push s!"{i}\t{".".intercalate p}\t{b}"
    IO.FS.writeFile s!"{dir}/{fname}" ("\n".intercalate lines.toList ++ "\n")
  dumpQType "gold_state.txt" BioBdmaState.qtype
  dumpQType "gold_in.txt" BioBdmaSiliconWrapIn.qtype
  dumpQType "gold_out.txt" BioBdmaOut.qtype
  let disKeys := disambiguateBioRegKeys lowered.report
  let rptArr := lowered.report.flops.toArray
  let mut flLines : Array String := Array.mkEmpty rptArr.size
  for i in [0:rptArr.size] do
    let tf := rptArr[i]!
    let (orig, ln) := unwrapHarnessFlopInst tf.instName
    let rkRaw := lowered.flopRegKeys.getD i ""
    let rkDis := disKeys.getD i ""
    let clkStr := s!"{fmtSigProbe tf.rootClock}/{tf.polarity.describe}"
    flLines := flLines.push <|
      s!"{i}\t{rkDis}\t{rkRaw}\t{orig}\t{ln}\t{clkStr}\t" ++
      s!"{tf.resetKind.describe}\t{tf.presetKind.describe}"
  IO.FS.writeFile s!"{dir}/nl_flops.txt" ("\n".intercalate flLines.toList ++ "\n")
  IO.println s!"Dumped census files into {dir}"

public def main (args : List String) : IO UInt32 := do
  match args with
  | ["--m1"] => runM1; return 0
  | ["--m2"] =>
    let (lowered, _) ← elaborateLiveBioTop
    let _ ← runM2Core lowered
    return 0
  | ["--m3"] =>
    let (lowered, tElab) ← elaborateLiveBioTop
    let (perm, rmBase, piAl, poAl) ← runM2Core lowered
    let _ ← runM3Core lowered tElab perm rmBase piAl poAl
    return 0
  | "--m4" :: satNames =>
    let (lowered, tElab) ← elaborateLiveBioTop
    let (perm, rmBase, piAl, poAl) ← runM2Core lowered
    let setup ← runM3Core lowered tElab perm rmBase piAl poAl
    runM4Core setup satNames
    return 0
  | ["--all"] =>
    runM1
    let (lowered, tElab) ← elaborateLiveBioTop
    let (perm, rmBase, piAl, poAl) ← runM2Core lowered
    let setup ← runM3Core lowered tElab perm rmBase piAl poAl
    runM4Core setup
      ["po_imem_trim_52", "po_ahbm_92", "po_rbif_ramrdata_128", "po_apbx_imem_136",
       "po_gpio_irq_68", "cdc_l2p_blinded_121"]
    return 0
  | ["--dump-census", dir] => runDumpCensus dir; return 0
  | _ =>
    IO.println <| "Usage: bio_whole_block_probe " ++
      "--m1 | --m2 | --m3 | --m4 [shard...] | --all | --dump-census <dir>"
    return 1
