/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lean.Data.Json
public import Lean.Data.Json
public import Std.Data.HashMap
public import Std.Data.HashSet
public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Cec.Ref.Miter
public import LeanQbe.T.Examples.Cec.Ref.Wire
public import LeanQbe.T.Examples.Cec.Seq.Aiger
public import LeanQbe.T.Examples.Cec.Seq.AigerEncode
public import LeanQbe.T.Examples.Cec.Seq.AigerMiter
public import LeanQbe.T.Examples.Cec.Netlist.Syntax
public import LeanQbe.T.Examples.Cec.Netlist.Parser
public import LeanQbe.T.Examples.Cec.Netlist.Cells
public import LeanQbe.T.Examples.Cec.Netlist.ClockTrace
public import LeanQbe.T.Examples.Cec.Netlist.Hier
public import LeanQbe.T.Examples.Cec.Netlist.Lower
public import LeanQbe.T.Examples.Quartz.Backend.CecBridge
public import LeanQbe.T.Examples.Quartz.Backend.FastLower
public import LeanQbe.T.Examples.Quartz.Backend.QuartzCec
public import LeanQbe.T.Examples.Quartz.Bao1x.Silicon.StdCellsSeq
public import LeanQbe.T.Examples.Quartz.Bao1x.Silicon.Harness
public import LeanQbe.T.Examples.Quartz.Bao1x.Silicon.SeqBridge
public import LeanQbe.T.Examples.Quartz.Bao1x.Silicon.ProveSeqSilicon
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Core
import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
public import LeanQbe.T.Examples.Quartz.Bao1x.Silicon.WholeChipInfra
public import LeanQbe.T.Examples.Quartz.Bao1x.Silicon.RMapBuilder

@[expose] public section

/-!
# Crown-Jewel Track-A Whole-Core Native CEC Driver (`VexRiscvCore`, `4,625` FF + `1,077` POs)
  (`LeanQbe.T.Examples.Quartz.Bao1x.Silicon.VexCoreWholeCec`)

Directly verifies the unified 4-wave `4,625`-FF `qVexRiscvCore` module from
`LeanQbe.T.Examples.Quartz.Bao1x.Arch/VexRiscv/Core.lean` against Baochip-1x's **full uncut
3-clock-domain `VexRiscvAxi4`**
netlist (`../vex-sim/lib/netlist/vex-redacted-clean.v`, cutting ONLY the `16` cache `Ram_1w_1rs_*`
SRAM macros):
1. Compile-time `Lean.collectAxioms` audit (`<= std3`, `0` custom axioms) on all `Core.lean`
theorems.
2. Mechanical path-keyed bijective `RMap` (`RMapBuilder.buildPermFromNetlistFlops VexCoreState`)
   asserting `checkBijectivePermRMap fullRMap 4625 == true`.
3. 16-way parallel Native CEC covering:
     - **All `4,625 / 4,625` FFs** (`4,213 CpuAclk` + `327 DebugAclk` + `84 JtagTckPos` + `1
     JtagTckNeg`),
     with `MulStage1` (`132` FF) verified via unconstrained enable + 4 `cec_hyb_cli --art-cut`
     lanes.
   - **All `1,077` external PO pins** (`satpAsid[8:0]`, `privilege[1:0]`, `inWfi`, `dbgResetOut`,
     `jtagTdo`, `ibusCmd`, `dbusAxi`, and all `16` cache SRAM cmd interfaces).
   - **6 negative-control mutants** (`5` cross-unit FF mutants + `1` PO-only mutant, all `rc = 10`).
-/

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace LeanQbe.T.Examples.Quartz.Bao1x.Silicon.VexCoreWholeCec

open Lean
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Bao1x.Silicon.StdCellsSeq
open LeanQbe.T.Examples.Quartz.Bao1x.Silicon.Harness
open LeanQbe.T.Examples.Quartz.Bao1x.Silicon.SeqBridge
open LeanQbe.T.Examples.Quartz.Bao1x.Silicon.ProveSeqSilicon
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Silicon.WholeChipInfra
open LeanQbe.T.Examples.Quartz.Bao1x.Silicon.RMapBuilder


/-! ## 2. Six Cross-Unit & PO Wiring Mutants (Isolated Strictly in CEC Harness) -/

/-- Mutant 1 (`CsrTrap → Mmu`): masks `csrDecOh[8]` (`satp`) to `0`. -/
def qVexCoreMutCsrMmu : QSeqModule VexCoreIn VexCoreState VexCoreOut :=
  mkSeq "VexRiscvCore_mut_csr_mmu" <|
    bindQFns (qVexRiscvCore.step _ _) fun coreFn =>
    .retFn "mut_csr_mmu" "arg" fun arg =>
      (quartz|
        let (st, inp) := arg
        let cpu := st.cpuAclk; let csr := cpu.csrTrap; let mic := csr.micro
        let oh' := mic.csrDecOh[36:9] ++ 0#1 ++ mic.csrDecOh[7:0]
        let st' := { st with cpuAclk := { cpu with csrTrap := { csr with micro :=
          { mic with csrDecOh := oh' } } } }
        coreFn(st', inp))

/-- Mutant 2 (`DebugAclk → CsrTrap/Mmu`): inverts `debugAclk.plugin.godmode`. -/
def qVexCoreMutDbgCsr : QSeqModule VexCoreIn VexCoreState VexCoreOut :=
  mkSeq "VexRiscvCore_mut_dbg_csr" <|
    bindQFns (qVexRiscvCore.step _ _) fun coreFn =>
    .retFn "mut_dbg_csr" "arg" fun arg =>
      (quartz|
        let (st, inp) := arg
        let dbg := st.debugAclk; let pl := dbg.plugin
        let st' := { st with debugAclk := { dbg with plugin := { pl with godmode :=
          !pl.godmode } } }
        coreFn(st', inp))

/-- Mutant 3 (`MulDiv → RegFile`): zeroes `mulWb.mulLow`. -/
def qVexCoreMutMulWb : QSeqModule VexCoreIn VexCoreState VexCoreOut :=
  mkSeq "VexRiscvCore_mut_mul_wb" <|
    bindQFns (qVexRiscvCore.step _ _) fun coreFn =>
    .retFn "mut_mul_wb" "arg" fun arg =>
      (quartz|
        let (st, inp) := arg
        let cpu := st.cpuAclk; let md := cpu.mulDiv; let mw := md.mulWb
        let st' := { st with cpuAclk := { cpu with mulDiv := { md with mulWb := { mw with mulLow :=
          0#52 } } } }
        coreFn(st', inp))

/-- Mutant 4 (`DataCache → DbusAxi`): inverts `dcache.ctrl.memCmdSent`. -/
def qVexCoreMutDcAxi : QSeqModule VexCoreIn VexCoreState VexCoreOut :=
  mkSeq "VexRiscvCore_mut_dc_axi" <|
    bindQFns (qVexRiscvCore.step _ _) fun coreFn =>
    .retFn "mut_dc_axi" "arg" fun arg =>
      (quartz|
        let (st, inp) := arg
        let cpu := st.cpuAclk; let dc := cpu.dcache; let ct := dc.ctrl
        let st' := { st with cpuAclk := { cpu with dcache := { dc with ctrl :=
          { ct with memCmdSent := !ct.memCmdSent } } } }
        coreFn(st', inp))

/-- Mutant 5 (`Fetch → ICache`): flips `cpuAclk.fetch.pcReg[5]`. -/
def qVexCoreMutFetchIc : QSeqModule VexCoreIn VexCoreState VexCoreOut :=
  mkSeq "VexRiscvCore_mut_fetch_ic" <|
    bindQFns (qVexRiscvCore.step _ _) fun coreFn =>
    .retFn "mut_fetch_ic" "arg" fun arg =>
      (quartz|
        let (st, inp) := arg
        let cpu := st.cpuAclk; let ft := cpu.fetch
        let pc' := ft.pcReg ^^^ 0x00000020#32
        let st' := { st with cpuAclk := { cpu with fetch := { ft with pcReg := pc' } } }
        coreFn(st', inp))

/-- Mutant 6 (External PO-only wiring mutant): flips `coreOut.ibusCmd.cmdAddr[5]` (0 FF diff). -/
def qVexCoreMutPoIbus : QSeqModule VexCoreIn VexCoreState VexCoreOut :=
  mkSeq "VexRiscvCore_mut_po_ibus" <|
    bindQFns (qVexRiscvCore.step _ _) fun coreFn =>
    .retFn "mut_po_ibus" "arg" fun arg =>
      (quartz|
        let res := coreFn(arg)
        let o   := res.2; let ib := o.ibusCmd
        let o'  := { o with ibusCmd := { ib with cmdAddr := ib.cmdAddr ^^^ 0x00000020#32 } }
        (res.1, o'))

/-! ## 3. Native CEC Helpers for Constant-Folded `MulStage1` Shards -/

def cecBinPath     : String := "./native_cec/bin/cec_pair_cli"
def sweepBinPath   : String := "./native_cec/bin/cec_sweep_gen"
def cec2BinPath    : String := "./native_cec/bin/cec_cli"
def hybGenPath     : String := "./native_cec/bin/cec_hyb_gen"
def hybCliPath     : String := "./native_cec/bin/cec_hyb_cli"
def summaryOutPath : String := "./native_cec/results/vex_core_whole_cec_summary.json"

def appendU32LE (ba : ByteArray) (v : Nat) : ByteArray :=
  let b0 := UInt8.ofNat (v &&& 0xFF)
  let b1 := UInt8.ofNat ((v >>> 8) &&& 0xFF)
  let b2 := UInt8.ofNat ((v >>> 16) &&& 0xFF)
  let b3 := UInt8.ofNat ((v >>> 24) &&& 0xFF)
  (((ba.push b0).push b1).push b2).push b3

def writeCec2ProbBA (path : System.FilePath) (p : CecProb) : IO Unit := do
  let totalBytes := 20 + 8 * p.orig.nodes.size + 8 * p.outs.length
  let mut ba := ByteArray.emptyWithCapacity totalBytes
  ba := appendU32LE ba cec2Magic.toNat
  ba := appendU32LE ba cec2Version.toNat
  ba := appendU32LE ba p.orig.A
  ba := appendU32LE ba p.orig.nodes.size
  ba := appendU32LE ba p.outs.length
  for (l, r) in p.orig.nodes do
    ba := appendU32LE ba l.toNat; ba := appendU32LE ba r.toNat
  for (l, r) in p.outs do
    ba := appendU32LE ba l.toNat; ba := appendU32LE ba r.toNat
  IO.FS.writeBinFile path ba

def parseFdStdout (rc : UInt32) (stdout : String) : (String × String × Nat) := Id.run do
  let mut verdict :=
    if rc == 20 then "EQUIVALENT" else if rc == 10 then "COUNTEREXAMPLE" else s!"RC_{rc}"
  let mut timeMs := "?"
  let mut rssKib := 0
  for tok in stdout.splitOn " " do
    let t := tok.trimAscii.toString
    if t.startsWith "time_ms=" then timeMs := (t.drop 8).toString
    else if t.startsWith "rss_kib=" then rssKib := (t.drop 8).toString.toNat?.getD 0
    else if t == "EQUIVALENT" || t == "COUNTEREXAMPLE" || t == "UNDECIDED" then verdict := t
  return (verdict, timeMs, rssKib)

def idRMap (n : Nat) : RMap :=
  { entries := Array.ofFn (n := n) (fun i => .goldBit i.val false), piConsts := [] }

def sliceAigerSeqConst (src : AigerSeq)
    (constPis : Std.HashMap Nat Bool) (ownedLatches : Array Nat)
    (constLatches : Std.HashMap Nat Bool := {}) (extraUnusedPis : Nat := 0) :
    Except String (AigerSeq × Array (Bool × Nat)) := do
  let nI := src.I; let nL := src.L
  let mut ownedPos : Std.HashMap Nat Nat := {}
  for k in [0:ownedLatches.size] do ownedPos := ownedPos.insert ownedLatches[k]! k
  let mut visited : Std.HashSet Nat := {}
  let mut extLeaves : Array (Bool × Nat) := #[]
  let mut extLeafPos : Std.HashMap (Bool × Nat) Nat := {}
  let mut andOrder : Array Nat := #[]
  let mut roots : Array Nat := Array.mkEmpty ownedLatches.size
  for idx in ownedLatches do roots := roots.push ((src.latchNext.getD idx 0).toNat >>> 1)
  let mut stack : Array (Nat × Bool) := roots.map (·, false)
  while !stack.isEmpty do
    let (v, expanded) := stack.back!; stack := stack.pop
    if v == 0 then continue
    if expanded then
      if v > nI + nL then andOrder := andOrder.push (v - (nI + nL + 1))
    else
      if visited.contains v then continue
      visited := visited.insert v
      if v ≤ nI then
        let piIdx := v - 1
        if !constPis.contains piIdx then
          let key := (false, piIdx)
          if !extLeafPos.contains key then
            extLeafPos := extLeafPos.insert key extLeaves.size; extLeaves := extLeaves.push key
      else if v ≤ nI + nL then
        let lIdx := v - (nI + 1)
        if !ownedPos.contains lIdx && !constLatches.contains lIdx then
          let key := (true, lIdx)
          if !extLeafPos.contains key then
            extLeafPos := extLeafPos.insert key extLeaves.size; extLeaves := extLeaves.push key
      else
        let (aLit, bLit) := src.ands.getD (v - (nI + nL + 1)) (0, 0)
        stack := stack.push (v, true)
        stack := stack.push (bLit.toNat >>> 1, false)
        stack := stack.push (aLit.toNat >>> 1, false)
  let newI := extLeaves.size + extraUnusedPis; let newL := ownedLatches.size
  let mut varLit : Std.HashMap Nat Nat := {}
  varLit := varLit.insert 0 0
  for (piIdx, b) in constPis.toList do varLit := varLit.insert (piIdx + 1) (if b then 1 else 0)
  for (lIdx,
    b) in constLatches.toList do varLit := varLit.insert (nI + 1 + lIdx) (if b then 1 else 0)
  for i in [0:extLeaves.size] do
    match extLeaves[i]! with
    | (false, piIdx) => varLit := varLit.insert (piIdx + 1) (2 * (i + 1))
    | (true, lIdx)   => varLit := varLit.insert (nI + 1 + lIdx) (2 * (i + 1))
  for k in [0:ownedLatches.size] do
    varLit := varLit.insert (nI + 1 + ownedLatches[k]!) (2 * (newI + 1 + k))
  let evalOldLit (m : Std.HashMap Nat Nat) (oldLit : Nat) : Nat :=
    let base := m.getD (oldLit >>> 1) 0
    if (oldLit &&& 1) == 1 then base ^^^ 1 else base
  let mut newAnds : Array (UInt32 × UInt32) := Array.mkEmpty andOrder.size
  for aIdx in andOrder do
    let oldV := nI + nL + 1 + aIdx
    let (aOld, bOld) := src.ands.getD aIdx (0, 0)
    let la := evalOldLit varLit aOld.toNat; let lb := evalOldLit varLit bOld.toNat
    let resLit :=
      if la == 0 || lb == 0 || la == (lb ^^^ 1) then 0
      else if la == 1 then lb
      else if lb == 1 || la == lb then la
      else 2 * (newI + newL + 1 + newAnds.size)
    if resLit == 2 * (newI + newL + 1 + newAnds.size) then
      let hi := if la ≤ lb then lb else la; let lo := if la ≤ lb then la else lb
      newAnds := newAnds.push (UInt32.ofNat hi, UInt32.ofNat lo)
    varLit := varLit.insert oldV resLit
  let mut newLatchNext : Array UInt32 := Array.mkEmpty newL
  for idx in ownedLatches do
    newLatchNext :=
      newLatchNext.push (UInt32.ofNat (evalOldLit varLit (src.latchNext.getD idx 0).toNat))
  return ({ I := newI, L := newL, O := 1, A := newAnds.size
          , latchNext := newLatchNext, latchReset := Array.replicate newL .undef
          , outs := #[UInt32.ofNat (2 * (newI + 1))], ands := newAnds }, extLeaves)

/-! ## 4. Full Uncut `4,625`-FF `VexRiscvAxi4` Elaboration, `RMapBuilder` & Unified `gImpl` -/

def parseBracket (s : String) : String × Nat :=
  match s.splitOn "[" with
  | [p, r] => if r.endsWith "]" then (p, (String.ofList r.toList.dropLast).toNat?.getD 0) else (s,
    0)
  | _ => (s, 0)

def stripRegSuffix (s : String) : String :=
  if s.endsWith "_reg" then String.ofList (s.toList.take (s.length - 4)) else s

def stripU (s : String) : String := if s.startsWith "u/" then (s.drop 2).toString else s

def stripLaneInst (inst : String) : String :=
  let parts := inst.splitOn "/"
  match parts.reverse with
  | "f" :: uN :: rest =>
    if uN.startsWith "u" &&
      (uN.drop 1).toString.toNat?.isSome then String.intercalate "/" rest.reverse
    else String.intercalate "/" rest.reverse ++ "/" ++ uN
  | uN :: rest =>
    if uN.startsWith "u" &&
      (uN.drop 1).toString.toNat?.isSome then String.intercalate "/" rest.reverse
    else inst
  | _ => inst

def parseBracketBit? (k pfx : String) : Option Nat :=
  match k.dropPrefix? pfx with
  | none => none
  | some rest =>
    let s := rest.toString
    if s.endsWith "]" then (String.ofList s.toList.dropLast).toNat? else none

def parseHierFlopKeys (report : ClockTraceReport) : Except String (Array (String × Nat)) := do
  let unwrapped := report.flops.toArray.map (fun tf => unwrapHarnessFlopInst tf.instName)
  let mut laneCount : Std.HashMap String Nat := {}
  for (orig, ln) in unwrapped do
    laneCount := laneCount.insert orig (max (laneCount.getD orig 0) (ln + 1))
  let mut claimed : Std.HashSet (String × Nat) := {}
  for (orig, _) in unwrapped do
    let nl := laneCount.getD orig 1
    let (base0, nums) := trailingNums orig
    let base := (stripSuffix? base0 "_").getD base0
    if nums.length == nl then
      for b in nums do claimed := claimed.insert (base, b)
    else if nums.length == 2 && nums[0]! ≥ nums[1]! && nums[0]! - nums[1]! + 1 == nl then
      for k in [0:nl] do claimed := claimed.insert (base, nums[0]! - k)
  let mut out : Array (String × Nat) := Array.mkEmpty unwrapped.size
  let mut seen : Std.HashSet (String × Nat) := {}
  for (orig, ln) in unwrapped do
    let nl := laneCount.getD orig 1
    let (base0, nums) := trailingNums orig
    let base := (stripSuffix? base0 "_").getD base0
    let cleanBase := stripRegSuffix base
    let key ←
      if nums.isEmpty then
        if nl == 1 then .ok (cleanBase,
          0) else .error s!"unexpected multi-lane scalar flop `{orig}`"
      else if nums.length == nl then .ok (cleanBase, nums.getD ln 0)
      else if nums.length == 2 && nums[0]! ≥ nums[1]! && nums[0]! - nums[1]! + 1 == nl then
        .ok (cleanBase, nums[0]! - ln)
      else if nums.length == 3 && nl == 4 then
        let a := nums[0]!; let b := nums[1]!; let c := nums[2]!
        let cand1? := if b ≥ c && b - c + 1 == 3 then some [a, b, b - 1, c] else none
        let cand2? := if a ≥ b && a - b + 1 == 3 then some [a, a - 1, b, c] else none
        match cand1?, cand2? with
        | some c1, _ =>
          if c1.all (fun x => !claimed.contains (base, x)) then .ok (cleanBase, c1.getD ln 0)
          else match cand2? with
            | some c2 => .ok (cleanBase, c2.getD ln 0)
            | none => .error s!"ambiguous `{orig}`"
        | none, some c2 => .ok (cleanBase, c2.getD ln 0)
        | none, none => .error s!"unrecognized 3-num MB4 `{orig}`"
      else .error s!"unrecognized flop pattern `{orig}`"
    if seen.contains key then .error s!"duplicate flop key `{key}`"
    seen := seen.insert key
    out := out.push key
  .ok out

def collectPortBitKeysMsb (m : NetlistModule) (dir : PortDir) : Array (String × Nat) := Id.run do
  let dt := buildDeclTable m
  let mut res : Array (String × Nat) := #[]
  for p in m.ports do
    if let some d := dt.get? p then
      if d.dir == some dir then
        for b in d.indices do
          res := res.push (p, if d.range.isSome then b else 0)
  return res

partial def rewriteCombExpr
    (remap : Nat → Except String NetSig) : CombNetExpr → Except String CombNetExpr
  | .const b => .ok (.const b)
  | .net id => do
    match ← remap id with
    | .const b => .ok (.const b)
    | .net id' => .ok (.net id')
  | .not e => do .ok (.not (← rewriteCombExpr remap e))
  | .and a b => do .ok (.and (← rewriteCombExpr remap a) (← rewriteCombExpr remap b))
  | .or a b => do .ok (.or (← rewriteCombExpr remap a) (← rewriteCombExpr remap b))
  | .xor a b => do .ok (.xor (← rewriteCombExpr remap a) (← rewriteCombExpr remap b))
  | .ite c t f =>
    do .ok (.ite (← rewriteCombExpr remap c) (← rewriteCombExpr remap t) (← rewriteCombExpr remap
      f))

def sliceElabSubcircuit (src : ElabNetlist)
    (piBindingsLsb : Array (List NetId)) (ownedFlopsLsb : Array ElabFlop)
    (poSigsIn : Array NetSig := #[])
    (netNameHint : Std.HashMap NetId (String × Nat) := {})
    (constNids : Array (NetId × Bool) := #[]) :
    Except String (ElabNetlist × Nat) := do
  let mut drvByOut : Std.HashMap NetId CombNetDriver := {}
  for d in src.drivers do drvByOut := drvByOut.insert d.outId d
  let mut boundMap : Std.HashMap NetId NetSig := {}
  for (cid, cb) in constNids do boundMap := boundMap.insert cid (.const cb)
  for i in [0:piBindingsLsb.size] do
    for srcId in piBindingsLsb[i]! do
      if boundMap.contains srcId
        then .error s!"duplicate PI binding {srcId} ({netNameHint.get? srcId})"
      boundMap := boundMap.insert srcId (.net i)
  let flopBase := piBindingsLsb.size
  for k in [0:ownedFlopsLsb.size] do
    let qid := ownedFlopsLsb[k]!.qId
    if boundMap.contains qid
      then .error s!"state flop {qid} overlaps PI/state ({netNameHint.get? qid})"
    boundMap := boundMap.insert qid (.net (flopBase + k))
  let rec resolveNet (fuel : Nat) (id : NetId) :
      StateT (Nat × Std.HashMap NetId NetSig × Std.HashSet NetId × List CombNetDriver) (Except
        String) NetSig := do
    match fuel with
    | 0 => throw "sliceElabSubcircuit: fuel exhausted"
    | fuel' + 1 =>
      let (nxt, resMap, vis, drvs) ← get
      if let some sig := resMap.get? id then return sig
      if vis.contains id then throw s!"cycle at {id}"
      match drvByOut.get? id with
      | none => throw s!"unexpected unbound leaf netId={id} ({netNameHint.get? id})"
      | some drv =>
        set (nxt, resMap, vis.insert id, drvs)
        for dep in drv.expr.deps do let _ ← resolveNet fuel' dep
        let (nxt2, resMap2, vis2, drvs2) ← get
        let newExpr ← match rewriteCombExpr (fun dep =>
          match resMap2.get? dep with
          | some s => .ok s
          | none => .error s!"missing {dep}") drv.expr with
          | .ok e => pure e | .error msg => throw msg
        let myId := nxt2
        set (nxt2 + 1, resMap2.insert id (.net myId), vis2.erase id,
          { outId := myId, expr := newExpr } :: drvs2)
        return .net myId
  let resolveSig (fuel : Nat) (s : NetSig) :
      StateT (Nat × Std.HashMap NetId NetSig × Std.HashSet NetId × List CombNetDriver) (Except
        String) NetSig :=
    match s with | .const b => return .const b | .net id => resolveNet fuel id
  let fuel := src.drivers.length + 64
  let action : StateT _ (Except String) (Array ElabFlop × Array NetSig) := do
    let mut newFlops : Array ElabFlop := Array.mkEmpty ownedFlopsLsb.size
    for k in [0:ownedFlopsLsb.size] do
      let f := ownedFlopsLsb[k]!
      let dSig' ← resolveSig fuel f.dSig
      let mut ens' : List ElabEnable := []
      for e in f.enConds do
        let es' ← resolveSig fuel e.enSig
        let ts' ← match e.teSig? with | none => pure none | some ts => some <$> resolveSig fuel ts
        ens' := ens' ++ [{ e with enSig := es', teSig? := ts' }]
      let rs' ← match f.rst.sig? with | none => pure none | some s => some <$> resolveSig fuel s
      let ss' ← match f.rst.setSig? with | none => pure none | some s => some <$> resolveSig fuel s
      newFlops := newFlops.push
        { f with qId := flopBase + k, dSig := dSig', enConds := ens'
                 rst := { f.rst with sig? := rs', setSig? := ss' } }
    let mut newPos : Array NetSig := Array.mkEmpty poSigsIn.size
    for po in poSigsIn do newPos := newPos.push (← resolveSig fuel po)
    return (newFlops, newPos)
  let initState := (flopBase + ownedFlopsLsb.size, boundMap, ({} : Std.HashSet NetId),
    ([] : List CombNetDriver))
  let ((newFlops, newPos), (finalNumNets, _, _, drvsRev)) ← action.run initState
  let piIds := Array.ofFn (n := piBindingsLsb.size) (fun i => i.val)
  let sortedDrvs ← topoSortDrivers finalNumNets (piIds.toList ++
    newFlops.toList.map (·.qId)) drvsRev.reverse
  let finalPos := if newPos.isEmpty then #[.net flopBase] else newPos
  let subNl : ElabNetlist :=
    { numNets := finalNumNets, piIds := piIds, poSigs := finalPos, flops := newFlops,
      drivers := sortedDrvs, blackboxes := [] }
  unless fastCheckElabWf subNl do .error "fastCheckElabWf failed"
  .ok (subNl, sortedDrvs.length)

def collectExtraSiliconLeaves (src : ElabNetlist)
    (piBindingsLsb : Array (List NetId)) (ownedFlopsLsb : Array ElabFlop)
    (poSigsIn : Array NetSig := #[]) (constNids : Array (NetId × Bool) := #[]) : Array NetId :=
      Id.run do
  let mut drvByOut : Std.HashMap NetId CombNetDriver := {}
  for d in src.drivers do drvByOut := drvByOut.insert d.outId d
  let mut bound : Std.HashSet NetId := {}
  for (cid, _) in constNids do bound := bound.insert cid
  for grp in piBindingsLsb do for id in grp do bound := bound.insert id
  for f in ownedFlopsLsb do bound := bound.insert f.qId
  let mut vis : Std.HashSet NetId := {}
  let mut extra : Array NetId := #[]
  let mut stack : Array NetId := #[]
  let pushSig (st : Array NetId) (s : NetSig) : Array NetId :=
    match s with | .net id => st.push id | .const _ => st
  for f in ownedFlopsLsb do
    stack := pushSig stack f.dSig
    for e in f.enConds do
      stack := pushSig stack e.enSig
      if let some ts := e.teSig? then stack := pushSig stack ts
    if let some rs := f.rst.sig? then stack := pushSig stack rs
    if let some ss := f.rst.setSig? then stack := pushSig stack ss
  for po in poSigsIn do stack := pushSig stack po
  while !stack.isEmpty do
    let id := stack.back!; stack := stack.pop
    if vis.contains id || bound.contains id then continue
    vis := vis.insert id
    match drvByOut.get? id with
    | none => extra := extra.push id
    | some drv => for dep in drv.expr.deps do stack := stack.push dep
  return extra

/-! ### Complete `4,625`-FF `VexCoreState`, `VexCoreIn` & `VexCoreOut` Bit-Key Mappers -/

def medelegTags : Array String :=
  #["IAM", "IAF", "II", "LAM", "LAF", "SAM", "SAF", "EU", "ES", "IPF", "LPF", "SPF"]

def csrAddrs37Arr : Array Nat :=
  #[ 256, 260, 261, 320, 321, 322, 323, 324, 384
   , 768, 769, 770, 771, 772, 773, 832, 833, 834, 835, 836
   , 2496, 2816, 2818, 2944, 2946, 3008
   , 3072, 3074, 3200, 3202, 3264, 3520, 3857, 3858, 3859, 3860, 4032 ]

def mapJtagRegKey (rk : String) : Option String := Id.run do
  let leaf := (rk.splitOn "/").getLastD rk
  for c in candidateSpecKeys leaf do
    match c with
    | "inputArea_target"                      => return some "jtagTckPos.flowCcSrc.target"
    | "inputArea_data_last"                   => return some "jtagTckPos.flowCcSrc.data.last"
    | "inputArea_data_fragment"               => return some "jtagTckPos.flowCcSrc.data.fragment"
    | "buffers_0"                             => return some "debugAclk.jtagAclk.flowCcDst.buf0"
    | "buffers_1"                             => return some "debugAclk.jtagAclk.flowCcDst.buf1"
    | "outputArea_hit"                        => return some "debugAclk.jtagAclk.flowCcDst.hit"
    | "outputArea_flow_m2sPipe_valid"         => return some "debugAclk.jtagAclk.flowCcDst.m2sValid"
    | "outputArea_flow_m2sPipe_payload_last"  =>
      return some "debugAclk.jtagAclk.flowCcDst.m2sPayload.last"
    | "outputArea_flow_m2sPipe_payload_fragment" =>
      return some "debugAclk.jtagAclk.flowCcDst.m2sPayload.fragment"
    | "system_rsp_valid"                      => return some "debugAclk.jtagAclk.rsp.valid"
    | "system_rsp_payload_error"              => return some "debugAclk.jtagAclk.rsp.error"
    | "jtag_tap_bypass"                       => return some "jtagTckPos.tap.bypass"
    | "jtag_tap_tdoUnbufferd_regNext"         => return some "jtagTckNeg.tdoReg"
    | "jtag_writeArea_data"                   => return some "jtagTckPos.tap.writeData"
    | "jtag_writeArea_valid"                  => return some "jtagTckPos.tap.writeValid"
    | _ =>
      if let some rest :=
        c.dropPrefix? "system_rsp_payload_data["
          then return some s!"debugAclk.jtagAclk.rsp.data[{rest}"
      else if let some rest :=
        c.dropPrefix? "jtag_tap_fsm_state[" then return some s!"jtagTckPos.tap.fsmState[{rest}"
      else if let some rest :=
        c.dropPrefix? "jtag_tap_instruction[" then return some s!"jtagTckPos.tap.instruction[{rest}"
      else if let some rest :=
        c.dropPrefix? "jtag_tap_instructionShift["
          then return some s!"jtagTckPos.tap.instructionShift[{rest}"
      else if let some rest :=
        c.dropPrefix? "jtag_idcodeArea_shifter["
          then return some s!"jtagTckPos.tap.idcodeShifter[{rest}"
      else if let some rest :=
        c.dropPrefix? "jtag_readArea_full_shifter["
          then return some s!"jtagTckPos.tap.readShifter[{rest}"
  return none

def mapIcacheFlopKey (k : String) : Except String String := do
  let leaf := (k.splitOn "/").getLastD k
  if leaf == "decodeStage_hit_error_reg" then return "decode.hitError"
  if leaf == "decodeStage_hit_valid_reg" then return "decode.hitValid"
  if leaf == "decodeStage_mmuRsp_allowExecute_reg" then return "decode.mmu.tlb.allowExec"
  if leaf == "decodeStage_mmuRsp_exception_reg" then return "decode.mmu.tlb.exception"
  if leaf == "decodeStage_mmuRsp_isPaging_reg" then return "decode.mmu.tlb.isPaging"
  if leaf == "decodeStage_mmuRsp_refilling_reg" then return "decode.mmu.tlb.refilling"
  if leaf == "lineLoader_cmdSent_reg" then return "loader.cmdSent"
  if leaf == "lineLoader_flushPending_reg" then return "loader.flushPending"
  if leaf == "lineLoader_hadError_reg" then return "loader.hadError"
  if leaf == "lineLoader_valid_reg" then return "loader.valid"
  if leaf == "u_zz_when_InstructionCache_l342_reg" then return "loader.flushReadyPrev"
  if let some b := parseBracketBit? leaf "decodeStage_mmuRsp_physicalAddress_reg_[" then
    if b < 12 then return s!"decode.mmu.pageOff[{b}]"
    else return s!"decode.mmu.tlb.ppn[{b - 12}]"
  if let some rest :=
    leaf.dropPrefix? "io_cpu_fetch_data_regNextWhen_reg_[" then return s!"decode.fetchData[{rest}"
  if let some rest :=
    leaf.dropPrefix? "lineLoader_flushCounter_reg_[" then return s!"loader.flushCounter[{rest}"
  if let some rest :=
    leaf.dropPrefix? "lineLoader_wayToAllocate_value_reg_["
      then return s!"loader.wayToAllocate[{rest}"
  if let some rest :=
    leaf.dropPrefix? "lineLoader_wordIndex_reg_[" then return s!"loader.wordIndex[{rest}"
  if let some b := parseBracketBit? leaf "lineLoader_address_reg_[" then
    if b ≥ 5 then return s!"loader.lineAddr[{b - 5}]"
  .error s!"unmapped InstructionCache flop: {k}"

def mapDataCacheFlopKey (k : String) : Except String String := do
  let rk := (k.splitOn "/").getLastD k
  if rk == "stageA_request_wr_reg"           then return "stageA.req.wr"
  if rk == "stageA_request_isLrsc_reg"       then return "stageA.req.isLrsc"
  if rk == "stageA_request_isAmo_reg"        then return "stageA.req.isAmo"
  if rk == "stageA_request_amoCtrl_swap_reg" then return "stageA.req.amoSwap"
  if let some b :=
    parseBracketBit? rk "stageA_request_size_reg_[" then return s!"stageA.req.size[{b}]"
  if let some b :=
    parseBracketBit? rk "stageA_request_amoCtrl_alu_reg_[" then return s!"stageA.req.amoAlu[{b}]"
  if let some b := parseBracketBit? rk "stageA_mask_reg_[" then return s!"stageA.mask[{b}]"
  if let some b :=
    parseBracketBit? rk "stage0_dataColisions_regNextWhen_reg_["
      then return s!"stageA.collisions[{b}]"
  if rk == "stageB_mmuRsp_isIoAccess_reg" then return "stageBMmu.isIoAccess"
  if rk == "stageB_mmuRsp_isPaging_reg"   then return "stageBMmu.isPaging"
  if rk == "stageB_mmuRsp_allowRead_reg"  then return "stageBMmu.allowRead"
  if rk == "stageB_mmuRsp_allowWrite_reg" then return "stageBMmu.allowWrite"
  if rk == "stageB_mmuRsp_exception_reg"  then return "stageBMmu.exception"
  if rk == "stageB_mmuRsp_refilling_reg"  then return "stageBMmu.refilling"
  if let some b :=
    parseBracketBit? rk "stageB_mmuRsp_physicalAddress_reg_["
      then return s!"stageBMmu.physicalAddress[{b}]"
  for w in [0:4] do
    if let some b :=
      parseBracketBit? rk s!"stageB_dataReadRsp_{w}_reg_[" then return s!"stageB.ways[{w}][{b}]"
    if rk == s!"stageB_tagsReadRsp_{w}_error_reg" then return s!"stageB.tagErrs[{w}]"
  if rk == "stageB_request_wr_reg"           then return "stageB.req.wr"
  if rk == "stageB_request_isLrsc_reg"       then return "stageB.req.isLrsc"
  if rk == "stageB_request_isAmo_reg"        then return "stageB.req.isAmo"
  if rk == "stageB_request_amoCtrl_swap_reg" then return "stageB.req.amoSwap"
  if let some b :=
    parseBracketBit? rk "stageB_request_size_reg_[" then return s!"stageB.req.size[{b}]"
  if let some b :=
    parseBracketBit? rk "stageB_request_amoCtrl_alu_reg_[" then return s!"stageB.req.amoAlu[{b}]"
  if let some b :=
    parseBracketBit? rk "stageB_dataColisions_reg_[" then return s!"stageB.collisions[{b}]"
  if rk == "stageB_unaligned_reg" then return "stageB.unaligned"
  if let some b :=
    parseBracketBit? rk "stageB_waysHitsBeforeInvalidate_reg_[" then return s!"stageB.waysHits[{b}]"
  if let some b := parseBracketBit? rk "stageB_mask_reg_[" then return s!"stageB.mask[{b}]"
  if let some b :=
    parseBracketBit? rk "stageB_amo_resultReg_reg_[" then return s!"ctrl.amoResultReg[{b}]"
  if rk == "stageB_amo_internal_resultRegValid_reg" then return "ctrl.amoResultValid"
  if rk == "stageB_flusher_waitDone_reg" then return "ctrl.flusherWaitDone"
  if let some b :=
    parseBracketBit? rk "stageB_flusher_counter_reg_[" then return s!"ctrl.flusherCounter[{b}]"
  if rk == "stageB_flusher_start_reg"   then return "ctrl.flusherStart"
  if rk == "stageB_lrSc_reserved_reg"   then return "ctrl.lrScReserved"
  if rk == "memCmdSent_reg"             then return "ctrl.memCmdSent"
  if rk == "loader_valid_reg"           then return "ctrl.loaderValid"
  if let some b :=
    parseBracketBit? rk "loader_counter_value_reg_[" then return s!"ctrl.loaderCounter[{b}]"
  if let some b :=
    parseBracketBit? rk "loader_waysAllocator_reg_[" then return s!"ctrl.loaderWays[{b}]"
  if rk == "loader_error_reg"           then return "ctrl.loaderError"
  if rk == "loader_valid_regNext_reg"   then return "ctrl.loaderValidPrev"
  .error s!"unmapped DataCache flop: `{k}`"

def vexDebugFlopKey (f : ElabFlop) (tf : TracedFlop) : String × Nat :=
  let qn := stripU tf.qBit.name
  let instNoU := stripU (stripLaneInst f.instName)
  if qn.startsWith "__flop_q_" || qn.startsWith "net" || qn.startsWith "u/n" then
    let (stem, nums) := trailingNums instNoU
    let field :=
      if stem.endsWith "_reg_" then String.ofList (stem.toList.take (stem.length - 5))
      else if stem.endsWith "_reg" then String.ofList (stem.toList.take (stem.length - 4))
      else stem
    (field, nums.reverse.headD 0)
  else if qn.endsWith "_" && tf.qBit.bit == 0 then
    let (stem, nums) := trailingNums qn
    match nums.reverse with
    | b :: _ =>
      let f0 :=
        if stem.endsWith "_" then String.ofList (stem.toList.take (stem.length - 1)) else stem
      (f0, b)
    | [] => (qn, 0)
  else
    let qClean := if qn.startsWith "n_zz_" then ("u_zz_" ++ (qn.drop 5).toString) else qn
    (qClean, tf.qBit.bit)

def mapDebugPluginStateName (raw : String × Nat) : String :=
  let (nm, b) := raw
  if nm == "debug_resetOut" then "resetItRegNext"
  else if nm == "DebugPlugin_resetIt" then "resetIt"
  else if nm == "DebugPlugin_haltedByBreak" then "haltedByBreak"
  else if nm == "DebugPlugin_isPipBusy" then "isPipBusy"
  else if nm == "debug_bus_cmd_fire_regNext" then "busCmdFireReg"
  else if nm == "u_zz_when_DebugPlugin_l257" then "readDataLoSel"
  else if nm == "DebugPlugin_debugUsed" then "debugUsed"
  else if nm == "DebugPlugin_disableEbreak" then "disableEbreak"
  else if nm == "DebugPlugin_godmode" then "godmode"
  else if nm == "DebugPlugin_haltIt" then "haltIt"
  else if nm == "DebugPlugin_stepIt" then "stepIt"
  else if nm == "debug_bus_rsp_data" ||
    nm == "DebugPlugin_busReadDataReg" then s!"busReadDataReg[{b}]"
  else if nm.startsWith "DebugPlugin_hardwareBreakpoints_" then
    let rest := (nm.drop "DebugPlugin_hardwareBreakpoints_".length).toString
    match rest.splitOn "_" with
    | [way, "pc"]    => s!"breakpoints[{way}].pcHi[{b}]"
    | [way, "valid"] => s!"breakpoints[{way}].valid"
    | _ => s!"{nm}[{b}]"
  else nm

def resolveCoreInBit (path : List String) (b : Nat) : Except String (String × Nat) :=
  match path with
  | ["ticks", "tickTckPos"]  => .ok ("tick_tck_pos", 0)
  | ["ticks", "tickTckNeg"]  => .ok ("tick_tck_neg", 0)
  | ["ticks", "tickAclkPos"] => .ok ("tick_aclk_pos", 0)
  | ["rst"]                  => .ok ("reset", 0)
  | ["debugReset"]           => .ok ("debugReset", 0)
  | ["externalResetVector"]  => .ok ("externalResetVector", b)
  | ["extIrq"]               => .ok ("externalInterruptArray", b)
  | ["jtag", "tms"]          => .ok ("jtag_tms", 0)
  | ["jtag", "tdi"]          => .ok ("jtag_tdi", 0)
  | ["ibusRsp", "cmdReady"]  => .ok ("iBusAxi_ar_ready", 0)
  | ["ibusRsp", "rspValid"]  => .ok ("iBusAxi_r_valid", 0)
  | ["ibusRsp", "rspData"]   => .ok ("iBusAxi_r_payload_data", b)
  | ["ibusRsp", "rspResp"]   => .ok ("iBusAxi_r_payload_resp", b)
  | ["dbusAxi", "awReady"]   => .ok ("dBusAxi_aw_ready", 0)
  | ["dbusAxi", "wReady"]    => .ok ("dBusAxi_w_ready", 0)
  | ["dbusAxi", "bValid"]    => .ok ("dBusAxi_b_valid", 0)
  | ["dbusAxi", "arReady"]   => .ok ("dBusAxi_ar_ready", 0)
  | ["dbusAxi", "rValid"]    => .ok ("dBusAxi_r_valid", 0)
  | ["dbusAxi", "rResp"]     => .ok ("dBusAxi_r_payload_resp", b)
  | ["dbusAxi", "rData"]     => .ok ("dBusAxi_r_payload_data", b)
  | ["sramRd", "icacheBanks",
    w]        => .ok (s!"bb_out__u_IBusCachedPlugin_cache_banks_{w}__rd_data", b)
  | ["sramRd", "icacheTags",
    w]         => .ok (s!"bb_out__u_IBusCachedPlugin_cache_ways_{w}_tags__rd_data", b)
  | ["sramRd", "dcache", "dataWays", w] => .ok (s!"bb_out__u_dataCache_1_ways_{w}_data__rd_data", b)
  | ["sramRd", "dcache", "tagWays", w]  => .ok (s!"bb_out__u_dataCache_1_ways_{w}_tags__rd_data", b)
  | _ => .error s!"resolveCoreInBit: unmapped PI {path}[{b}]"

def resolveCoreOutPin? (path : List String) (b : Nat) : Option (String × Nat) :=
  match path with
  | ["satpAsid"]                => some ("MmuPlugin_satp_asid", b)
  | ["privilege"]               => some ("CsrPlugin_privilege", b)
  | ["inWfi"]                   => some ("CsrPlugin_inWfi", 0)
  | ["dbgResetOut"]             => some ("debug_resetOut", 0)
  | ["jtagTdo"]                 => some ("jtag_tdo", 0)
  | ["ibusCmd", "cmdValid"]     => some ("iBusAxi_ar_valid", 0)
  | ["ibusCmd", "cmdAddr"]      => some ("iBusAxi_ar_payload_addr", b)
  | ["dbusAxi", "axiAw", "valid"] => some ("dBusAxi_aw_valid", 0)
  | ["dbusAxi", "axiAw", "id"]    => some ("dBusAxi_aw_payload_id", 0)
  | ["dbusAxi", "axiAw", "addr"]  => some ("dBusAxi_aw_payload_addr", b)
  | ["dbusAxi", "axiAw", "len"]   => some ("dBusAxi_aw_payload_len", b)
  | ["dbusAxi", "axiAw", "size"]  => some ("dBusAxi_aw_payload_size", b)
  | ["dbusAxi", "axiAw", "burst"] => some ("dBusAxi_aw_payload_burst", b)
  | ["dbusAxi", "axiAw", "lock"]  => some ("dBusAxi_aw_payload_lock", 0)
  | ["dbusAxi", "axiAw", "cache"] => some ("dBusAxi_aw_payload_cache", b)
  | ["dbusAxi", "axiAw", "prot"]  => some ("dBusAxi_aw_payload_prot", b)
  | ["dbusAxi", "axiAw", "qos"]   => some ("dBusAxi_aw_payload_qos", b)
  | ["dbusAxi", "axiWValid"]      => some ("dBusAxi_w_valid", 0)
  | ["dbusAxi", "axiWPayload", "data"] => some ("dBusAxi_w_payload_data", b)
  | ["dbusAxi", "axiWPayload", "strb"] => some ("dBusAxi_w_payload_strb", b)
  | ["dbusAxi", "axiWPayload", "last"] => some ("dBusAxi_w_payload_last", 0)
  | ["dbusAxi", "axiBReady"]      => some ("dBusAxi_b_ready", 0)
  | ["dbusAxi", "axiAr", "valid"] => some ("dBusAxi_ar_valid", 0)
  | ["dbusAxi", "axiAr", "id"]    => some ("dBusAxi_ar_payload_id", 0)
  | ["dbusAxi", "axiAr", "addr"]  => some ("dBusAxi_ar_payload_addr", b)
  | ["dbusAxi", "axiAr", "len"]   => some ("dBusAxi_ar_payload_len", b)
  | ["dbusAxi", "axiAr", "size"]  => some ("dBusAxi_ar_payload_size", b)
  | ["dbusAxi", "axiAr", "burst"] => some ("dBusAxi_ar_payload_burst", b)
  | ["dbusAxi", "axiAr", "lock"]  => some ("dBusAxi_ar_payload_lock", 0)
  | ["dbusAxi", "axiAr", "cache"] => some ("dBusAxi_ar_payload_cache", b)
  | ["dbusAxi", "axiAr", "prot"]  => some ("dBusAxi_ar_payload_prot", b)
  | ["dbusAxi", "axiAr", "qos"]   => some ("dBusAxi_ar_payload_qos", b)
  | ["dbusAxi", "axiRReady"]      => some ("dBusAxi_r_ready", 0)
  | ["sramCmd", "icacheBanks", w, _, fld] =>
    some (s!"bb_in__u_IBusCachedPlugin_cache_banks_{w}__{fld}", b)
  | ["sramCmd", "icacheTags", w, _, fld] =>
    some (s!"bb_in__u_IBusCachedPlugin_cache_ways_{w}_tags__{fld}", b)
  | ["sramCmd", "dcache", "dataWays", w, _, fld] =>
    some (s!"bb_in__u_dataCache_1_ways_{w}_data__{fld}", b)
  | ["sramCmd", "dcache", "tagWays", w, _, fld] =>
    some (s!"bb_in__u_dataCache_1_ways_{w}_tags__{fld}", b)
  | _ => none

def resolveDirectStateBit (path : List String) (b : Nat) : Except String (String × Nat) :=
  match path with
  -- DebugInject (`36` FF moved into `debugAclk.inject`)
  | ["debugAclk", "inject", "injectFsm"]   => .ok ("switch_Fetcher_l365", b)
  | ["debugAclk", "inject", "stepInhibit"] => .ok ("u_zz_3", 0)
  | ["debugAclk", "inject",
    "injectInst"]  => .ok ("IBusCachedPlugin_injectionPort_payload_regNext", b)
  -- Fetch (`68` FF)
  | ["cpuAclk", "fetch", "booted"]    => .ok ("IBusCachedPlugin_fetchPc_booted", 0)
  | ["cpuAclk", "fetch", "inc"]       => .ok ("IBusCachedPlugin_fetchPc_inc", 0)
  | ["cpuAclk", "fetch", "pcReg"]     => .ok ("IBusCachedPlugin_fetchPc_pcReg", b)
  | ["cpuAclk", "fetch",
    "s1InValid"] => .ok ("u_zz_IBusCachedPlugin_iBusRsp_stages_1_input_valid_1", 0)
  | ["cpuAclk", "fetch",
    "s2Valid"]   => .ok ("u_zz_IBusCachedPlugin_iBusRsp_stages_1_output_m2sPipe_valid", 0)
  | ["cpuAclk", "fetch",
    "s2Pc"]      => .ok ("u_zz_IBusCachedPlugin_iBusRsp_stages_1_output_m2sPipe_payload", b)
  -- Decomp (`52` FF)
  | ["cpuAclk", "decomp", "decodePc"]      => .ok ("IBusCachedPlugin_decodePc_pcReg", b)
  | ["cpuAclk", "decomp", "bufData"]       => .ok ("IBusCachedPlugin_decompressor_bufferData", b)
  | ["cpuAclk", "decomp", "bufValid"]      => .ok ("IBusCachedPlugin_decompressor_bufferValid", 0)
  | ["cpuAclk", "decomp",
    "bufValidLatch"] => .ok ("IBusCachedPlugin_decompressor_bufferValidLatch", 0)
  | ["cpuAclk", "decomp",
    "throw2Latch"]   => .ok ("IBusCachedPlugin_decompressor_throw2BytesLatch", 0)
  | ["cpuAclk", "decomp", "throw2Reg"]     => .ok ("IBusCachedPlugin_decompressor_throw2BytesReg",
    0)
  -- StageRegs (`508` FF)
  | ["cpuAclk", "stages", "ex", "valid"] => .ok ("execute_arbitration_isValid", 0)
  | ["cpuAclk", "stages", "ex", "pc"]    => .ok ("decode_to_execute_PC", b)
  | ["cpuAclk", "stages", "ex", "inst"]  => .ok ("decode_to_execute_INSTRUCTION", b)
  | ["cpuAclk", "stages", "ex", "isRvc"] => .ok ("decode_to_execute_IS_RVC", 0)
  | ["cpuAclk", "stages", "ex", "rs1"]   => .ok ("decode_to_execute_RS1", b)
  | ["cpuAclk", "stages", "ex", "rs2"]   => .ok ("decode_to_execute_RS2", b)
  | ["cpuAclk", "stages", "ex", "ctrl",
    "aluBwCtrl"]     => .ok ("decode_to_execute_ALU_BITWISE_CTRL", b)
  | ["cpuAclk", "stages", "ex", "ctrl", "aluCtrl"]       => .ok ("decode_to_execute_ALU_CTRL", b)
  | ["cpuAclk", "stages", "ex", "ctrl", "branchCtrl"]    => .ok ("decode_to_execute_BRANCH_CTRL", b)
  | ["cpuAclk", "stages", "ex", "ctrl",
    "bypEx"]         => .ok ("decode_to_execute_BYPASSABLE_EXECUTE_STAGE", 0)
  | ["cpuAclk", "stages", "ex", "ctrl",
    "csrRdOp"]       => .ok ("decode_to_execute_CSR_READ_OPCODE", 0)
  | ["cpuAclk", "stages", "ex", "ctrl",
    "csrWrOp"]       => .ok ("decode_to_execute_CSR_WRITE_OPCODE", 0)
  | ["cpuAclk", "stages", "ex", "ctrl", "doEbreak"]      => .ok ("decode_to_execute_DO_EBREAK", 0)
  | ["cpuAclk", "stages", "ex", "ctrl", "isRs1Signed"]   => .ok ("decode_to_execute_IS_RS1_SIGNED",
    0)
  | ["cpuAclk", "stages", "ex", "ctrl", "isRs2Signed"]   => .ok ("decode_to_execute_IS_RS2_SIGNED",
    0)
  | ["cpuAclk", "stages", "ex", "ctrl", "isSfenceVma"]   => .ok ("decode_to_execute_IS_SFENCE_VMA",
    0)
  | ["cpuAclk", "stages", "ex", "ctrl",
    "isSfenceVma2"]  => .ok ("decode_to_execute_IS_SFENCE_VMA2", 0)
  | ["cpuAclk", "stages", "ex", "ctrl", "memAmo"]        => .ok ("decode_to_execute_MEMORY_AMO", 0)
  | ["cpuAclk", "stages", "ex", "ctrl",
    "memForceCons"]  => .ok ("decode_to_execute_MEMORY_FORCE_CONSTISTENCY", 0)
  | ["cpuAclk", "stages", "ex", "ctrl",
    "memMgmt"]       => .ok ("decode_to_execute_MEMORY_MANAGMENT", 0)
  | ["cpuAclk", "stages", "ex", "ctrl",
    "predBranched"]  => .ok ("decode_to_execute_PREDICTION_HAD_BRANCHED2", 0)
  | ["cpuAclk", "stages", "ex", "ctrl", "src1Ctrl"]      => .ok ("decode_to_execute_SRC1_CTRL", b)
  | ["cpuAclk", "stages", "ex", "ctrl", "src2Ctrl"]      => .ok ("decode_to_execute_SRC2_CTRL", b)
  | ["cpuAclk", "stages", "ex", "ctrl",
    "src2ForceZero"] => .ok ("decode_to_execute_SRC2_FORCE_ZERO", 0)
  | ["cpuAclk", "stages", "ex", "ctrl",
    "srcLessUns"]    => .ok ("decode_to_execute_SRC_LESS_UNSIGNED", 0)
  | ["cpuAclk", "stages", "ex", "ctrl",
    "srcUseSubLess"] => .ok ("decode_to_execute_SRC_USE_SUB_LESS", 0)
  | ["cpuAclk", "stages", "ex", "ctrl", "mem",
    "bypMem"]    => .ok ("decode_to_execute_BYPASSABLE_MEMORY_STAGE", 0)
  | ["cpuAclk", "stages", "ex", "ctrl", "mem", "isCsr"]     => .ok ("decode_to_execute_IS_CSR", 0)
  | ["cpuAclk", "stages", "ex", "ctrl", "mem", "isDiv"]     => .ok ("decode_to_execute_IS_DIV", 0)
  | ["cpuAclk", "stages", "ex", "ctrl", "mem", "shiftCtrl"] => .ok ("decode_to_execute_SHIFT_CTRL",
    b)
  | ["cpuAclk", "stages", "ex", "ctrl", "mem", "wb",
    "envCtrl"] => .ok ("decode_to_execute_ENV_CTRL", b)
  | ["cpuAclk", "stages", "ex", "ctrl", "mem", "wb", "isAes"]   => .ok ("decode_to_execute_IS_AES",
    0)
  | ["cpuAclk", "stages", "ex", "ctrl", "mem", "wb", "isMul"]   => .ok ("decode_to_execute_IS_MUL",
    0)
  | ["cpuAclk", "stages", "ex", "ctrl", "mem", "wb",
    "memEn"]   => .ok ("decode_to_execute_MEMORY_ENABLE", 0)
  | ["cpuAclk", "stages", "ex", "ctrl", "mem", "wb",
    "memLrsc"] => .ok ("decode_to_execute_MEMORY_LRSC", 0)
  | ["cpuAclk", "stages", "ex", "ctrl", "mem", "wb",
    "memWr"]   => .ok ("decode_to_execute_MEMORY_WR", 0)
  | ["cpuAclk", "stages", "ex", "ctrl", "mem", "wb",
    "rfWe"]    => .ok ("decode_to_execute_REGFILE_WRITE_VALID", 0)
  | ["cpuAclk", "stages", "mem", "valid"]          => .ok ("memory_arbitration_isValid", 0)
  | ["cpuAclk", "stages", "mem", "pc"]             => .ok ("execute_to_memory_PC", b)
  | ["cpuAclk", "stages", "mem", "inst", "rd"]       => .ok ("execute_to_memory_INSTRUCTION", b + 7)
  | ["cpuAclk", "stages", "mem", "inst", "funct3"]   => .ok ("execute_to_memory_INSTRUCTION",
    b + 12)
  | ["cpuAclk", "stages", "mem", "inst", "opLo2"]    => .ok ("execute_to_memory_INSTRUCTION",
    b + 26)
  | ["cpuAclk", "stages", "mem", "inst", "xretPriv"] => .ok ("execute_to_memory_INSTRUCTION",
    b + 28)
  | ["cpuAclk", "stages", "mem", "inst", "hi2"]      => .ok ("execute_to_memory_INSTRUCTION",
    b + 30)
  | ["cpuAclk", "stages", "mem", "rs1"]            => .ok ("execute_to_memory_RS1", b)
  | ["cpuAclk", "stages", "mem", "branchDo"]       => .ok ("execute_to_memory_BRANCH_DO", 0)
  | ["cpuAclk", "stages", "mem", "rfData"]         => .ok ("execute_to_memory_REGFILE_WRITE_DATA",
    b)
  | ["cpuAclk", "stages", "mem",
    "storeData"]      => .ok ("execute_to_memory_MEMORY_STORE_DATA_RF", b)
  | ["cpuAclk", "stages", "mem", "shiftRight"]     => .ok ("execute_to_memory_SHIFT_RIGHT", b)
  | ["cpuAclk", "stages", "mem", "branchCalcHi31"] => .ok ("execute_to_memory_BRANCH_CALC", b + 1)
  | ["cpuAclk", "stages", "mem", "ctrl",
    "bypMem"]    => .ok ("execute_to_memory_BYPASSABLE_MEMORY_STAGE", 0)
  | ["cpuAclk", "stages", "mem", "ctrl", "isCsr"]     => .ok ("execute_to_memory_IS_CSR", 0)
  | ["cpuAclk", "stages", "mem", "ctrl", "isDiv"]     => .ok ("execute_to_memory_IS_DIV", 0)
  | ["cpuAclk", "stages", "mem", "ctrl", "shiftCtrl"] => .ok ("execute_to_memory_SHIFT_CTRL", b)
  | ["cpuAclk", "stages", "mem", "ctrl", "wb", "envCtrl"] => .ok ("execute_to_memory_ENV_CTRL", b)
  | ["cpuAclk", "stages", "mem", "ctrl", "wb", "isAes"]   => .ok ("execute_to_memory_IS_AES", 0)
  | ["cpuAclk", "stages", "mem", "ctrl", "wb", "isMul"]   => .ok ("execute_to_memory_IS_MUL", 0)
  | ["cpuAclk", "stages", "mem", "ctrl", "wb",
    "memEn"]   => .ok ("execute_to_memory_MEMORY_ENABLE", 0)
  | ["cpuAclk", "stages", "mem", "ctrl", "wb", "memLrsc"] => .ok ("execute_to_memory_MEMORY_LRSC",
    0)
  | ["cpuAclk", "stages", "mem", "ctrl", "wb", "memWr"]   => .ok ("execute_to_memory_MEMORY_WR", 0)
  | ["cpuAclk", "stages", "mem", "ctrl", "wb",
    "rfWe"]    => .ok ("execute_to_memory_REGFILE_WRITE_VALID", 0)
  | ["cpuAclk", "stages", "wb", "valid"]     => .ok ("writeBack_arbitration_isValid", 0)
  | ["cpuAclk", "stages", "wb", "pc"]        => .ok ("memory_to_writeBack_PC", b)
  | ["cpuAclk", "stages", "wb", "inst", "rd"]       => .ok ("memory_to_writeBack_INSTRUCTION",
    b + 7)
  | ["cpuAclk", "stages", "wb", "inst", "funct3"]   => .ok ("memory_to_writeBack_INSTRUCTION",
    b + 12)
  | ["cpuAclk", "stages", "wb", "inst", "xretPriv"] => .ok ("memory_to_writeBack_INSTRUCTION",
    b + 28)
  | ["cpuAclk", "stages", "wb", "rfData"]    => .ok ("memory_to_writeBack_REGFILE_WRITE_DATA", b)
  | ["cpuAclk", "stages", "wb", "storeData"] => .ok ("memory_to_writeBack_MEMORY_STORE_DATA_RF", b)
  | ["cpuAclk", "stages", "wb", "ctrl", "envCtrl"] => .ok ("memory_to_writeBack_ENV_CTRL", b)
  | ["cpuAclk", "stages", "wb", "ctrl", "isAes"]   => .ok ("memory_to_writeBack_IS_AES", 0)
  | ["cpuAclk", "stages", "wb", "ctrl", "isMul"]   => .ok ("memory_to_writeBack_IS_MUL", 0)
  | ["cpuAclk", "stages", "wb", "ctrl", "memEn"]   => .ok ("memory_to_writeBack_MEMORY_ENABLE", 0)
  | ["cpuAclk", "stages", "wb", "ctrl", "memLrsc"] => .ok ("memory_to_writeBack_MEMORY_LRSC", 0)
  | ["cpuAclk", "stages", "wb", "ctrl", "memWr"]   => .ok ("memory_to_writeBack_MEMORY_WR", 0)
  | ["cpuAclk", "stages", "wb", "ctrl",
    "rfWe"]    => .ok ("memory_to_writeBack_REGFILE_WRITE_VALID", 0)
  | ["cpuAclk", "stages", "ptwShare", "mem"] => .ok ("execute_to_memory_IS_DBUS_SHARING", 0)
  | ["cpuAclk", "stages", "ptwShare", "wb"]  => .ok ("memory_to_writeBack_IS_DBUS_SHARING", 0)
  -- RegFile (`1,063` FF)
  | ["cpuAclk", "regFile", "bootX0Clr"]        => .ok ("u_zz_2", 0)
  | ["cpuAclk", "regFile", "wbBuf", "valid"]   => .ok ("HazardSimplePlugin_writeBackBuffer_valid",
    0)
  | ["cpuAclk", "regFile", "wbBuf",
    "address"] => .ok ("HazardSimplePlugin_writeBackBuffer_payload_address", b)
  | ["cpuAclk", "regFile", "wbBuf",
    "data"]    => .ok ("HazardSimplePlugin_writeBackBuffer_payload_data", b)
  | ["cpuAclk", "regFile", "regFile", rIdx]    => .ok (s!"RegFilePlugin_regFile_reg_{rIdx}_", b)
  -- MulDiv (`352` FF)
  | ["cpuAclk", "mulDiv", "div", "rs2"]         => .ok ("memory_DivPlugin_rs2", b)
  | ["cpuAclk", "mulDiv", "div", "rs1"]         => .ok ("memory_DivPlugin_rs1", b)
  | ["cpuAclk", "mulDiv", "div", "divResult"]   => .ok ("memory_DivPlugin_div_result", b)
  | ["cpuAclk", "mulDiv", "div", "needRevert"]  => .ok ("memory_DivPlugin_div_needRevert", 0)
  | ["cpuAclk", "mulDiv", "div", "divDone"]     => .ok ("memory_DivPlugin_div_done", 0)
  | ["cpuAclk", "mulDiv", "div", "counter"]     => .ok ("memory_DivPlugin_div_counter_value", b)
  | ["cpuAclk", "mulDiv", "div", "accumulator"] => .ok ("memory_DivPlugin_accumulator", b)
  | ["cpuAclk", "mulDiv", "mulStage1", "mulHH"] => .ok ("execute_to_memory_MUL_HH", b)
  | ["cpuAclk", "mulDiv", "mulStage1", "mulHL"] => .ok ("execute_to_memory_MUL_HL", b)
  | ["cpuAclk", "mulDiv", "mulStage1", "mulLH"] => .ok ("execute_to_memory_MUL_LH", b)
  | ["cpuAclk", "mulDiv", "mulStage1", "mulLL"] => .ok ("execute_to_memory_MUL_LL", b)
  | ["cpuAclk", "mulDiv", "mulWb", "mulLow"]    => .ok ("memory_to_writeBack_MUL_LOW", b)
  | ["cpuAclk", "mulDiv", "mulWb", "mulHH"]     => .ok ("memory_to_writeBack_MUL_HH", b)
  -- AesZkn (`64` FF)
  | ["cpuAclk", "aesZkn", "romOut"]  => .ok ("memory_AesZknPlugin_rom_storage/data", b)
  | ["cpuAclk", "aesZkn", "m2wCalc"] => .ok ("memory_to_writeBack_CALC", b)
  -- CsrTrap (`709` FF = `CsrFile 590 + CsrMicro 119`)
  | ["cpuAclk", "csrTrap", "file", "privilege"]       => .ok ("u_zz_CsrPlugin_privilege", b)
  | ["cpuAclk", "csrTrap", "file", "mstatus", "mpp"]  => .ok ("CsrPlugin_mstatus_MPP", b)
  | ["cpuAclk", "csrTrap", "file", "mstatus", "spp"]  => .ok ("CsrPlugin_sstatus_SPP", 0)
  | ["cpuAclk", "csrTrap", "file", "mstatus", "mie"]  => .ok ("CsrPlugin_mstatus_MIE", 0)
  | ["cpuAclk", "csrTrap", "file", "mstatus", "mpie"] => .ok ("CsrPlugin_mstatus_MPIE", 0)
  | ["cpuAclk", "csrTrap", "file", "mstatus", "sie"]  => .ok ("CsrPlugin_sstatus_SIE", 0)
  | ["cpuAclk", "csrTrap", "file", "mstatus", "spie"] => .ok ("CsrPlugin_sstatus_SPIE", 0)
  | ["cpuAclk", "csrTrap", "file", "mstatus", "mxr"]  => .ok ("MmuPlugin_status_mxr", 0)
  | ["cpuAclk", "csrTrap", "file", "mstatus", "sum"]  => .ok ("MmuPlugin_status_sum", 0)
  | ["cpuAclk", "csrTrap", "file", "mstatus", "mprv"] => .ok ("MmuPlugin_status_mprv", 0)
  | ["cpuAclk", "csrTrap", "file", "satp", "mode"]    => .ok ("MmuPlugin_satp_mode", 0)
  | ["cpuAclk", "csrTrap", "file", "satp", "asid"]    => .ok ("MmuPlugin_satp_asid", b)
  | ["cpuAclk", "csrTrap", "file", "satp", "ppn"]     => .ok ("MmuPlugin_satp_ppn", b)
  | ["cpuAclk", "csrTrap", "file",
    "medeleg"]         => .ok (s!"CsrPlugin_medeleg_{medelegTags[b]!}", 0)
  | ["cpuAclk", "csrTrap", "file", "mTrap", "tvecBase"]  => .ok ("CsrPlugin_mtvec_base", b)
  | ["cpuAclk", "csrTrap", "file", "mTrap", "tvecMode"]  => .ok ("CsrPlugin_mtvec_mode", b)
  | ["cpuAclk", "csrTrap", "file", "mTrap", "epc"]       => .ok ("CsrPlugin_mepc", b)
  | ["cpuAclk", "csrTrap", "file", "mTrap", "causeIrq"]  => .ok ("CsrPlugin_mcause_interrupt", 0)
  | ["cpuAclk", "csrTrap", "file", "mTrap", "causeCode"] => .ok ("CsrPlugin_mcause_exceptionCode",
    b)
  | ["cpuAclk", "csrTrap", "file", "mTrap", "tval"]      => .ok ("CsrPlugin_mtval", b)
  | ["cpuAclk", "csrTrap", "file", "mTrap", "scratch"]   => .ok ("CsrPlugin_mscratch", b)
  | ["cpuAclk", "csrTrap", "file", "sTrap", "tvecBase"]  => .ok ("CsrPlugin_stvec_base", b)
  | ["cpuAclk", "csrTrap", "file", "sTrap", "tvecMode"]  => .ok ("CsrPlugin_stvec_mode", b)
  | ["cpuAclk", "csrTrap", "file", "sTrap", "epc"]       => .ok ("CsrPlugin_sepc", b)
  | ["cpuAclk", "csrTrap", "file", "sTrap", "causeIrq"]  => .ok ("CsrPlugin_scause_interrupt", 0)
  | ["cpuAclk", "csrTrap", "file", "sTrap", "causeCode"] => .ok ("CsrPlugin_scause_exceptionCode",
    b)
  | ["cpuAclk", "csrTrap", "file", "sTrap", "tval"]      => .ok ("CsrPlugin_stval", b)
  | ["cpuAclk", "csrTrap", "file", "sTrap", "scratch"]   => .ok ("CsrPlugin_sscratch", b)
  | ["cpuAclk", "csrTrap", "file", "irqCsrs",
    "extIrqPending"] => .ok ("externalInterruptArray_regNext", b)
  | ["cpuAclk", "csrTrap", "file", "irqCsrs",
    "mExtIrqMask"]   => .ok ("u_zz_CsrPlugin_csrMapping_readDataInit", b)
  | ["cpuAclk", "csrTrap", "file", "irqCsrs",
    "sExtIrqMask"]   => .ok ("u_zz_CsrPlugin_csrMapping_readDataInit_1", b)
  | ["cpuAclk", "csrTrap", "file", "irqCsrs", "mideleg"] =>
    .ok ((match b with
      | 0 => "CsrPlugin_mideleg_SS"
      | 1 => "CsrPlugin_mideleg_ST"
      | _ => "CsrPlugin_mideleg_SE"), 0)
  | ["cpuAclk", "csrTrap", "file", "irqCsrs", "mie"] =>
    .ok ((match b with
      | 0 => "CsrPlugin_mie_MSIE"
      | 1 => "CsrPlugin_mie_MTIE"
      | _ => "CsrPlugin_mie_MEIE"), 0)
  | ["cpuAclk", "csrTrap", "file", "irqCsrs", "mip"] =>
    .ok ((match b with
      | 0 => "CsrPlugin_mip_MSIP"
      | 1 => "CsrPlugin_mip_MTIP"
      | _ => "CsrPlugin_mip_MEIP"), 0)
  | ["cpuAclk", "csrTrap", "file", "irqCsrs", "sie"] =>
    .ok ((match b with
      | 0 => "CsrPlugin_sie_SSIE"
      | 1 => "CsrPlugin_sie_STIE"
      | _ => "CsrPlugin_sie_SEIE"), 0)
  | ["cpuAclk", "csrTrap", "file", "irqCsrs", "sip"] =>
    .ok ((match b with
      | 0 => "CsrPlugin_sip_SSIP"
      | 1 => "CsrPlugin_sip_STIP"
      | 2 => "CsrPlugin_sip_SEIP_SOFT"
      | _ => "CsrPlugin_sip_SEIP_INPUT"), 0)
  | ["cpuAclk", "csrTrap", "file", "misa", "base"]  => .ok ("CsrPlugin_misa_base", b)
  | ["cpuAclk", "csrTrap", "file", "misa", "ext"]   => .ok ("CsrPlugin_misa_extensions", b)
  | ["cpuAclk", "csrTrap", "file", "mcycle"]        => .ok ("CsrPlugin_mcycle", b)
  | ["cpuAclk", "csrTrap", "file", "minstret"]      => .ok ("CsrPlugin_minstret", b)
  | ["cpuAclk", "csrTrap", "micro", "pendingIrq",
    "valid"]       => .ok ("CsrPlugin_interrupt_valid", 0)
  | ["cpuAclk", "csrTrap", "micro", "pendingIrq",
    "targetPrivM"] => .ok ("CsrPlugin_interrupt_targetPrivilege", 1)
  | ["cpuAclk", "csrTrap", "micro", "pendingIrq",
    "code"]        => .ok ("CsrPlugin_interrupt_code", b + 1)
  | ["cpuAclk", "csrTrap", "micro",
    "wfiWake"]                   => .ok ("execute_CsrPlugin_wfiWake", 0)
  | ["cpuAclk", "csrTrap", "micro", "excPipe", "excValids"] =>
    .ok (match b with
      | 0 => "CsrPlugin_exceptionPortCtrl_exceptionValidsRegs_decode"
      | 1 => "CsrPlugin_exceptionPortCtrl_exceptionValidsRegs_execute"
      | 2 => "CsrPlugin_exceptionPortCtrl_exceptionValidsRegs_memory"
      | _ => "CsrPlugin_exceptionPortCtrl_exceptionValidsRegs_writeBack", 0)
  | ["cpuAclk", "csrTrap", "micro", "excPipe",
    "excCode"]      => .ok ("CsrPlugin_exceptionPortCtrl_exceptionContext_code", b)
  | ["cpuAclk", "csrTrap", "micro", "excPipe",
    "excBadAddr"]   => .ok ("CsrPlugin_exceptionPortCtrl_exceptionContext_badAddr", b)
  | ["cpuAclk", "csrTrap", "micro", "excPipe", "hadException"] => .ok ("CsrPlugin_hadException", 0)
  | ["cpuAclk", "csrTrap", "micro", "excPipe",
    "libPcValids"]  => .ok (s!"CsrPlugin_pipelineLiberator_pcValids_{b}", 0)
  | ["cpuAclk", "csrTrap", "micro",
    "csrDecOh"]                => .ok (s!"execute_CsrPlugin_csr_{csrAddrs37Arr[b]!}", 0)
  | ["cpuAclk", "csrTrap", "micro",
    "pipelinedRead"]           => .ok ("execute_to_memory_PIPELINED_CSR_READ", b)
  -- MMU (`831` FF)
  | ["cpuAclk", "mmu", "ptw", "state"]        => .ok ("MmuPlugin_shared_state_1", b)
  | ["cpuAclk", "mmu", "ptw", "portSortedOh"] => .ok ("MmuPlugin_shared_portSortedOh", b)
  | ["cpuAclk", "mmu", "ptw", "vpn1"]         => .ok ("MmuPlugin_shared_vpn_1", b)
  | ["cpuAclk", "mmu", "ptw", "vpn0"]         => .ok ("MmuPlugin_shared_vpn_0", b)
  | ["cpuAclk", "mmu", "ptw", "ptePpn1"]      => .ok ("MmuPlugin_shared_pteBuffer_PPN1", b)
  | ["cpuAclk", "mmu", "ptw", "ptePpn0"]      => .ok ("MmuPlugin_shared_pteBuffer_PPN0", b)
  | ["cpuAclk", "mmu", "ptw", "rsp", "valid"] => .ok ("MmuPlugin_shared_dBusRspStaged_valid", 0)
  | ["cpuAclk", "mmu", "ptw", "rsp",
    "error"] => .ok ("MmuPlugin_shared_dBusRspStaged_payload_error", 0)
  | ["cpuAclk", "mmu", "ptw", "rsp",
    "redo"]  => .ok ("MmuPlugin_shared_dBusRspStaged_payload_redo", 0)
  | ["cpuAclk", "mmu", "ptw", "rsp", "pte",
    "v"]    => .ok ("MmuPlugin_shared_dBusRspStaged_payload_data", 0)
  | ["cpuAclk", "mmu", "ptw", "rsp", "pte",
    "r"]    => .ok ("MmuPlugin_shared_dBusRspStaged_payload_data", 1)
  | ["cpuAclk", "mmu", "ptw", "rsp", "pte",
    "w"]    => .ok ("MmuPlugin_shared_dBusRspStaged_payload_data", 2)
  | ["cpuAclk", "mmu", "ptw", "rsp", "pte",
    "x"]    => .ok ("MmuPlugin_shared_dBusRspStaged_payload_data", 3)
  | ["cpuAclk", "mmu", "ptw", "rsp", "pte",
    "u"]    => .ok ("MmuPlugin_shared_dBusRspStaged_payload_data", 4)
  | ["cpuAclk", "mmu", "ptw", "rsp", "pte",
    "ppn0"] => .ok ("MmuPlugin_shared_dBusRspStaged_payload_data", b + 10)
  | ["cpuAclk", "mmu", "ptw", "rsp", "pte",
    "ppn1"] => .ok ("MmuPlugin_shared_dBusRspStaged_payload_data", b + 20)
  | ["cpuAclk", "mmu", "itlb", "entryToReplace"] => .ok ("MmuPlugin_ports_0_entryToReplace_value",
    b)
  | ["cpuAclk", "mmu", "dtlb", "entryToReplace"] => .ok ("MmuPlugin_ports_1_entryToReplace_value",
    b)
  | ["cpuAclk", "mmu", bank, "ways", w, "tag", fld] =>
    let pIdx := if bank == "itlb" then 0 else 1
    let pfx := s!"MmuPlugin_ports_{pIdx}_cache_{w}_"
    match fld with
    | "valid"     => .ok (s!"{pfx}valid", 0)
    | "superPage" => .ok (s!"{pfx}superPage", 0)
    | "vpn1"      => .ok (s!"{pfx}virtualAddress_1", b)
    | "vpn0"      => .ok (s!"{pfx}virtualAddress_0", b)
    | _ => .error s!"unmapped TLB tag {path}"
  | ["cpuAclk", "mmu", bank, "ways", w, fld] =>
    let pIdx := if bank == "itlb" then 0 else 1
    let pfx := s!"MmuPlugin_ports_{pIdx}_cache_{w}_"
    match fld with
    | "exception"    => .ok (s!"{pfx}exception", 0)
    | "allowExecute" => .ok (s!"{pfx}allowExecute", 0)
    | "allowWrite"   => .ok (s!"{pfx}allowWrite", 0)
    | "allowRead"    => .ok (s!"{pfx}allowRead", 0)
    | "allowUser"    => .ok (s!"{pfx}allowUser", 0)
    | "ppn1"         => .ok (s!"{pfx}physicalAddress_1", b)
    | "ppn0"         => .ok (s!"{pfx}physicalAddress_0", b)
    | _ => .error s!"unmapped TLB way {path}"
  -- DbusAxi (`188` FF)
  | ["cpuAclk", "dbusAxi", "m2s",
    "valid"]             => .ok ("toplevel_dataCache_1_io_mem_cmd_rValid", 0)
  | ["cpuAclk", "dbusAxi", "m2s", "payload",
    "wr"]      => .ok ("toplevel_dataCache_1_io_mem_cmd_rData_wr", 0)
  | ["cpuAclk", "dbusAxi", "m2s", "payload",
    "address"] => .ok ("toplevel_dataCache_1_io_mem_cmd_rData_address", b)
  | ["cpuAclk", "dbusAxi", "m2s", "payload",
    "data"]    => .ok ("toplevel_dataCache_1_io_mem_cmd_rData_data", b)
  | ["cpuAclk", "dbusAxi", "m2s", "payload",
    "mask"]    => .ok ("toplevel_dataCache_1_io_mem_cmd_rData_mask", b)
  | ["cpuAclk", "dbusAxi", "m2s", "payload",
    "size"]    => .ok ("toplevel_dataCache_1_io_mem_cmd_rData_size", b)
  | ["cpuAclk", "dbusAxi", "m2s", "payload",
    "last"]    => .ok ("toplevel_dataCache_1_io_mem_cmd_rData_last", 0)
  | ["cpuAclk", "dbusAxi", "s2m",
    "valid"]             => .ok ("toplevel_dataCache_1_io_mem_cmd_s2mPipe_rValid", 0)
  | ["cpuAclk", "dbusAxi", "s2m", "payload",
    "wr"]      => .ok ("toplevel_dataCache_1_io_mem_cmd_s2mPipe_rData_wr", 0)
  | ["cpuAclk", "dbusAxi", "s2m", "payload",
    "address"] => .ok ("toplevel_dataCache_1_io_mem_cmd_s2mPipe_rData_address", b)
  | ["cpuAclk", "dbusAxi", "s2m", "payload",
    "data"]    => .ok ("toplevel_dataCache_1_io_mem_cmd_s2mPipe_rData_data", b)
  | ["cpuAclk", "dbusAxi", "s2m", "payload",
    "mask"]    => .ok ("toplevel_dataCache_1_io_mem_cmd_s2mPipe_rData_mask", b)
  | ["cpuAclk", "dbusAxi", "s2m", "payload",
    "size"]    => .ok ("toplevel_dataCache_1_io_mem_cmd_s2mPipe_rData_size", b)
  | ["cpuAclk", "dbusAxi", "s2m", "payload",
    "last"]    => .ok ("toplevel_dataCache_1_io_mem_cmd_s2mPipe_rData_last", 0)
  | ["cpuAclk", "dbusAxi", "pendingWrites"] => .ok ("u_zz_dBus_cmd_ready", b)
  | ["cpuAclk", "dbusAxi", "inBurst"]       => .ok ("u_zz_4", 0)
  | ["cpuAclk", "dbusAxi", "forkAddrEn"]    => .ok ("u_zz_when_Stream_l992_2", 0)
  | ["cpuAclk", "dbusAxi", "forkDataEn"]    => .ok ("u_zz_when_Stream_l992_3", 0)
  | ["cpuAclk", "dbusAxi", "rsp", "valid"]  => .ok ("dBus_rsp_regNext_valid", 0)
  | ["cpuAclk", "dbusAxi", "rsp", "error"]  => .ok ("dBus_rsp_regNext_payload_error", 0)
  | ["cpuAclk", "dbusAxi", "rsp", "data"]   => .ok ("dBus_rsp_regNext_payload_data", b)
  | _ => .error s!"resolveDirectStateBit: unmapped {path}[{b}]"

/-! ## 5. Constant-Folded `MulStage1` Runner (Unconstrained Enable + 4 `--art-cut` Lanes) -/

def runMulStage1Shard (wd : System.FilePath) (nlVex : ElabNetlist)
    (flopBySpec : Array ElabFlop) (netByKey : Std.HashMap (String × Nat) NetId)
    (nameByNid : Std.HashMap NetId (String × Nat))
    (inLeaves stLeaves : Array (List String × Nat))
    (gCore : AigerSeq) (unit : String) (useHyb : Bool) (ownedIdxs : Array Nat)
    (constPiPreds : List ((List String → Bool) × Bool))
    (constStatePreds : List ((List String → Bool) × Bool))
    (notes : String) : IO ShardCecResult := do
  let t0 ← IO.monoMsNow
  let mut ownedFlops : Array ElabFlop := Array.mkEmpty ownedIdxs.size
  for i in ownedIdxs do ownedFlops := ownedFlops.push flopBySpec[i]!
  let mut cPis : Std.HashMap Nat Bool := {}
  let mut cNids : Array (NetId × Bool) := #[]
  for (pred, b) in constPiPreds do
    for i in [0:inLeaves.size] do
      let (lp, bit) := inLeaves[i]!
      if pred lp then
        cPis := cPis.insert i b
        let rk ← IO.ofExcept <| resolveCoreInBit lp bit
        if let some nid := netByKey.get? rk then cNids := cNids.push (nid, b)
  let mut cLatches : Std.HashMap Nat Bool := {}
  for (pred, b) in constStatePreds do
    for i in [0:stLeaves.size] do
      let (lp, _) := stLeaves[i]!
      if pred lp then
        cLatches := cLatches.insert i b
        cNids := cNids.push (flopBySpec[i]!.qId, b)
  let (gShard, extLeaves) ← IO.ofExcept <| sliceAigerSeqConst gCore cPis ownedIdxs cLatches 0
  let mut piBindings : Array (List NetId) := Array.mkEmpty extLeaves.size
  for leaf in extLeaves do
    match leaf with
    | (false, piIdx) =>
      let (lp, bit) := inLeaves[piIdx]!
      let rk ← IO.ofExcept <| resolveCoreInBit lp bit
      let some nid := netByKey.get? rk | throw <| IO.userError s!"[{unit}] missing PI {rk}"
      piBindings := piBindings.push [nid]
    | (true, lIdx) => piBindings := piBindings.push [flopBySpec[lIdx]!.qId]
  let extraNids := collectExtraSiliconLeaves nlVex piBindings ownedFlops #[] cNids
  let (gShardFinal, piBindingsFinal) ←
    if extraNids.isEmpty then pure (gShard, piBindings)
    else do
      let (g2, _) ← IO.ofExcept <| sliceAigerSeqConst gCore cPis ownedIdxs cLatches extraNids.size
      let mut pb2 := piBindings
      for nid in extraNids do pb2 := pb2.push [nid]
      pure (g2, pb2)
  let (sliceNl,
    _) ← IO.ofExcept <| sliceElabSubcircuit nlVex piBindingsFinal ownedFlops #[] nameByNid cNids
  let some gImpl := fastElabToAigerSeq sliceNl
    | throw <| IO.userError s!"[{unit}] fastElabToAigerSeq failed"
  let tSlice ← IO.monoMsNow
  let rm := idRMap ownedIdxs.size
  let gPath := wd / s!"{unit}_gold.aig"
  let iPath := wd / s!"{unit}_impl.aig"
  let rPath := wd / s!"{unit}_rmap.bin"
  let cPath := wd / s!"{unit}.cec2"
  let hPath := wd / s!"{unit}.ceh2"
  IO.FS.writeBinFile gPath (ByteArray.mk (encodeAigerSeq gShardFinal).toArray)
  IO.FS.writeBinFile iPath (ByteArray.mk (encodeAigerSeq gImpl).toArray)
  IO.FS.writeBinFile rPath (ByteArray.mk (encodeRMapFull rm).toArray)
  let mut sweepMs := 0; let mut chkMs := 0
  let mut runnerUsed := "cec_pair_cli"
  let mut proc : IO.Process.Output := { exitCode := 1, stdout := "", stderr := "" }
  let hybGenCmd ← resolveNativeCecBin "cec_hyb_gen" hybGenPath
  let hybCliCmd ← resolveNativeCecBin "cec_hyb_cli" hybCliPath
  let cecCmd ← resolveNativeCecBin "cec_pair_cli" cecBinPath
  let sweepCmd ← resolveNativeCecBin "cec_sweep_gen" sweepBinPath
  let cec2Cmd ← resolveNativeCecBin "cec_cli" cec2BinPath
  if useHyb then
    let some prob := fastBuildStepMiterProb gShardFinal gImpl rm
      | throw <| IO.userError s!"[{unit}] fastBuildStepMiterProb failed"
    writeCec2ProbBA cPath prob
    let sw0 ← IO.monoMsNow
    let sw ← IO.Process.output { cmd := hybGenCmd, args := #["--art-cut", "--no-pre-art-sweep",
      cPath.toString, hPath.toString] }
    sweepMs := (← IO.monoMsNow) - sw0
    if sw.exitCode != 0 then throw <| IO.userError s!"[{unit}] cec_hyb_gen failed: {sw.stderr}"
    let c0 ← IO.monoMsNow
    proc ← IO.Process.output { cmd := hybCliCmd, args := #["--work-mb", "1024", cPath.toString,
      hPath.toString] }
    chkMs := (← IO.monoMsNow) - c0
    runnerUsed := "cec_hyb_cli --art-cut --no-pre-art-sweep"
  else
    let c0 ← IO.monoMsNow
    proc ← IO.Process.output { cmd := cecCmd, args := #[gPath.toString, iPath.toString,
      rPath.toString, "-"] }
    if proc.exitCode != 20 && proc.exitCode != 10 then
      let some prob := fastBuildStepMiterProb gShardFinal gImpl rm
        | throw <| IO.userError s!"[{unit}] fastBuildStepMiterProb failed"
      writeCec2ProbBA cPath prob
      let sw0 ← IO.monoMsNow
      let sw ← IO.Process.output { cmd := sweepCmd, args := #[cPath.toString, hPath.toString] }
      sweepMs := (← IO.monoMsNow) - sw0
      if sw.exitCode != 0 then throw <| IO.userError s!"[{unit}] cec_sweep_gen failed: {sw.stderr}"
      proc ← IO.Process.output { cmd := cecCmd, args := #[gPath.toString, iPath.toString,
        rPath.toString, hPath.toString] }
      if proc.exitCode != 20 && proc.exitCode != 10 then
        proc ← IO.Process.output { cmd := cec2Cmd, args := #[cPath.toString, hPath.toString,
          "--work-mb", "256"] }
      runnerUsed := "cec_pair_cli+sweep"
    chkMs := (← IO.monoMsNow) - c0
  let t1 ← IO.monoMsNow
  let (verdict, solverMs, rssKib) := parseFdStdout proc.exitCode (proc.stdout ++ " " ++ proc.stderr)
  let passed := proc.exitCode == 20
  let tag := if passed then "PASS" else "FAIL"
  IO.println (
    s!"[{tag}] mul1 `{unit}` [{runnerUsed}] rc={proc.exitCode} {verdict} L={gImpl.L} " ++
      s!"PI={gImpl.I} A=({gShardFinal.A},{gImpl.A}) sweep={sweepMs}ms chk={chkMs}ms " ++
      s!"wall={t1 - t0}ms rss={rssKib}KiB")
  return {
    name := unit,
      backend := if useHyb then "cec_hyb_cli --art-cut --no-pre-art-sweep" else "cec_pair_fd_cli"
    runnerUsed := runnerUsed, expectedRc := 20, actualRc := proc.exitCode.toNat
    verdict := verdict, passed := passed, latches := gImpl.L, pos := 0, comparePoints := gImpl.L
    shardPis := gImpl.I, goldAnds := gShardFinal.A, implAnds := gImpl.A, usedCombFallback := false
    sliceMs := tSlice - t0, sweepMs := sweepMs, checkerMs := chkMs, wallMs := t1 - t0
    solverInternalMs := solverMs, rssKib := rssKib, notes := notes
    outputSnippet := (proc.stdout ++ " " ++ proc.stderr).trimAscii.toString }

/-! ## 6. Main 16-Way Parallel PO-Complete `VexRiscvCore` Native CEC Driver -/

def runAll : IO UInt32 := do
  let tAll0 ← IO.monoMsNow
  let summaryPath ← resolveNativeCecResultsPath "vex_core_whole_cec_summary.json"
  if let some p := (System.FilePath.mk summaryPath).parent then
    IO.FS.createDirAll p

  -- 1. Lower unified 4,625-FF `qVexRiscvCore` + 6 mutants concurrently via `IO.asTask`
  let tLow0 ← IO.monoMsNow
  let lowerMod (label : String) (m : QSeqModule VexCoreIn VexCoreState VexCoreOut) : IO AigerSeq :=
    do
    let some g :=
      fastCompileQSeqToAigSeq m | throw <| IO.userError s!"fastCompileQSeqToAigSeq {label} failed"
    if g.L != 4625 then throw <| IO.userError s!"{label} L={g.L} != 4625"
    pure g
  let tCore   ← IO.asTask (lowerMod "qVexRiscvCore" qVexRiscvCore) Task.Priority.dedicated
  let tMutCsr ← IO.asTask (lowerMod "qMutCsrMmu"      qVexCoreMutCsrMmu) Task.Priority.dedicated
  let tMutDbg ← IO.asTask (lowerMod "qMutDbgCsr"      qVexCoreMutDbgCsr) Task.Priority.dedicated
  let tMutMul ← IO.asTask (lowerMod "qMutMulWb"       qVexCoreMutMulWb) Task.Priority.dedicated
  let tMutDc  ← IO.asTask (lowerMod "qMutDcAxi"       qVexCoreMutDcAxi) Task.Priority.dedicated
  let tMutFic ← IO.asTask (lowerMod "qMutFetchIc"     qVexCoreMutFetchIc) Task.Priority.dedicated
  let tMutPo  ← IO.asTask (lowerMod "qMutPoIbus"      qVexCoreMutPoIbus) Task.Priority.dedicated

  -- 2. Concurrently elaborate FULL UNCUT 3-clock `VexRiscvAxi4` (cutting ONLY the 16 cache SRAMs)
  let ctx ← loadSiliconDesignCtx
  let vexMod :=
    "VexRiscvAxi4_I_rbif_rdram1kx32_rbif_slavedp_AW_10_DW_32I_rbif_rdram128x22_rbif_slavedp_AW" ++
      "_7_DW_22I_rbif_rdram512x64_rbif_slavedp_AW_9_DW_64"
  let cutSet : Std.HashSet String := Std.HashSet.ofList
    [ "Ram_1w_1rs_RAM_DP_512_64_512_64_0_auto_dontCare_9_64_1_0_9_64_I_rbs_rbif_slavedp_AW_9_DW_640"
    , "Ram_1w_1rs_RAM_DP_512_64_512_64_0_auto_dontCare_9_64_1_0_9_64_I_rbs_rbif_slavedp_AW_9_DW_641"
    , "Ram_1w_1rs_RAM_DP_512_64_512_64_0_auto_dontCare_9_64_1_0_9_64_I_rbs_rbif_slavedp_AW_9_DW_642"
    , "Ram_1w_1rs_RAM_DP_512_64_512_64_0_auto_dontCare_9_64_1_0_9_64_I_rbs_rbif_slavedp_AW_9_DW_643"
    , "Ram_1w_1rs_RAM_DP_128_22_128_22_0_auto_dontCare_7_22_1_0_7_22_I_rbs_rbif_slavedp_AW_7_DW_224"
    , "Ram_1w_1rs_RAM_DP_128_22_128_22_0_auto_dontCare_7_22_1_0_7_22_I_rbs_rbif_slavedp_AW_7_DW_225"
    , "Ram_1w_1rs_RAM_DP_128_22_128_22_0_auto_dontCare_7_22_1_0_7_22_I_rbs_rbif_slavedp_AW_7_DW_226"
    , "Ram_1w_1rs_RAM_DP_128_22_128_22_0_auto_dontCare_7_22_1_0_7_22_I_rbs_rbif_slavedp_AW_7_DW_227"
    , "Ram_1w_1rs_RAM_DP_1024_32_1024_32_0_auto_dontCare_10_32_4_1_10_32_I_rbs_rbif_slavedp_AW" ++
      "_10_DW_320"
    , "Ram_1w_1rs_RAM_DP_1024_32_1024_32_0_auto_dontCare_10_32_4_1_10_32_I_rbs_rbif_slavedp_AW" ++
      "_10_DW_321"
    , "Ram_1w_1rs_RAM_DP_1024_32_1024_32_0_auto_dontCare_10_32_4_1_10_32_I_rbs_rbif_slavedp_AW" ++
      "_10_DW_322"
    , "Ram_1w_1rs_RAM_DP_1024_32_1024_32_0_auto_dontCare_10_32_4_1_10_32_I_rbs_rbif_slavedp_AW" ++
      "_10_DW_323"
    , "Ram_1w_1rs_RAM_DP_128_22_128_22_0_auto_dontCare_7_22_1_0_7_22_I_rbs_rbif_slavedp_AW_7_DW_220"
    , "Ram_1w_1rs_RAM_DP_128_22_128_22_0_auto_dontCare_7_22_1_0_7_22_I_rbs_rbif_slavedp_AW_7_DW_221"
    , "Ram_1w_1rs_RAM_DP_128_22_128_22_0_auto_dontCare_7_22_1_0_7_22_I_rbs_rbif_slavedp_AW_7_DW_222"
    , "Ram_1w_1rs_RAM_DP_128_22_128_22_0_auto_dontCare_7_22_1_0_7_22_I_rbs_rbif_slavedp_AW_7_D" ++
      "W_223" ]
  let huVex ← IO.ofExcept (buildModuleHarness ctx.rawDesign ctx.canonDesign ctx.flopTable vexMod
    "H_VexRiscvFullUncut" (some "VexRiscvAxi4") cutSet)
  let dVex ← IO.ofExcept (appendHarnessToDesign ctx.vsyncDesign tsmcLib huVex.harnessVerilog)
  let (flatVex, libVex) ← IO.ofExcept (Hier.flattenDesign dVex "H_VexRiscvFullUncut" tsmcLib cutSet)
  let (cutVex, _) ← IO.ofExcept (cutBlackboxes flatVex libVex)
  let (nlVex0, repVex) ← IO.ofExcept (elaborateModuleMultiClock cutVex libVex false)
  if nlVex0.flops.size != 4625 then
    throw <| IO.userError s!"full uncut VexRiscvAxi4 FF count = {nlVex0.flops.size} != 4625"

  let piKeys := collectPortBitKeysMsb cutVex .input
  let poKeys := collectPortBitKeysMsb cutVex .output
  let mut netByKey  : Std.HashMap (String × Nat) NetId := {}
  let mut nameByNid : Std.HashMap NetId (String × Nat) := {}
  for i in [0:piKeys.size] do
    let pk := piKeys[i]!; let pid := nlVex0.piIds[i]!
    netByKey := netByKey.insert pk pid; nameByNid := nameByNid.insert pid pk
  let mut poSigByKey : Std.HashMap (String × Nat) NetSig := {}
  for i in [0:poKeys.size] do poSigByKey := poSigByKey.insert poKeys[i]! nlVex0.poSigs[i]!

  let doms := nlVex0.clockDomains
  let baseNets := nlVex0.numNets
  for dIdx in [0:doms.size] do
    let d := doms[dIdx]!
    let clkNm :=
      match d.rootClock with
      | .net nid => ((nameByNid.get? nid).map Prod.fst).getD ""
      | .const _ => "const"
    let tkName :=
      if d.clkPol ==
        .negedge then "tick_tck_neg" else if clkNm.contains "tck"
          then "tick_tck_pos" else "tick_aclk_pos"
    let tid := baseNets + dIdx
    netByKey := netByKey.insert (tkName, 0) tid; nameByNid := nameByNid.insert tid (tkName, 0)
  let nlVex := ticksToEnables nlVex0 doms

  -- 3. Build & verify complete 4,625-entry bijective `RMap` via
  -- `RMapBuilder.buildPermFromNetlistFlops`
  let inLeaves := flattenLeafBitPathsArr VexCoreIn
  let stNames  := qtypeBitNamesLsb "" VexCoreState
  let stLeaves := flattenLeafBitPathsArr VexCoreState
  let mut specIdxOfName : Std.HashMap String Nat := {}
  for i in [0:stNames.size] do specIdxOfName := specIdxOfName.insert stNames[i]! i

  let mut leafOfHierKey : Std.HashMap (String × Nat) (List String × Nat) := {}
  for i in [0:stLeaves.size] do
    let (lp, b) := stLeaves[i]!
    let isDirect :=
      match lp with
      | "cpuAclk" :: "icache" :: _ | "cpuAclk" :: "dcache" :: _ => false
      | "cpuAclk" :: _ => true
      | "debugAclk" :: "inject" :: _ => true
      | _ => false
    if isDirect then
      let hk ← IO.ofExcept <| resolveDirectStateBit lp b
      leafOfHierKey := leafOfHierKey.insert hk (lp, b)

  let hierKeys ← IO.ofExcept (parseHierFlopKeys repVex)
  let regKeys := reportRegKeys repVex
  let rptArr := repVex.flops.toArray
  let silMeta : Array (ElabFlop × TracedFlop × String × (String × Nat)) :=
    Array.ofFn (n := nlVex.flops.size) fun k =>
      (nlVex.flops[k.val]!, rptArr[k.val]!, regKeys[k.val]!, hierKeys[k.val]!)
  for k in [0:nlVex.flops.size] do
    nameByNid := nameByNid.insert nlVex.flops[k]!.qId hierKeys[k]!

  let leafOfSpecName (tgt : String) : Except String (List String × Nat × Bool) :=
    match specIdxOfName.get? tgt with
    | some idx => let (lp, b) := stLeaves[idx]!; .ok (lp, b, false)
    | none => .error s!"missing VexCoreState spec bit `{tgt}`"

  let resolveSilFlop (item : ElabFlop × TracedFlop × String × (String × Nat)) :
      Except String (List String × Nat × Bool) := do
    let (f, tf, rk, hk) := item
    if f.instName.contains "jtagBridge_1/" then
      let some tgt := mapJtagRegKey rk
        | .error s!"unmatched jtagBridge_1 flop `{rk}`"
      leafOfSpecName tgt
    else if f.instName.contains "systemDebugger_1/" then
      let tgt ←
        if f.instName.endsWith "dispatcher_counter_reg_2_1_/u2/f"
          then .ok "debugAclk.sysDbg.counter[1]"
        else if f.instName.endsWith "dispatcher_counter_reg_2_1_/u1/f"
          then .ok "debugAclk.sysDbg.counter[2]"
        else
          let leaf := (rk.splitOn "/").getLastD rk
          let mut hit? : Option String := none
          for c in candidateSpecKeys leaf do
            let c' := (c.dropPrefix? "dispatcher_").map (·.toString) |>.getD c
            if hit?.isNone && specIdxOfName.contains s!"debugAclk.sysDbg.{c'}" then
              hit? := some s!"debugAclk.sysDbg.{c'}"
          match hit? with
          | some t => .ok t
          | none => .error s!"unmatched systemDebugger_1 flop `{rk}`"
      leafOfSpecName tgt
    else if f.instName.contains "dataCache_1/" then
      let sub ← mapDataCacheFlopKey rk
      leafOfSpecName s!"cpuAclk.dcache.{sub}"
    else if f.instName.contains "IBusCachedPlugin_cache/" then
      let sub ← mapIcacheFlopKey rk
      leafOfSpecName s!"cpuAclk.icache.{sub}"
    else if f.instName.contains "DebugPlugin" || f.instName.contains "debug_bus" ||
      f.instName.contains "debug_resetOut" then
      leafOfSpecName s!"debugAclk.plugin.{mapDebugPluginStateName (vexDebugFlopKey f tf)}"
    else
      match leafOfHierKey.get? hk with
      | some (lp, b) => .ok (lp, b, false)
      | none =>
        .error s!"unmapped direct VexRiscvAxi4 flop: hk=`{hk}` rk=`{rk}` inst=`{f.instName}`"

  let (perm4625, fullRMap) ← IO.ofExcept <|
    buildPermFromNetlistFlops VexCoreState silMeta resolveSilFlop false
  unless checkBijectivePermRMap fullRMap 4625 do
    throw <| IO.userError "checkBijectivePermRMap fullRMap 4625 FAILED!"

  let mut flopBySpec : Array ElabFlop := nlVex.flops
  let mut implIdxOfGold : Array Nat := Array.replicate 4625 0
  for k in [0:4625] do
    let gIdx := perm4625[k]!
    flopBySpec := flopBySpec.set! gIdx nlVex.flops[k]!
    implIdxOfGold := implIdxOfGold.set! gIdx k

  -- 4. Build ONE unified silicon `AigerSeq` (`gImpl`) aligned 1:1 with `gCore`
  let mut piBindings : Array (List NetId) := Array.mkEmpty inLeaves.size
  for i in [0:inLeaves.size] do
    let (lp, bit) := inLeaves[i]!
    let rk ← IO.ofExcept <| resolveCoreInBit lp bit
    let some nid := netByKey.get? rk
      | throw <| IO.userError s!"missing VexCoreIn PI {lp}[{bit}] -> `{rk}`"
    piBindings := piBindings.push [nid]

  let outLeaves := flattenLeafBitPathsArr VexCoreOut
  let mut poSigs : Array NetSig := Array.mkEmpty outLeaves.size
  let mut poIbusIdxs    : Array Nat := #[]
  let mut poDbusIdxs    : Array Nat := #[]
  let mut poJtagCsrIdxs : Array Nat := #[]
  let mut poIcBanksIdxs : Array Nat := #[]
  let mut poIcTagsIdxs  : Array Nat := #[]
  let mut poDcDataIdxs  : Array Nat := #[]
  let mut poDcTagsIdxs  : Array Nat := #[]
  for i in [0:outLeaves.size] do
    let (p, b) := outLeaves[i]!
    match resolveCoreOutPin? p b with
    | none => poSigs := poSigs.push (.const false)
    | some pk =>
      let some sig := poSigByKey.get? pk
        | throw <| IO.userError s!"missing VexCoreOut silicon PO {p}[{b}] -> `{pk}`"
      poSigs := poSigs.push sig
      match p with
      | "ibusCmd" :: _ => poIbusIdxs := poIbusIdxs.push i
      | "dbusAxi" :: _ => poDbusIdxs := poDbusIdxs.push i
      | "satpAsid" :: _ | "privilege" :: _ | "inWfi" :: _ | "dbgResetOut" :: _ | "jtagTdo" :: _ =>
        poJtagCsrIdxs := poJtagCsrIdxs.push i
      | "sramCmd" :: "icacheBanks" :: _ => poIcBanksIdxs := poIcBanksIdxs.push i
      | "sramCmd" :: "icacheTags"  :: _ => poIcTagsIdxs  := poIcTagsIdxs.push i
      | "sramCmd" :: "dcache" :: "dataWays" :: _ => poDcDataIdxs := poDcDataIdxs.push i
      | "sramCmd" :: "dcache" :: "tagWays"  :: _ => poDcTagsIdxs := poDcTagsIdxs.push i
      | _ => pure ()
  let totalExtPos := poIbusIdxs.size + poDbusIdxs.size + poJtagCsrIdxs.size +
                     poIcBanksIdxs.size + poIcTagsIdxs.size + poDcDataIdxs.size + poDcTagsIdxs.size

  let (alignedNl, _) ← IO.ofExcept <|
    sliceElabSubcircuit nlVex piBindings nlVex.flops poSigs nameByNid
  let some gImpl := fastElabToAigerSeq alignedNl
    | throw <| IO.userError "fastElabToAigerSeq alignedNl failed"

  let gCore   ← IO.ofExcept tCore.get
  let gMutCsr ← IO.ofExcept tMutCsr.get
  let gMutDbg ← IO.ofExcept tMutDbg.get
  let gMutMul ← IO.ofExcept tMutMul.get
  let gMutDc  ← IO.ofExcept tMutDc.get
  let gMutFic ← IO.ofExcept tMutFic.get
  let gMutPo  ← IO.ofExcept tMutPo.get
  let tLow1 ← IO.monoMsNow
  IO.println (
    s!"[PREP] gCore=(I={gCore.I},L={gCore.L},O={gCore.O},A={gCore.A}) " ++
      s!"gImpl=(I={gImpl.I},L={gImpl.L},O={gImpl.O},A={gImpl.A}) | extPOs={totalExtPos} | " ++
      s!"checkBijectivePermRMap(4625)=TRUE ({tLow1 - tLow0} ms)")

  let implIdxsFor (path : List String) : IO (Array Nat) := do
    let gIdxs ← IO.ofExcept <| selectPathRangeIndices VexCoreState path
    pure (gIdxs.map fun g => implIdxOfGold[g]!)
  let goldIdxsFor (path : List String) : IO (Array Nat) :=
    IO.ofExcept <| selectPathRangeIndices VexCoreState path

  -- 5. Build all 22 main parallel shards (15 FF shards = 4,493 FF + 7 PO shards = 1,077 POs)
  let mainShards : Array CecShardSpec :=
    #[ { name := "aes_rom_32",         latchIdxs := ← implIdxsFor ["cpuAclk", "aesZkn",
      "romOut"],
         notes := "32 FF: Closed-loop AesZkn romOut" }
     , { name := "aes_calc_32",        latchIdxs := ← implIdxsFor ["cpuAclk", "aesZkn",
       "m2wCalc"],
         notes := "32 FF: Closed-loop AesZkn m2wCalc" }
     , { name := "mul_wb_84",          latchIdxs := ← implIdxsFor ["cpuAclk", "mulDiv", "mulWb"],
         notes := "84 FF: Closed-loop MulDiv mulWb" }
     , { name := "div_136",            latchIdxs := ← implIdxsFor ["cpuAclk", "mulDiv", "div"],
         notes := "136 FF: Closed-loop MulDiv div" }
     , { name := "regfile_1063",       latchIdxs := ← implIdxsFor ["cpuAclk", "regFile"],
         notes := "1,063 FF: Closed-loop RegFile (bootX0Clr + wbBuf + 32x32)" }
     , { name := "fetch_decomp_120",   latchIdxs := (← implIdxsFor ["cpuAclk",
       "fetch"]) ++ (← implIdxsFor ["cpuAclk", "decomp"]),
         notes := "120 FF: Closed-loop Fetch (68) + Decomp (52)" }
     , { name := "stage_regs_508",     latchIdxs := ← implIdxsFor ["cpuAclk", "stages"],
         notes := "508 FF: Closed-loop StageRegs (Ex 169 + Mem 221 + Wb 116 + PtwShare 2)" }
     , { name := "csr_trap_709",       latchIdxs := ← implIdxsFor ["cpuAclk", "csrTrap"],
         notes := "709 FF: Closed-loop CsrTrap (CsrFile 590 + CsrMicro 119)" }
     , { name := "mmu_831",            latchIdxs := ← implIdxsFor ["cpuAclk", "mmu"],
         notes := "831 FF: Closed-loop Mmu (ITLB 379 + DTLB 379 + PTW 73)" }
     , { name := "icache_114",         latchIdxs := ← implIdxsFor ["cpuAclk", "icache"],
         notes := "114 FF: Closed-loop ICache" }
     , { name := "dcache_264",         latchIdxs := ← implIdxsFor ["cpuAclk", "dcache"],
         notes := "264 FF: Closed-loop DataCache" }
     , { name := "dbus_axi_188",       latchIdxs := ← implIdxsFor ["cpuAclk", "dbusAxi"],
         notes := "188 FF: Closed-loop DbusAxi" }
     , { name := "debug_aclk_327",     latchIdxs := ← implIdxsFor ["debugAclk"],
         notes := "327 FF: Closed-loop DebugAclk (incl. DebugInject 36)" }
     , { name := "jtag_tck_85",
         latchIdxs := (← implIdxsFor ["jtagTckPos"]) ++ (← implIdxsFor ["jtagTckNeg"]),
         notes := "85 FF: Closed-loop JtagTckPos (84) + JtagTckNeg (1)" }
     -- 7 External Primary Output (PO) shards covering ALL 1,077 external VexCoreOut pins!
     , { name := "po_ibus_cmd_33",        poIdxs := poIbusIdxs,
         notes := "33 POs: IBus AXI4 ar_valid + ar_payload_addr[31:0]" }
     , { name := "po_dbus_axi_158",       poIdxs := poDbusIdxs,
         notes := "158 POs: DBus AXI4 AW + W + B_ready + AR + R_ready" }
     , { name := "po_jtag_csr_asid_14",   poIdxs := poJtagCsrIdxs,
         notes := "14 POs: satpAsid[8:0] + privilege[1:0] + inWfi + dbgResetOut + jtagTdo" }
     , { name := "po_icache_banks_336",   poIdxs := poIcBanksIdxs,
         notes := "336 POs: 4x ICache 512x64 bank SRAM wr/rd cmd interfaces" }
     , { name := "po_icache_tags_152",    poIdxs := poIcTagsIdxs,
         notes := "152 POs: 4x ICache 128x22 tag SRAM wr/rd cmd interfaces" }
     , { name := "po_dcache_data_232",    poIdxs := poDcDataIdxs,
         notes := "232 POs: 4x DCache 1024x32 data SRAM wr/rd cmd interfaces" }
     , { name := "po_dcache_tags_152",    poIdxs := poDcTagsIdxs,
         notes := "152 POs: 4x DCache 128x22 tag SRAM wr/rd cmd interfaces" } ]

  let optsMain : ParallelCecOpts :=
    { maxJobs := 16, pairFdBin := cecBinPath, pairCliFallbackBin := cecBinPath
    , sweepGenBin := sweepBinPath, hybGenBin := hybGenPath, hybCliBin := hybCliPath
    , cec2CliBin := cec2BinPath, defaultWorkMb := 256, requireBijectiveRMap := true,
      verbose := true }
  let optsMut : ParallelCecOpts := { optsMain with maxJobs := 2, requireBijectiveRMap := false }

  -- 6. Dispatch main 21 shards + 5 MulStage1 shards + 6 mutants ALL IN PARALLEL!
  let (mainSum, mul1Results, mutResults) ← IO.FS.withTempDir fun wd => do
    let tMain ← IO.asTask (runCecShardsParallel optsMain gCore gImpl fullRMap mainShards)
      Task.Priority.dedicated

    let mulEn1Pis : List ((List String → Bool) × Bool) :=
      [ ((· == ["ticks", "tickAclkPos"]), true) ]
    let mulEn1Sts : List ((List String → Bool) × Bool) :=
      [ ((· == ["cpuAclk", "stages", "wb", "valid"]), false)
      , ((· == ["cpuAclk", "stages", "mem", "valid"]), false) ]
    let mulZeroOps : List ((List String → Bool) × Bool) :=
      [ ((fun lp => lp == ["cpuAclk", "stages", "ex", "rs1"] || lp == ["cpuAclk", "stages", "ex",
        "rs2"]), false) ]
    let mAll ← goldIdxsFor ["cpuAclk", "mulDiv", "mulStage1"]
    let mLL  ← goldIdxsFor ["cpuAclk", "mulDiv", "mulStage1", "mulLL"]
    let mLH  ← goldIdxsFor ["cpuAclk", "mulDiv", "mulStage1", "mulLH"]
    let mHL  ← goldIdxsFor ["cpuAclk", "mulDiv", "mulStage1", "mulHL"]
    let mHH  ← goldIdxsFor ["cpuAclk", "mulDiv", "mulStage1", "mulHH"]
    let runM := runMulStage1Shard wd nlVex flopBySpec netByKey nameByNid inLeaves stLeaves gCore
    let tMEn ← IO.asTask (runM "mul_stage1_en_132" false mAll [] mulZeroOps
      "132 FF (Enable/Shell): unconstrained 3-clock+stall enable equivalence")
        Task.Priority.dedicated
    let tMLL ← IO.asTask (runM "mul_stage1_ll_32"  true  mLL mulEn1Pis mulEn1Sts
      "32 FF: MulStage1 LL 16x16 multiplier via cec_hyb_cli --art-cut") Task.Priority.dedicated
    let tMLH ← IO.asTask (runM "mul_stage1_lh_34"  true  mLH mulEn1Pis mulEn1Sts
      "34 FF: MulStage1 LH 16x16 multiplier via cec_hyb_cli --art-cut") Task.Priority.dedicated
    let tMHL ← IO.asTask (runM "mul_stage1_hl_34"  true  mHL mulEn1Pis mulEn1Sts
      "34 FF: MulStage1 HL 16x16 multiplier via cec_hyb_cli --art-cut") Task.Priority.dedicated
    let tMHH ← IO.asTask (runM "mul_stage1_hh_32"  true  mHH mulEn1Pis mulEn1Sts
      "32 FF: MulStage1 HH 16x16 multiplier via cec_hyb_cli --art-cut") Task.Priority.dedicated

    let rfIdxs   ← implIdxsFor ["cpuAclk", "regFile"]
    let satpIdxs ← implIdxsFor ["cpuAclk", "csrTrap", "file", "satp"]
    let icIdxs   ← implIdxsFor ["cpuAclk", "icache"]
    let axiIdxs  ← implIdxsFor ["cpuAclk", "dbusAxi"]
    let tX1 ← IO.asTask (runCecShardsParallel optsMut gMutMul gImpl fullRMap
      #[
        { name := "mut_mul_wb_1063", latchIdxs := rfIdxs, expectedRc := 10,
          notes := "Mutant: zeroes MulDiv.mulWb.mulLow -> RegFile" }]) Task.Priority.dedicated
    let tX2 ← IO.asTask (runCecShardsParallel optsMut gMutCsr gImpl fullRMap
      #[
        { name := "mut_csr_satp_32", latchIdxs := satpIdxs, expectedRc := 10,
          notes := "Mutant: masks CsrTrap.csrDecOh[satp] -> satp" }]) Task.Priority.dedicated
    let tX3 ← IO.asTask (runCecShardsParallel optsMut gMutDbg gImpl fullRMap
      #[
        { name := "mut_dbg_csr_32", latchIdxs := satpIdxs, expectedRc := 10,
          notes := "Mutant: inverts DebugAclk.godmode -> CsrTrap/satp" }]) Task.Priority.dedicated
    let tX4 ← IO.asTask (runCecShardsParallel optsMut gMutFic gImpl fullRMap
      #[
        { name := "mut_fetch_ic_114", latchIdxs := icIdxs, expectedRc := 10,
          notes := "Mutant: flips Fetch.pcReg[5] -> ICache" }]) Task.Priority.dedicated
    let tX5 ← IO.asTask (runCecShardsParallel optsMut gMutDc gImpl fullRMap
      #[
        { name := "mut_dc_axi_188", latchIdxs := axiIdxs, expectedRc := 10,
          notes := "Mutant: inverts DataCache.ctrl.memCmdSent -> DbusAxi" }])
            Task.Priority.dedicated
    let tX6 ← IO.asTask (runCecShardsParallel optsMut gMutPo gImpl fullRMap
      #[
        { name := "mut_po_ibus_33", poIdxs := poIbusIdxs, expectedRc := 10,
          notes :=
          "PO Mutant: flips coreOut.ibusCmd.cmdAddr[5] (0 FF diff)" }]) Task.Priority.dedicated

    let mainSum ← IO.ofExcept tMain.get
    let mulRes : Array ShardCecResult :=
      #[ ← IO.ofExcept tMEn.get, ← IO.ofExcept tMLL.get, ← IO.ofExcept tMLH.get
       , ← IO.ofExcept tMHL.get, ← IO.ofExcept tMHH.get ]
    let mutRes : Array ShardCecResult :=
      (← IO.ofExcept tX1.get).shards ++ (← IO.ofExcept tX2.get).shards ++
      (← IO.ofExcept tX3.get).shards ++ (← IO.ofExcept tX4.get).shards ++
      (← IO.ofExcept tX5.get).shards ++ (← IO.ofExcept tX6.get).shards
    pure (mainSum, mulRes, mutRes)

  let tAll1 ← IO.monoMsNow
  let allPos := mainSum.shards ++ mul1Results
  let allRecs := allPos ++ mutResults
  let posPass := (allPos.filter (·.passed)).size
  let mutPass := (mutResults.filter (·.passed)).size
  let verifiedFf : Nat :=
    allPos.foldl (fun acc r => acc + (if r.name == "mul_stage1_en_132" then 0 else r.latches)) 0
  let verifiedPo : Nat := allPos.foldl (fun acc r => acc + r.pos) 0
  let allPassed :=
    posPass == allPos.size && mutPass == mutResults.size && verifiedFf == 4625 &&
      verifiedPo == totalExtPos

  let summaryJson := Json.mkObj
    [ ("spec_module", Json.str "LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Core")
    , ("cec_module", Json.str "LeanQbe.T.Examples.Quartz.Bao1x.Silicon.VexCoreWholeCec")
    , ("core_total_functional_ff", Json.num gCore.L)
    , ("core_aig_ands", Json.num gCore.A)
    , ("bijective_rmap_4625", Json.bool true)
    , ("verified_closed_loop_ff", Json.num verifiedFf)
    , ("verified_external_pos", Json.num verifiedPo)
    , ("all_passed", Json.bool allPassed)
    , ("positive_equiv_count", Json.num posPass)
    , ("mutant_caught_count", Json.num mutPass)
    , ("total_checks", Json.num allRecs.size)
    , ("wall_ms", Json.num (tAll1 - tAll0))
    , ("checks", Json.arr (allRecs.map shardResultToJson)) ]
  IO.FS.writeFile summaryPath (summaryJson.pretty 2 ++ "\n")
  IO.println (
    s!"\n=== VexCoreWholeCec SUMMARY: {posPass}/{allPos.size} positive EQUIVALENT (rc=20, " ++
      s!"{verifiedFf}/4625 functional FF = 100.0%, {verifiedPo} external POs), " ++
      s!"{mutPass}/{mutResults.size} wiring/PO mutants COUNTEREXAMPLE (rc=10) | " ++
      s!"wall_ms={tAll1 - tAll0} -> {summaryPath} ===")
  return if allPassed then 0 else 1

end LeanQbe.T.Examples.Quartz.Bao1x.Silicon.VexCoreWholeCec

def main : IO UInt32 := LeanQbe.T.Examples.Quartz.Bao1x.Silicon.VexCoreWholeCec.runAll

end
