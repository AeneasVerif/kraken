/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Bao1xBioNetlist.BioElab
public import LeanQbe.T.Native.Interp
public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.Examples.Cec.KissatLinkMod
public import LeanQbe.T.Examples.Cec.Ref.Wire
public import LeanQbe.T.Examples.Cec.Netlist.NativeWitnessEmit
public import LeanQbe.T.Examples.Quartz.Backend.FastLower
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioAlignBatch2
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Prims
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Filter
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CdcWr
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CdcRd
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Cdc
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Adapter
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Arbiter
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Register
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarAddr
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarRd
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarWr
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Crossbar
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ApbSfr
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Types
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core

/-!
# Opt-in Live Layer L2 BIO Batch-2 Verified CEC Driver (`bio_live_batch2_cec`)

Opt-in executable (NOT in `defaultTargets` of `tier1/lakefile.toml`). Verifies Batch-2 fabricated
silicon modules from SHA-256-verified `$BAOCHIP_BIO_NETLIST_DIR/bio_netlist_redacted.v` against
their Quartz architectural models using LeanQbe's 520-function QBE-IR `cecPlanLinkedMod`
(`cec_check_bytes`, identical `FlatModule` to `CecProc.cecInterpRealization` while remaining
decoupled from heavy Kissat/Bitblast proof rebuilds):

1. **S8 Primitives (`200` FF across `31` modules):**
   - `scc_ff` ×3 (`event_aggregator` `24` FF, `gpdir_aggregator` `32` FF, `gpio_aggregator` `32` FF)
   - `cdc_level_to_pulse0..27` (`28 × 4 = 112` FF, dual-clock `clk_a↑`/`clk_faster↑`)
2. **S6b AXI-Lite Host Side (`660` FF + `2 × 0`-FF filters):**
   - `mem_filter` (`axil_filter_RANGES41`, `0` FF) & `peri_filter` (`axil_filter_RANGES40`, `0` FF)
   - `axil_cdc_wr_...{0,1}` (`2 × 170` FF), `axil_cdc_rd_...{0,1}` (`2 × 160` FF), and composed
     `axil_cdc_...{0,1}` (`2 × 330` FF, dual-clock `s_clk↑`/`m_clk↑`)
3. **S6a AXI-Lite Core Side (`624` FF, incl. ECO 13 confirmation & negative control):**
   - `/prv_axil` (`picorv32_axi_adapter_PIPELINE_AXI_MEM_READY1`, `5` FF)
   - `arbiter` ×4 (`12` FF), `axil_crossbar_addr` ×2 (`6`/`7` FF), `axil_register_{rd,wr}` ×6
     (`373` FF, incl. ECO 13 `71`-FF `axil_register_rd_32_32_4_0_2` + SAT mutant vs clean)
   - `axil_crossbar_rd` (`263` FF), `axil_crossbar_wr` (`356` FF), full `/axil_demux` (`619` FF)
4. **S5 APB SFR (`74` instances = `2,242` FF across `11` parameter shapes):**
   - All `74/74` `apb_sfr2_*` modules (`sfrcnt = 1` & `6`) vs `ApbSfr.{qApbSfr2Word,qApbSfr2Multi}`
5. **S4 PicoRV32 Core Shells (`4 × 525 = 2,100` local FFs):**
   - `picorv32_0_..._12{0..3}` (`mach_0..3__core`, cutting verified `cpuregs` & `genblk1_pcpi_mul`)
     vs `BioAlignBatch2.qPicoRv32Shell` (`525` local FF + `668` connected POs, `piConst = 0`).
-/

set_option autoImplicit false

open LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.KissatLink
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Cec.Netlist.Hier
open LeanQbe.T.Examples.Cec.Netlist.RMapBuilder
open LeanQbe.T.Examples.Cec.Netlist.SiliconAlign
open LeanQbe.T.Examples.Cec.Netlist.NativeWitnessEmit
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Prims
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Filter
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CdcWr
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CdcRd
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Cdc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Adapter
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Arbiter
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Register
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarAddr
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarRd
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarWr
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Crossbar
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ApbSfr
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioCells
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioAlignBatch2
open Bao1xBioNetlist.BioElab

public section

/-! ## 1. Proof-Free QBE-IR `cec_check_bytes` Runner & 64-Way Simulation / Polarity Engine -/

@[expose] def cecWorkCapB2 : Nat := 0x100000

private def cecAbiB2 (workCap : Nat := cecWorkCapB2) : NativeAbi :=
  NativeAbi.ofArgs #[.ptr 0, .len 0, .ptr 1, .len 1, .scratchPtr 0, .scratchLen 0] #[workCap]

structure Batch2CecSession where
  fm   : FlatModule
  fuel : Nat := 200000000

def Batch2CecSession.load (fuel : Nat := 200000000) : IO Batch2CecSession := do
  let flatNat := encodeModuleToNat cecPlanLinkedMod
  let some fm := decodeFlatModule flatNat
    | throw <| IO.userError "Batch2CecSession.load: decodeFlatModule failed"
  return { fm := fm, fuel := fuel }

def Batch2CecSession.checkCec2 (sess : Batch2CecSession) (probBA hintsBA : ByteArray)
    (workCap : Nat := cecWorkCapB2) : IO UInt64 := do
  let res := interpFlatCallBA sess.fm "cec_check_bytes" (cecAbiB2 workCap)
    #[probBA, hintsBA] sess.fuel
  match res with
  | .ok rc _ => return rc
  | .outOfFuel => throw <| IO.userError s!"cec_check_bytes: outOfFuel ({sess.fuel})"
  | .ub => throw <| IO.userError "cec_check_bytes: hit UB"
  | .badAbi => throw <| IO.userError "cec_check_bytes: badAbi"

private def nextRand64 (s : UInt64) : UInt64 :=
  let s1 := s ^^^ (s >>> 12)
  let s2 := s1 ^^^ (s1 <<< 25)
  s2 ^^^ (s2 >>> 27)

private def collectSharedCone (nPi : Nat) (nodes : Array (UInt32 × UInt32))
    (tW rW : UInt32) (maxCone : Nat := 240) : Option (Array Nat × Array Nat) := Id.run do
  let tNd := (tW >>> 1).toNat
  let rNd := (rW >>> 1).toNat
  let gatherAnc (root : Nat) (limit : Nat) : Std.HashSet Nat := Id.run do
    let mut vis : Std.HashSet Nat := {}
    let mut stk : Array Nat := if root > nPi then #[root] else #[]
    while !stk.isEmpty && vis.size < limit do
      let nd := stk.back!; stk := stk.pop
      if vis.contains nd then continue
      vis := vis.insert nd
      if nd > nPi then
        let (l0, l1) := nodes[nd - (nPi + 1)]!
        let n0 := (l0 >>> 1).toNat; let n1 := (l1 >>> 1).toNat
        if n0 > nPi && !vis.contains n0 then stk := stk.push n0
        if n1 > nPi && !vis.contains n1 then stk := stk.push n1
    return vis
  let ancT := gatherAnc tNd 600
  let ancR := gatherAnc rNd 600
  let mut shared : Std.HashSet Nat := {}
  if tNd > nPi && rNd > nPi then
    for nd in ancT do
      if ancR.contains nd && nd != tNd && nd != rNd then
        shared := shared.insert nd
  -- Expand backward from tNd and rNd, stopping at PIs (<= nPi) and `shared` nodes.
  let mut inCone : Std.HashSet Nat := {}
  let mut leafSet : Std.HashSet Nat := {}
  let mut stk : Array Nat := #[]
  if tNd > nPi then stk := stk.push tNd else if tNd > 0 then leafSet := leafSet.insert tNd
  if rNd > nPi then stk := stk.push rNd else if rNd > 0 then leafSet := leafSet.insert rNd
  while !stk.isEmpty do
    let nd := stk.back!; stk := stk.pop
    if inCone.contains nd then continue
    if shared.contains nd then
      leafSet := leafSet.insert nd
      continue
    inCone := inCone.insert nd
    if inCone.size > maxCone then return none
    let (l0, l1) := nodes[nd - (nPi + 1)]!
    for l in [l0, l1] do
      let ch := (l >>> 1).toNat
      if ch == 0 then pure ()
      else if ch ≤ nPi || shared.contains ch then
        leafSet := leafSet.insert ch
      else if !inCone.contains ch then
        stk := stk.push ch
  let cone := (inCone.toList.toArray).qsort (· < ·)
  let leaves := (leafSet.toList.toArray).qsort (· < ·)
  return some (cone, leaves)

private def evalConeExactEquiv (nPi : Nat) (nodes : Array (UInt32 × UInt32))
    (cone leaves : Array Nat) (tW rW : UInt32) : Bool := Id.run do
  let k := leaves.size
  if k > 12 then return false
  let nChunks := if k ≤ 6 then 1 else 1 <<< (k - 6)
  let mask0 : UInt64 :=
    if k == 0 then 1
    else if k < 6 then ((1 : UInt64) <<< (1 <<< k).toUInt64) - 1
    else 0xffffffffffffffff
  let pat6 : Array UInt64 :=
    #[ 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0
     , 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000 ]
  let mut leafIdx : Std.HashMap Nat Nat := {}
  for j in [0:k] do leafIdx := leafIdx.insert leaves[j]! j
  for chunk in [0:nChunks] do
    let mut vals : Std.HashMap Nat UInt64 := {}
    vals := vals.insert 0 0
    for j in [0:k] do
      let w : UInt64 :=
        if j < 6 then pat6[j]!
        else if ((chunk >>> (j - 6)) &&& 1) == 1 then 0xffffffffffffffff else 0
      vals := vals.insert leaves[j]! w
    for nd in cone do
      let (l0, l1) := nodes[nd - (nPi + 1)]!
      let v0 := vals.getD (l0 >>> 1).toNat 0
      let v1 := vals.getD (l1 >>> 1).toNat 0
      let e0 := if (l0 &&& 1) == 1 then ~~~v0 else v0
      let e1 := if (l1 &&& 1) == 1 then ~~~v1 else v1
      vals := vals.insert nd (e0 &&& e1)
    let vt0 := vals.getD (tW >>> 1).toNat 0
    let vr0 := vals.getD (rW >>> 1).toNat 0
    let et := if (tW &&& 1) == 1 then ~~~vt0 else vt0
    let er := if (rW &&& 1) == 1 then ~~~vr0 else vr0
    if ((et ^^^ er) &&& mask0) != 0 then return false
  return true

private def evalConeRandEquiv (nPi : Nat) (nodes : Array (UInt32 × UInt32))
    (cone leaves : Array Nat) (tW rW : UInt32) (rounds : Nat := 8) : Bool := Id.run do
  let mut rng : UInt64 := 0xd1b54a32d192ed03
  for r in [0:rounds] do
    let mut vals : Std.HashMap Nat UInt64 := {}
    vals := vals.insert 0 0
    for lf in leaves do
      rng := nextRand64 rng
      let w := if r % 4 == 1 then rng ||| nextRand64 rng
               else if r % 4 == 2 then rng &&& nextRand64 rng
               else rng
      vals := vals.insert lf w
    for nd in cone do
      let (l0, l1) := nodes[nd - (nPi + 1)]!
      let v0 := vals.getD (l0 >>> 1).toNat 0
      let v1 := vals.getD (l1 >>> 1).toNat 0
      let e0 := if (l0 &&& 1) == 1 then ~~~v0 else v0
      let e1 := if (l1 &&& 1) == 1 then ~~~v1 else v1
      vals := vals.insert nd (e0 &&& e1)
    let vt0 := vals.getD (tW >>> 1).toNat 0
    let vr0 := vals.getD (rW >>> 1).toNat 0
    let et := if (tW &&& 1) == 1 then ~~~vt0 else vt0
    let er := if (rW &&& 1) == 1 then ~~~vr0 else vr0
    if et != er then return false
  return true

private def collectFullCone (nPi : Nat) (nodes : Array (UInt32 × UInt32))
    (tW rW : UInt32) (maxCone : Nat := 1200) : Option (Array Nat × Array Nat) := Id.run do
  let tNd := (tW >>> 1).toNat
  let rNd := (rW >>> 1).toNat
  let mut inCone : Std.HashSet Nat := {}
  let mut leafSet : Std.HashSet Nat := {}
  let mut stk : Array Nat := #[]
  if tNd > nPi then stk := stk.push tNd else if tNd > 0 then leafSet := leafSet.insert tNd
  if rNd > nPi then stk := stk.push rNd else if rNd > 0 then leafSet := leafSet.insert rNd
  while !stk.isEmpty do
    let nd := stk.back!; stk := stk.pop
    if inCone.contains nd then continue
    inCone := inCone.insert nd
    if inCone.size > maxCone then return none
    let (l0, l1) := nodes[nd - (nPi + 1)]!
    for l in [l0, l1] do
      let ch := (l >>> 1).toNat
      if ch == 0 then pure ()
      else if ch ≤ nPi then leafSet := leafSet.insert ch
      else if !inCone.contains ch then stk := stk.push ch
  return some ((inCone.toList.toArray).qsort (· < ·), (leafSet.toList.toArray).qsort (· < ·))

private def buildMiniConeProb (nPi : Nat) (nodes : Array (UInt32 × UInt32))
    (cone leaves : Array Nat) (tW rW : UInt32) : CecProb := Id.run do
  let k := leaves.size
  let mut ndMap : Std.HashMap Nat Nat := {}
  ndMap := ndMap.insert 0 0
  for j in [0:k] do ndMap := ndMap.insert leaves[j]! (j + 1)
  for c in [0:cone.size] do ndMap := ndMap.insert cone[c]! (k + 1 + c)
  let remapLit (l : UInt32) : UInt32 :=
    let newNd := ndMap.getD (l >>> 1).toNat 0
    UInt32.ofNat (2 * newNd) ^^^ (l &&& 1)
  let mut miniNodes : Array (UInt32 × UInt32) := Array.mkEmpty cone.size
  for nd in cone do
    let (l0, l1) := nodes[nd - (nPi + 1)]!
    miniNodes := miniNodes.push (remapLit l0, remapLit l1)
  return { orig := { A := k, nodes := miniNodes }, outs := [(remapLit tW, remapLit rW)] }

private def verifyMiniConeQuick (sess : Batch2CecSession) (nPi : Nat)
    (nodes : Array (UInt32 × UInt32)) (cone leaves : Array Nat) (tW rW : UInt32)
    (probeFuel : Nat := 3000000) : Bool :=
  let mp := buildMiniConeProb nPi nodes cone leaves tW rW
  match interpFlatCallBA sess.fm "cec_check_bytes" (cecAbiB2 0x100000)
      #[encodeCecProbBA mp, .empty] probeFuel with
  | .ok 20 _ => true
  | _ => false

/-- Online-verified `CEH2` FRAIG hint builder (`STRASH` + `EQUIV_SAT` + `OUTPUT_SAT`):
- Frontiers with `k ≤ 12` leaves are verified exhaustively (`evalConeExactEquiv`, 100% exact).
- Larger candidate cones (`≤ maxCone` gates) are probed **only across Gold↔Impl** (`g ≥ goldEnd`
  vs `rOrigNd < goldEnd`) using a bounded `cec_check_bytes` probe (`verifyMiniConeQuick`),
  guaranteeing ZERO false `EQUIV_SAT` hints while cutting intra-circuit probe overhead 5-10×. -/
private def buildFraigHintsB2 (sess : Batch2CecSession) (prob : CecProb)
    (goldGateCount : Nat) (exactOnly : Bool := false) (maxCone : Nat := 1100) :
    Option (ByteArray × Nat × Nat) := Id.run do
  let nPi := prob.orig.A
  let nGates := prob.orig.nodes.size
  let origLen := nPi + 1 + nGates
  let goldEnd := nPi + 1 + goldGateCount
  -- 1. 512-bit (8 x 64) simulation on `prob.orig` (unbiased + dense/sparse patterns)
  let mut sims : Array (Array UInt64) := Array.replicate 8 (Array.replicate origLen 0)
  let mut rng : UInt64 := 0x9e3779b97f4a7c15
  for r in [0:8] do
    let mut arr := sims[r]!
    for k in [0:nPi] do
      rng := nextRand64 rng
      let w :=
        if r == 4 then rng ||| nextRand64 rng
        else if r == 5 then rng &&& nextRand64 rng
        else if r == 6 then rng &&& nextRand64 rng &&& nextRand64 rng
        else if r == 7 then rng ||| nextRand64 rng ||| nextRand64 rng
        else rng
      arr := arr.set! (k + 1) w
    for i in [0:nGates] do
      let (la, lb) := prob.orig.nodes[i]!
      let va := arr[(la >>> 1).toNat]!; let vb := arr[(lb >>> 1).toNat]!
      let ea := if (la &&& 1) == 1 then ~~~va else va
      let eb := if (lb &&& 1) == 1 then ~~~vb else vb
      arr := arr.set! (nPi + 1 + i) (ea &&& eb)
    sims := sims.set! r arr
  let sigOnes (nd : Nat) : Nat := Id.run do
    let mut c := 0
    for r in [0:8] do
      let mut v := sims[r]![nd]!
      while v != 0 do v := v &&& (v - 1); c := c + 1
    return c
  let canonSig (nd : Nat) : (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64) × Bool :=
    let w0 := sims[0]![nd]!; let w1 := sims[1]![nd]!; let w2 := sims[2]![nd]!
    let w3 := sims[3]![nd]!; let w4 := sims[4]![nd]!; let w5 := sims[5]![nd]!
    let w6 := sims[6]![nd]!; let w7 := sims[7]![nd]!
    let flip := (w0 &&& 1) == 1
    let g (w : UInt64) : UInt64 := if flip then ~~~w else w
    ((g w0, g w1, g w2, g w3, g w4 ^^^ (g w6 <<< 1), g w5 ^^^ (g w7 <<< 1)), flip)
  let sigExactEq (nd1 nd2 : Nat) (flipRel : Bool) : Bool := Id.run do
    for r in [0:8] do
      let a := sims[r]![nd1]!; let b := sims[r]![nd2]!
      let b' := if flipRel then ~~~b else b
      if a != b' then return false
    return true
  -- 2. Shadow strash matching `cec_mk_and` 1:1
  let mut newNodes : Array (UInt32 × UInt32) := Array.mkEmpty (nGates + 4 * prob.outs.length + 1)
  let mut ht : Std.HashMap (UInt32 × UInt32) UInt32 := {}
  let mut subst : Array UInt32 := Array.ofFn (n := origLen) fun i =>
    if i.1 ≤ nPi then UInt32.ofNat (2 * i.1) else 0
  let mkAnd (nodes : Array (UInt32 × UInt32)) (hmap : Std.HashMap (UInt32 × UInt32) UInt32)
      (lhs rhs : UInt32) :
      Array (UInt32 × UInt32) × Std.HashMap (UInt32 × UInt32) UInt32 × UInt32 :=
    if lhs == 0 || rhs == 0 then (nodes, hmap, 0)
    else if lhs == 1 then (nodes, hmap, rhs)
    else if rhs == 1 then (nodes, hmap, lhs)
    else if lhs == rhs then (nodes, hmap, lhs)
    else if lhs == (rhs ^^^ 1) then (nodes, hmap, 0)
    else
      let (l, r) := if lhs > rhs then (rhs, lhs) else (lhs, rhs)
      match hmap.get? (l, r) with
      | some lit => (nodes, hmap, lit)
      | none =>
        let nid := nPi + 1 + nodes.size
        let lit := UInt32.ofNat (2 * nid)
        (nodes.push (l, r), hmap.insert (l, r) lit, lit)
  let substLitFast (sub : Array UInt32) (l : UInt32) : UInt32 :=
    (sub[(l >>> 1).toNat]!) ^^^ (l &&& 1)
  let mut repBySig :
      Std.HashMap (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64) (Array (UInt32 × Nat)) := {}
  repBySig := repBySig.insert (0, 0, 0, 0, 0, 0) #[(0, 0)]
  for k in [1:nPi + 1] do
    let (sig, neg) := canonSig k
    let lit := UInt32.ofNat (2 * k) ^^^ (if neg then 1 else 0)
    repBySig := repBySig.insert sig ((repBySig.getD sig #[]).push (lit, k))
  let mut ops : Array Ceh2Op := #[]
  let mut lastStrash : Nat := nPi + 1
  let mut nMerges : Nat := 0
  for i in [0:nGates] do
    let g := nPi + 1 + i
    let (l0, l1) := prob.orig.nodes[i]!
    let a0 := substLitFast subst l0
    let a1 := substLitFast subst l1
    let (nn', ht', tW) := mkAnd newNodes ht a0 a1
    newNodes := nn'; ht := ht'; subst := subst.set! g tW
    let (sig, neg) := canonSig g
    let ones := sigOnes g
    let wellBalanced := 12 ≤ ones && ones ≤ 500
    let cands := repBySig.getD sig #[]
    let mut merged := false
    for (rCanon, rOrigNd) in cands do
      let (_, rNeg) := canonSig rOrigNd
      if !sigExactEq g rOrigNd (neg != rNeg) then continue
      let rW := rCanon ^^^ (if neg then 1 else 0)
      if tW == rW then
        merged := true; break
      if tW != (rW ^^^ 1) then
        let crossCircuit := g ≥ goldEnd && rOrigNd < goldEnd
        let mut chosenCone : Option (Array Nat) := none
        if let some (cone, leaves) := collectSharedCone nPi newNodes tW rW maxCone then
          if leaves.size ≤ 12 then
            if evalConeExactEquiv nPi newNodes cone leaves tW rW then
              chosenCone := some cone
          else if !exactOnly && crossCircuit && wellBalanced && rW ≥ 2 &&
              evalConeRandEquiv nPi newNodes cone leaves tW rW 16 &&
              verifyMiniConeQuick sess nPi newNodes cone leaves tW rW then
            chosenCone := some cone
        if chosenCone.isNone && !exactOnly && crossCircuit && wellBalanced && rW ≥ 2 then
          if let some (coneF, leavesF) := collectFullCone nPi newNodes tW rW maxCone then
            if leavesF.size ≤ 12 then
              if evalConeExactEquiv nPi newNodes coneF leavesF tW rW then
                chosenCone := some coneF
            else if evalConeRandEquiv nPi newNodes coneF leavesF tW rW 16 &&
                verifyMiniConeQuick sess nPi newNodes coneF leavesF tW rW then
              chosenCone := some coneF
        if let some cone := chosenCone then
          if lastStrash < g + 1 then
            ops := ops.push (.strash (g + 1))
            lastStrash := g + 1
          ops := ops.push (.equivSat g rW 0 cone.toList)
          subst := subst.set! g rW
          nMerges := nMerges + 1
          merged := true
          break
    if !merged && cands.size < 6 then
      let tCanon := tW ^^^ (if neg then 1 else 0)
      if !(cands.any fun p => p.1 == tCanon) then
        repBySig := repBySig.insert sig (cands.push (tCanon, g))
  if nMerges == 0 then return none
  if lastStrash < origLen then
    ops := ops.push (.strash origLen)
  -- 3. Shadow foldMiterXor
  let mut acc : UInt32 := 0
  for (ol, or_) in prob.outs do
    let nl := substLitFast subst ol
    let nr := substLitFast subst or_
    let (nn1, ht1, nab) := mkAnd newNodes ht nl nr
    let (nn2, ht2, naNb) := mkAnd nn1 ht1 (nl ^^^ 1) (nr ^^^ 1)
    let (nn3, ht3, x) := mkAnd nn2 ht2 (nab ^^^ 1) (naNb ^^^ 1)
    let (nn4, ht4, nand) := mkAnd nn3 ht3 (acc ^^^ 1) (x ^^^ 1)
    newNodes := nn4; ht := ht4; acc := nand ^^^ 1
  -- Collect backward COI of `acc` in `newNodes`
  let mut outConeSet : Std.HashSet Nat := {}
  let mut stk : Array Nat := if (acc >>> 1).toNat > nPi then #[(acc >>> 1).toNat] else #[]
  while !stk.isEmpty do
    let nd := stk.back!; stk := stk.pop
    if outConeSet.contains nd then continue
    outConeSet := outConeSet.insert nd
    let (l0, l1) := newNodes[nd - (nPi + 1)]!
    let n0 := (l0 >>> 1).toNat; let n1 := (l1 >>> 1).toNat
    if n0 > nPi && !outConeSet.contains n0 then stk := stk.push n0
    if n1 > nPi && !outConeSet.contains n1 then stk := stk.push n1
  let outCone := (outConeSet.toList.toArray).qsort (· < ·)
  ops := ops.push (.outputSat outCone.toList)
  return some (ByteArray.mk (encodeCecHints ops.toList).toArray, nMerges, outCone.size)

def Batch2CecSession.checkProbCustomShards (sess : Batch2CecSession) (prob : CecProb)
    (outsArr : Array (UInt32 × UInt32)) (shards : Array (Array Nat)) (maxJobs : Nat := 6)
    (workCap : Nat := cecWorkCapB2) (verbose : Bool := false)
    (useFraigHints : Bool := false) (fraigMinGates : Nat := 0)
    (fraigMaxCone : Nat := 1100) (fraigExactOnly : Bool := false)
    (goldOrigGates : Nat := 0) (lptSort : Bool := false) : IO (UInt64 × Nat) := do
  let mut shardData : Array (Nat × CecProb × ByteArray × Nat × Nat × Nat) := #[]
  for idxs in shards do
    if !idxs.isEmpty then
      let shIdx := shardData.size
      let tw ← IO.ofExcept <| trimCecProbShard s!"sh_{shIdx}" prob outsArr idxs
      let gCnt :=
        if goldOrigGates == 0 then tw.subProb.orig.nodes.size / 2
        else tw.origIdx.foldl (fun c idx => if idx < goldOrigGates then c + 1 else c) 0
      shardData := shardData.push
        (shIdx, tw.subProb, tw.subCec2BA, tw.subProb.orig.nodes.size, idxs.size, gCnt)
  if lptSort then
    shardData := shardData.qsort (fun a b => a.2.2.2.1 > b.2.2.2.1)
  let nShards := shardData.size
  if nShards == 0 then
    let rc ← sess.checkCec2 (encodeCecProbBA prob) .empty workCap
    return (rc, 1)
  if verbose then
    let desc := shardData.toList.map fun (idx, _, _, g, o, _) => s!"#{idx}(G={g},O={o})"
    IO.println s!"    [shards] {nShards} custom shard(s): {desc}"
  let batchSize := max 1 maxJobs
  let mut i := 0
  while i < nShards do
    let hi := min (i + batchSize) nShards
    let mut tasks : Array (Task (Except IO.Error (UInt64 × Nat))) := Array.mkEmpty (hi - i)
    for k in [i:hi] do
      let some (origShIdx, subP, ba, nG, _, gCnt) := shardData[k]? | continue
      let t ← IO.asTask (do
        let ts0 ← IO.monoNanosNow
        let (hBA, nM, remG) :=
          if useFraigHints && nG ≥ fraigMinGates then
            match buildFraigHintsB2 sess subP gCnt fraigExactOnly fraigMaxCone with
            | some (h, nm, rg) => (h, nm, rg)
            | none => (.empty, 0, nG)
          else (.empty, 0, nG)
        let tsH ← IO.monoNanosNow
        let mut rc ← sess.checkCec2 ba hBA workCap
        let tsT1 ← IO.monoNanosNow
        if nG ≥ 500 || verbose then
          let hMs := (tsH - ts0) / 1000000
          let cMs := (tsT1 - tsH) / 1000000
          IO.println s!"      [shard #{origShIdx}] G={nG} m={nM} r={remG} -> rc={rc} \
(hint={hMs}ms, cec={cMs}ms)"
        if rc == 0 && !hBA.isEmpty then
          rc ← sess.checkCec2 ba .empty workCap
          let tsT2 ← IO.monoNanosNow
          IO.println s!"      [fallback #{origShIdx}] empty -> rc={rc} \
({(tsT2 - tsT1) / 1000000} ms)"
        let ts1 ← IO.monoNanosNow
        return (rc, (ts1 - ts0) / 1000000)) Task.Priority.dedicated
      tasks := tasks.push t
    let mut maxMs := 0
    for idx in [0:tasks.size] do
      let (rc, ms) ← IO.ofExcept tasks[idx]!.get
      if ms > maxMs then maxMs := ms
      if rc != 20 then return (rc, nShards)
    if !verbose && nShards ≥ 80 && (hi == nShards || (hi / batchSize) % 4 == 0) then
      IO.println s!"    [progress] {hi}/{nShards} shards UNSAT (last batch max={maxMs} ms)"
    i := hi
  return (20, nShards)

def Batch2CecSession.checkProbSharded (sess : Batch2CecSession) (prob : CecProb)
    (outsArr : Array (UInt32 × UInt32)) (shardSize : Nat := 4) (maxJobs : Nat := 6)
    (workCap : Nat := cecWorkCapB2) (useFraigHints : Bool := false)
    (fraigMinGates : Nat := 700) (fraigMaxCone : Nat := 220)
    (fraigExactOnly : Bool := false) (goldOrigGates : Nat := 0)
    (lptSort : Bool := false) : IO (UInt64 × Nat) := do
  let nOut := outsArr.size
  if nOut == 0 || shardSize == 0 || nOut ≤ shardSize then
    let gCnt := if goldOrigGates == 0 then prob.orig.nodes.size / 2 else goldOrigGates
    let hBA :=
      if useFraigHints && prob.orig.nodes.size ≥ fraigMinGates then
        match buildFraigHintsB2 sess prob gCnt fraigExactOnly fraigMaxCone with
        | some (ba, _, _) => ba | none => .empty
      else .empty
    let mut rc ← sess.checkCec2 (encodeCecProbBA prob) hBA workCap
    if rc == 0 && !hBA.isEmpty then rc ← sess.checkCec2 (encodeCecProbBA prob) .empty workCap
    return (rc, 1)
  let mut shards : Array (Array Nat) := #[]
  let mut pos := 0
  while pos < nOut do
    let hi := min (pos + shardSize) nOut
    shards := shards.push ((Array.range (hi - pos)).map (pos + ·))
    pos := hi
  sess.checkProbCustomShards prob outsArr shards maxJobs workCap false useFraigHints fraigMinGates
    fraigMaxCone fraigExactOnly goldOrigGates lptSort

private def popcount64 (x : UInt64) : Nat := Id.run do
  let mut v := x; let mut c := 0
  while v != 0 do v := v &&& (v - 1); c := c + 1
  return c

private def evalAigerSeq64 (g : AigerSeq) (piVals latchVals : Array UInt64) :
    Array UInt64 × Array UInt64 := Id.run do
  let nI := g.I; let nL := g.L; let nA := g.ands.size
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

private def buildSimBatches (nI nL : Nat) (piConsts : List (Nat × Bool))
    (numBatches : Nat := 16) : Array (Array UInt64 × Array UInt64) := Id.run do
  let allOnes : UInt64 := 0xffffffffffffffff
  let constMap : Std.HashMap Nat Bool := piConsts.foldl (fun m (k, b) => m.insert k b) {}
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
        let w := if b % 4 == 1 then rng ||| nextRand64 rng
                 else if b % 4 == 2 then rng &&& nextRand64 rng else rng
        pis := pis.push w
    let mut sts : Array UInt64 := Array.mkEmpty nL
    for _ in [0:nL] do
      rng := nextRand64 rng
      let w := if b == 3 then 0 else if b == 7 then allOnes else rng
      sts := sts.push w
    batches := batches.push (pis, sts)
  return batches

private def inferFlopPolaritiesB2 (gGold gImpl : AigerSeq) (perm : Array Nat)
    (piConsts : List (Nat × Bool)) : Array Bool × Nat × Nat := Id.run do
  let nL := gImpl.L
  let batches := buildSimBatches gGold.I gGold.L piConsts 16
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
        let v := gSts.getD (perm.getD i 0) 0
        iSts := iSts.push (if inv[i]! then ~~~v else v)
      let (iNext, iOuts) := evalAigerSeq64 gImpl pis iSts
      for j in [0:gGold.O] do
        if (gOuts.getD j 0) != (iOuts.getD j 0) then poMis := poMis.set! j true
      for i in [0:nL] do
        let gIdx := perm.getD i 0
        let gq := gSts.getD gIdx 0; let gn := gNext.getD gIdx 0; let inx := iNext.getD i 0
        let expected := if inv[i]! then ~~~gn else gn
        if inx != expected then flopMis := flopMis.set! i true
        let chg := gn ^^^ gq; let diffRaw := gn ^^^ inx
        let eqAll := popcount64 (~~~diffRaw)
        agreeAll := agreeAll.set! i (agreeAll[i]! + eqAll)
        disagreeAll := disagreeAll.set! i (disagreeAll[i]! + (64 - eqAll))
        if chg != 0 then
          agreeChg := agreeChg.set! i (agreeChg[i]! + popcount64 (chg &&& (~~~diffRaw)))
          disagreeChg := disagreeChg.set! i (disagreeChg[i]! + popcount64 (chg &&& diffRaw))
    let mut mis := 0
    for m in poMis do if m then mis := mis + 1
    for m in flopMis do if m then mis := mis + 1
    lastMismatches := mis
    if mis == 0 then break
    let mut nextInv := inv; let mut changed := false
    for i in [0:nL] do
      let ac := agreeChg[i]!; let dc := disagreeChg[i]!
      let desired :=
        if ac + dc > 0 then if dc > ac then true else if ac > dc then false else inv[i]!
        else if disagreeAll[i]! > agreeAll[i]! then true
        else if agreeAll[i]! > disagreeAll[i]! then false else inv[i]!
      if desired != inv[i]! then nextInv := nextInv.set! i desired; changed := true
    inv := nextInv
    if !changed then break
  return (inv, inv.foldl (fun c b => if b then c + 1 else c) 0, lastMismatches)

private def findCexHints64B2 (p : CecProb) (rounds : Nat := 32) : Option ByteArray := Id.run do
  let nPi := p.orig.A; let nG := p.orig.nodes.size
  let mut rng : UInt64 := 0x9e3779b97f4a7c15
  for round in [0:rounds] do
    let mut vals : Array UInt64 := Array.replicate (nPi + 1 + nG) 0
    for k in [0:nPi] do
      rng := nextRand64 rng
      let w := if round % 4 == 1 then rng ||| nextRand64 rng
               else if round % 4 == 2 then rng &&& nextRand64 rng else rng
      vals := vals.set! (k + 1) w
    for i in [0:nG] do
      let (la, lb) := p.orig.nodes[i]!
      let va := vals.getD (la >>> 1).toNat 0; let vb := vals.getD (lb >>> 1).toNat 0
      let ea := if (la &&& 1) == 1 then ~~~va else va
      let eb := if (lb &&& 1) == 1 then ~~~vb else vb
      vals := vals.set! (nPi + 1 + i) (ea &&& eb)
    let mut diff : UInt64 := 0
    for (l1, l2) in p.outs do
      let v1 := vals.getD (l1 >>> 1).toNat 0; let v2 := vals.getD (l2 >>> 1).toNat 0
      let e1 := if (l1 &&& 1) == 1 then ~~~v1 else v1
      let e2 := if (l2 &&& 1) == 1 then ~~~v2 else v2
      diff := diff ||| (e1 ^^^ e2)
    if diff != 0 then
      let mut lane : Nat := 0
      for b in [0:64] do if ((diff >>> b.toUInt64) &&& 1) == 1 then lane := b; break
      let nWords := (nPi + 31) / 32
      let mut piWords : Array UInt32 := Array.replicate nWords 0
      for k in [0:nPi] do
        if (((vals.getD (k + 1) 0) >>> lane.toUInt64) &&& 1) == 1 then
          let wi := k / 32
          piWords := piWords.set! wi (piWords[wi]! ||| ((1 : UInt32) <<< (k % 32).toUInt32))
      return some (ByteArray.mk (encodeCecHints [.cexPi piWords]).toArray)
  return none

private def diagnoseMismatchB2 (In State Out : QType) (keepPos : Array Nat)
    (gGold gImpl : AigerSeq) (rm : RMap) (flopRegKeys : Array String) : String := Id.run do
  let inLabels := (flattenLeafBitPathsArr In).map fun (p, b) => fmtBatch2Leaf p b
  let stLabels := (flattenLeafBitPathsArr State).map fun (p, b) => fmtBatch2Leaf p b
  let outAll := (flattenLeafBitPathsArr Out).map fun (p, b) => fmtBatch2Leaf p b
  let outLabels := keepPos.map fun j => outAll.getD j s!"po[{j}]"
  let batches := buildSimBatches gGold.I gGold.L rm.piConsts 32
  for (pis, gSts) in batches do
    let (gNext, gOuts) := evalAigerSeq64 gGold pis gSts
    let mut iSts : Array UInt64 := Array.mkEmpty gImpl.L
    for i in [0:gImpl.L] do
      match rm.entries.getD i .free with
      | .goldBit gIdx inv =>
        let v := gSts.getD gIdx 0
        iSts := iSts.push (if inv then ~~~v else v)
      | _ => iSts := iSts.push 0
    let (iNext, iOuts) := evalAigerSeq64 gImpl pis iSts
    let mut badOuts : Array (Nat × UInt64) := #[]
    for j in [0:gGold.O] do
      let d := (gOuts.getD j 0) ^^^ (iOuts.getD j 0)
      if d != 0 then badOuts := badOuts.push (j, d)
    let mut badFlops : Array (Nat × Nat × Bool × UInt64) := #[]
    for i in [0:gImpl.L] do
      match rm.entries.getD i .free with
      | .goldBit gIdx inv =>
        let exp := if inv then ~~~(gNext.getD gIdx 0) else gNext.getD gIdx 0
        let d := exp ^^^ (iNext.getD i 0)
        if d != 0 then badFlops := badFlops.push (i, gIdx, inv, d)
      | _ => pure ()
    if !badOuts.isEmpty || !badFlops.isEmpty then
      let firstMask := if !badOuts.isEmpty then badOuts[0]!.2 else badFlops[0]!.2.2.2
      let mut lane : Nat := 0
      for b in [0:64] do if ((firstMask >>> b.toUInt64) &&& 1) == 1 then lane := b; break
      let bitOf (w : UInt64) : Bool := ((w >>> lane.toUInt64) &&& 1) == 1
      let mut lines : Array String := #[
        s!"MISMATCH: {badOuts.size} failing PO bit(s), {badFlops.size} failing flop bit(s)"]
      for (j, _) in badOuts.extract 0 (min badOuts.size 12) do
        lines := lines.push s!"  PO[{j}] {outLabels.getD j "?"}: \
gold={bitOf (gOuts.getD j 0)} vs impl={bitOf (iOuts.getD j 0)}"
      for (i, gIdx, inv, _) in badFlops.extract 0 (min badFlops.size 12) do
        let gv := bitOf (gNext.getD gIdx 0)
        let ivLog := (bitOf (iNext.getD i 0)) ^^ inv
        lines := lines.push s!"  FLOP impl[{i}] `{flopRegKeys.getD i "?"}` <-> \
gold[{gIdx}] `{stLabels.getD gIdx "?"}` (inv={inv}): goldNext={gv} vs implNext={ivLog}"
      let mut setPis : Array String := #[]
      for k in [0:gGold.I] do
        if bitOf (pis.getD k 0) then setPis := setPis.push (inLabels.getD k s!"pi[{k}]")
      lines := lines.push s!"  CEX active PIs (=1): {setPis.extract 0 (min setPis.size 24)}"
      return "\n".intercalate lines.toList
  return "No random-simulation mismatch in 2,048 vectors (deeper SAT witness)"

structure Batch2Report where
  moduleName     : String
  quartzName     : String
  flopCount      : Nat
  invFlopCount   : Nat
  mappedPoCount  : Nat
  ignoredPoCount : Nat
  piConstCount   : Nat
  domains        : Array (String × String)
  goldAigNodes   : Nat
  implAigNodes   : Nat
  miterGates     : Nat
  miterOuts      : Nat
  cecRc          : UInt64
  elapsedMs      : Nat
  deriving Repr, Inhabited

/-- Build a `BlackboxCellSpec` directly from a parsed `NetlistModule`'s port declarations. -/
private def mkBlackboxSpecFromMod (m : NetlistModule) : Except String BlackboxCellSpec := do
  let dt := buildDeclTable m
  let mut bports : Array BlackboxPortSpec := Array.mkEmpty m.ports.length
  for p in m.ports do
    let some d := dt.get? p
      | .error s!"mkBlackboxSpecFromMod: port `{p}` missing decl in `{m.name}`"
    let dir ← match d.dir with
      | some dir => .ok dir
      | none => .error s!"mkBlackboxSpecFromMod: port `{p}` has no dir in `{m.name}`"
    bports := bports.push { name := p, dir := dir, width := d.width }
  .ok { ports := bports.toList }

/-- Lower a named BIO submodule while cutting any child modules listed in `cutModNames` into
blackbox boundaries (`bb_in__<inst>__<pin>` POs, `bb_out__<inst>__<pin>` PIs). -/
def lowerBioSubmoduleWithCuts (rawDesign : VerilogDesign) (classified : Array NetModule)
    (modName : String) (cfg : SubmoduleHarnessCfg) (cutModNames : List String) :
    Except String LoweredBioModule := do
  if cutModNames.isEmpty then
    return ← lowerBioSubmoduleFromDesign rawDesign classified modName cfg
  let some rawMod := rawDesign.findModule? modName
    | .error s!"lowerBioSubmoduleWithCuts: module `{modName}` not found"
  let mut cutMap : Std.HashMap String CellKind := {}
  for cm in cutModNames do
    let some rawCut := rawDesign.findModule? cm
      | .error s!"lowerBioSubmoduleWithCuts: cut child `{cm}` not found"
    let bbSpec ← mkBlackboxSpecFromMod rawCut
    cutMap := cutMap.insert cm (.blackbox bbSpec)
  let customLib : CellLib :=
    { lookup := fun nm => (cutMap.get? nm).orElse fun _ => bioCellLib.lookup nm }
  let mut rewClassified : Array NetModule := Array.mkEmpty classified.size
  for nm in classified do
    if cutMap.contains nm.raw.name then continue
    let mut leaves : Array CellInst := #[]
    let mut subs : Array CellInst := #[]
    let mut cls : Array HierInst := #[]
    for hi in nm.classifiedInsts do
      match hi with
      | .leaf inst k =>
        leaves := leaves.push inst; cls := cls.push (.leaf inst k)
      | .submod inst =>
        match cutMap.get? inst.cellType with
        | some k => leaves := leaves.push inst; cls := cls.push (.leaf inst k)
        | none   => subs := subs.push inst; cls := cls.push (.submod inst)
    rewClassified := rewClassified.push
      { raw := nm.raw, leafInsts := leaves.toList, subInsts := subs.toList
      , classifiedInsts := cls.toList }
  let harnessName := s!"H_{sanitizeIdent modName}"
  let harnessVerilog ← buildModuleHarness rawMod harnessName cfg
  let designH ← appendHarnessToDesign rewClassified customLib harnessVerilog
  let (flatMod, flatLib) ← Hier.flattenDesign designH harnessName customLib {}
  let (cutMod, cutPorts) ← cutBlackboxes flatMod flatLib
  let (nlBase, report) ←
    if cfg.multiClock then elaborateModuleMultiClock cutMod flatLib false
    else elaborateModule cutMod flatLib
  let domains := nlBase.clockDomains
  let nlFinal := if cfg.multiClock then SeqBridge.ticksToEnables nlBase domains else nlBase
  if !SiliconAlign.fastCheckElabWf nlFinal then
    .error s!"lowerBioSubmoduleWithCuts: fastCheckElabWf failed on `{modName}`"
  if !checkAllNetsDrivenFast nlFinal then
    .error s!"lowerBioSubmoduleWithCuts: checkAllNetsDrivenFast failed on `{modName}`"
  let (aig, nextLits, outLits) ← lowerElabToAigFast nlFinal
  let lc : LoweredCircuit :=
    { elabNet := nlFinal, trace := report, aig := aig
    , nextLits := nextLits, outLits := outLits }
  let aigerSeq ← lc.toAigerSeq
  let (piKeys, poKeys) := collectPortBitKeysMsb cutMod
  let aigerPiKeys :=
    if cfg.multiClock then
      (Array.ofFn (n := domains.size) fun d => (s!"__tick_{d.val}", 0)) ++ piKeys
    else piKeys
  let regKeys := reportRegKeys report
  .ok
    { moduleName := modName, harnessName := harnessName, multiClock := cfg.multiClock
    , flatMod := flatMod, cutMod := cutMod, cutPorts := cutPorts
    , elabBase := nlBase, elabNet := nlFinal, report := report, domains := domains
    , aig := aig, nextLits := nextLits, outLits := outLits, aigerSeq := aigerSeq
    , piBitKeysMsb := piKeys, aigerPiBitKeysMsb := aigerPiKeys
    , poBitKeysMsb := poKeys, flopRegKeys := regKeys }

/-- Evaluate a constant Verilog literal expression (MSB-first `.const` / `.concat`) into its
MSB-first bit list, returning `none` if any non-constant net is referenced. -/
private partial def evalConstExprMsb? : Expr → Option (List Bool)
  | .const bs => some bs
  | .concat es => do
    let parts ← es.mapM evalConstExprMsb?
    some parts.flatten
  | _ => none

/-- Scan all parent instantiations of `modName` in `rawDesign`, extract each constant `.sfrpaddr`
(`12`-bit `Nat`) and constant-zero `.sfrsr` status, and fail closed if no instantiation exists or
if multiple instantiations disagree. -/
private def findApbSfr2ParentInfo (rawDesign : VerilogDesign) (modName : String) :
    Except String (Nat × Bool) := do
  let mut found? : Option (Nat × Bool × String) := none
  for pm in rawDesign.modules do
    for inst in pm.insts do
      if inst.cellType == modName then
        let some paExpr := (inst.conns.find? (·.port == "sfrpaddr")).bind (·.expr)
          | .error s!"findApbSfr2ParentInfo: `{modName}` missing `.sfrpaddr` in `{pm.name}`"
        let some paBits := evalConstExprMsb? paExpr
          | .error s!"findApbSfr2ParentInfo: non-const `.sfrpaddr` on `{modName}` in `{pm.name}`"
        let paVal := paBits.foldl (fun acc b => acc * 2 + (if b then 1 else 0)) 0
        let srZero := match (inst.conns.find? (·.port == "sfrsr")).bind (·.expr) with
          | some srExpr => match evalConstExprMsb? srExpr with
            | some bits => bits.all (· == false)
            | none => false
          | none => false
        match found? with
        | none => found? := some (paVal, srZero, pm.name)
        | some (prevPa, prevSr, prevPm) =>
          if prevPa != paVal || prevSr != srZero then
            .error s!"findApbSfr2ParentInfo: `{modName}` disagrees between `{prevPm}` \
({prevPa}, {prevSr}) and `{pm.name}` ({paVal}, {srZero})"
  match found? with
  | some (paVal, srZero, _) => .ok (paVal, srZero)
  | none => .error s!"findApbSfr2ParentInfo: no parent instantiation found for `{modName}`"

private partial def collectExprBitsB2 (dt : NetDeclTable) (e : Expr)
    (acc : Std.HashSet (String × Nat)) : Std.HashSet (String × Nat) :=
  match e with
  | .const _ => acc
  | .bitSelect nm idx => acc.insert (nm, idx)
  | .ident nm =>
    match dt.get? nm with
    | some d => d.indices.foldl (fun s b => s.insert (nm, b)) acc
    | none => acc.insert (nm, 0)
  | .partSelect nm msb lsb =>
    let lo := min msb lsb; let hi := max msb lsb
    (List.range (hi - lo + 1)).foldl (fun s k => s.insert (nm, lo + k)) acc
  | .concat es => es.foldl (fun s sub => collectExprBitsB2 dt sub s) acc

/-- Compute the set of `(portName, bitIdx)` output bits genuinely driven inside raw `NetlistModule`
`m` (prior to `tieUndrivenBioModOutputs`). -/
private def drivenOutBitsOfRawMod (rawDesign : VerilogDesign) (m : NetlistModule) :
    Std.HashSet (String × Nat) := Id.run do
  let mut outPinsByCell : Std.HashMap String (List String) := {}
  for (nm, k) in bioPrimitiveEntries do
    let pins := match k with
      | .comb c => c.outputs.map Prod.fst
      | .dff d => d.lanes.foldl (fun ps ln =>
          match ln.qnPin with | some qn => ln.qPin :: qn :: ps | none => ln.qPin :: ps) []
      | .icg g => [g.gclkPin]
      | .latch l => match l.qnPin with | some qn => [l.qPin, qn] | none => [l.qPin]
      | .blackbox bb => bb.ports.filter (fun p => p.dir == .output) |>.map (·.name)
    outPinsByCell := outPinsByCell.insert nm pins
  let mut outPortsByMod : Std.HashMap String (Std.HashSet String) := {}
  for dm in rawDesign.modules ++ bioCompositeWrapperModules do
    let dtm := buildDeclTable dm
    let mut s : Std.HashSet String := {}
    for p in dm.ports do
      if (dtm.get? p).bind (·.dir) == some .output then s := s.insert p
    outPortsByMod := outPortsByMod.insert dm.name s
  let dt := buildDeclTable m
  let mut driven : Std.HashSet (String × Nat) := {}
  for a in m.assigns do
    driven := collectExprBitsB2 dt a.lhs driven
  for inst in m.insts do
    match outPinsByCell.get? inst.cellType with
    | some pins =>
      for cn in inst.conns do
        if pins.contains cn.port then
          if let some e := cn.expr then driven := collectExprBitsB2 dt e driven
    | none =>
      let subOuts := outPortsByMod.getD inst.cellType {}
      for cn in inst.conns do
        if subOuts.contains cn.port then
          if let some e := cn.expr then driven := collectExprBitsB2 dt e driven
  return driven

def checkBatch2Module {In State Out : QType}
    (sess : Batch2CecSession)
    (rawDesign : VerilogDesign) (classified : Array NetModule)
    (modName : String) (harnessCfg : SubmoduleHarnessCfg)
    (qMod : QSeqModule In State Out) (spec : Batch2AlignSpec)
    (expectSat : Bool := false) (workCap : Nat := cecWorkCapB2)
    (shardSize : Nat := 4) (maxJobs : Nat := 6)
    (poShardGroup? : Option (List String → Nat → Nat) := none)
    (useFraigHints : Bool := false)
    (cutModNames : List String := []) : IO Batch2Report := do
  let t0 ← IO.monoNanosNow
  let low ← IO.ofExcept <|
    lowerBioSubmoduleWithCuts rawDesign classified modName harnessCfg cutModNames
  let regKeys := disambiguateReportRegKeysWithTriple low.report
  let some gGoldRaw := fastCompileQSeqToAigSeq qMod
    | throw <| IO.userError s!"[{modName}] fastCompileQSeqToAigSeq failed for `{qMod.name}`"
  let al ← IO.ofExcept <| alignBatch2Module In State Out spec low.elabBase low.domains
    low.multiClock low.piBitKeysMsb low.poBitKeysMsb regKeys
  let numTicks := if low.multiClock then low.domains.size else 0
  let gImplFull ← IO.ofExcept <| remapImplAigerToGoldIo low.aigerSeq gGoldRaw.I gGoldRaw.O
    al.implPiToGoldPi al.goldPoToImplPo low.piBitKeysMsb numTicks
  let gGold :=
    if al.keepPoIdxs.size == gGoldRaw.O then gGoldRaw
    else projectAigerSeqOuts gGoldRaw al.keepPoIdxs
  let gImpl :=
    if al.keepPoIdxs.size == gImplFull.O then gImplFull
    else projectAigerSeqOuts gImplFull al.keepPoIdxs
  let (invArr, invCnt, simMis) := inferFlopPolaritiesB2 gGold gImpl al.flopPerm al.goldPiConsts
  let entries := Array.ofFn (n := al.flopPerm.size) fun i =>
    RMapEntry.goldBit al.flopPerm[i.val]! invArr[i.val]!
  let rm : RMap := { entries := entries, piConsts := al.goldPiConsts }
  let _ ← IO.ofExcept <| verifyBijectivePermRMap rm al.flopPerm.size true
  let (prob, outsArr, _) ← IO.ofExcept <| NativeWitnessEmit.fastBuildStepMiterProb gGold gImpl rm
  if !expectSat && simMis > 0 then
    let diag := diagnoseMismatchB2 In State Out al.keepPoIdxs gGold gImpl rm regKeys
    throw <| IO.userError s!"[{modName}] simulation pre-check mismatch:\n{diag}"
  let rc ←
    if expectSat then
      let hintsBA := (findCexHints64B2 prob).getD .empty
      sess.checkCec2 (encodeCecProbBA prob) hintsBA workCap
    else
      match poShardGroup? with
      | some grpFn =>
        let outAll := flattenLeafBitPathsArr Out
        let mut buckets : Std.HashMap Nat (Array Nat) := {}
        for j in [0:al.keepPoIdxs.size] do
          let (p, b) := outAll.getD al.keepPoIdxs[j]! ([], 0)
          let g := grpFn p b
          buckets := buckets.insert g ((buckets.getD g #[]).push j)
        for k in [al.keepPoIdxs.size:outsArr.size] do
          buckets := buckets.insert 999999 ((buckets.getD 999999 #[]).push k)
        let keys := (buckets.toList.map Prod.fst).toArray.qsort (· < ·)
        let shards := keys.map fun k => buckets.getD k #[]
        let (rcS, _) ← sess.checkProbCustomShards prob outsArr shards maxJobs workCap true
          useFraigHints 0 1100 false gGold.A false
        pure rcS
      | none =>
        let (rcS, _) ← sess.checkProbSharded prob outsArr shardSize maxJobs workCap
          useFraigHints 350 1100 false gGold.A useFraigHints
        pure rcS
  let t1 ← IO.monoNanosNow
  let wantRc : UInt64 := if expectSat then 10 else 20
  if rc != wantRc then
    let diag := diagnoseMismatchB2 In State Out al.keepPoIdxs gGold gImpl rm regKeys
    throw <| IO.userError
      s!"[{modName}] cec_check_bytes returned rc={rc} (expected {wantRc})!\n{diag}"
  let domDesc := (resolveBatch2DomainLabels low.elabBase low.piBitKeysMsb low.domains).map
    fun (c, p) => (c, p.describe)
  return
    { moduleName := modName
    , quartzName := qMod.name
    , flopCount := low.flopCount
    , invFlopCount := invCnt
    , mappedPoCount := al.keepPoIdxs.size
    , ignoredPoCount := gGoldRaw.O - al.keepPoIdxs.size
    , piConstCount := al.goldPiConsts.length
    , domains := domDesc
    , goldAigNodes := gGold.A
    , implAigNodes := gImpl.A
    , miterGates := prob.orig.nodes.size
    , miterOuts := prob.outs.length
    , cecRc := rc
    , elapsedMs := (t1 - t0) / 1000000 }

private def printRep (tag : String) (r : Batch2Report) : IO Unit := do
  let verdict := if r.cecRc == 20 then "PASS (UNSAT rc=20)"
    else if r.cecRc == 10 then "PASS (MUTANT SAT rc=10)"
    else s!"RC={r.cecRc}"
  IO.println (s!"  [{tag}] {r.moduleName} vs {r.quartzName}: {verdict} | " ++
    s!"FF={r.flopCount} (inv={r.invFlopCount}), PO={r.mappedPoCount} (ign={r.ignoredPoCount}), " ++
    s!"piConst={r.piConstCount}, doms={r.domains}, " ++
    s!"AIG(g={r.goldAigNodes},i={r.implAigNodes}), " ++
    s!"miter(G={r.miterGates},O={r.miterOuts}), {r.elapsedMs} ms")

private def wantGroup (only? : Option String) (grp : String) : Bool :=
  match only? with | none => true | some s => s == grp || s == "all"

private def parseOnlyArg : List String → Option String
  | "--only" :: grp :: _ => some grp
  | _ :: rest => parseOnlyArg rest
  | [] => none

def main (args : List String) : IO UInt32 := do
  let skipSha := args.contains "--no-sha"
  let only? := parseOnlyArg args
  -- CI-safe synthetic fail-closed alignment negative controls (zero external netlist required)
  if only? == some "neg_test" then
    let elab0 : ElabNetlist :=
      { numNets := 4, piIds := #[1, 2], poSigs := #[.net 3], flops := #[], drivers := [] }
    let piOk : Array (String × Nat) := #[("clk", 0), ("reset_n", 0)]
    let poOk : Array (String × Nat) := #[("q", 0)]
    let spec0 : Batch2AlignSpec :=
      { label := "neg_test", clockPorts := ["clk"]
      , flopMap := fun rk => .error s!"unexpected flop {rk}" }
    let tyIn : QType := .struct "NegIn" [("reset_n", .bool)]
    let tySt : QType := .bits 0
    let tyOut : QType := .struct "NegOut" [("q", .bool)]
    let _ ← IO.ofExcept <| alignBatch2Module tyIn tySt tyOut spec0 elab0 #[] false piOk poOk #[]
    match alignBatch2Module tyIn tySt tyOut spec0 elab0 #[] false piOk (poOk.push ("q", 0)) #[] with
    | .error _ => pure ()
    | .ok _ => throw <| IO.userError "neg_test: expected duplicate Impl PO error"
    match alignBatch2Module tyIn tySt tyOut spec0 elab0 #[] false piOk
        (poOk.push ("rogue_out", 0)) #[] with
    | .error _ => pure ()
    | .ok _ => throw <| IO.userError "neg_test: expected unmapped Impl PO error"
    match alignBatch2Module tyIn tySt tyOut spec0 elab0 #[] false
        (piOk.push ("rogue_in", 0)) poOk #[] with
    | .error _ => pure ()
    | .ok _ => throw <| IO.userError "neg_test: expected unmapped non-clock Impl PI error"
    IO.println "[neg_test] PASS: alignBatch2Module rejects duplicate PO, unmapped PO, unmapped PI."
    return 0
  let tStart ← IO.monoNanosNow
  let sess ← Batch2CecSession.load
  let tJit ← IO.monoNanosNow
  IO.println s!"[W2-B2] Loaded 520-fn cecPlanLinkedMod in {(tJit - tStart) / 1000000} ms"
  let rawDesign ← loadAndParseBioNetlist (!skipSha)
  let (classified, _, _) ← IO.ofExcept (classifyBioDesign rawDesign true)
  let tParse ← IO.monoNanosNow
  IO.println s!"[W2-B2] Parsed {rawDesign.modules.length} modules & classified {classified.size} \
in {(tParse - tJit) / 1000000} ms"
  let mut passed := 0
  let mut totalFfs := 0
  -- Priority 1: S8 Primitives (200 FF across 31 netlist modules)
  if wantGroup only? "s8" then
    IO.println "\n[S8 Primitives] scc_ff x3 (88 FF) + cdc_level_to_pulse x28 (112 FF):"
    let r24 ← checkBatch2Module sess rawDesign classified "scc_ff_RESET0_WIDTH24"
      { tieDftZero := true, dropScanOuts := true, autoAliasCtsTo? := some "clk"
      , multiClock := false, rebuildIcg := false }
      qSccFf24 (sccFfAlignSpec "scc_ff_RESET0_WIDTH24" 24)
    printRep "OK" r24; passed := passed + 1; totalFfs := totalFfs + r24.flopCount
    for nm in ["scc_ff_RESET0_WIDTH320", "scc_ff_RESET0_WIDTH321"] do
      let r ← checkBatch2Module sess rawDesign classified nm
        { tieDftZero := true, dropScanOuts := true, autoAliasCtsTo? := some "clk"
        , multiClock := false, rebuildIcg := false }
        qSccFf32 (sccFfAlignSpec nm 32)
      printRep "OK" r; passed := passed + 1; totalFfs := totalFfs + r.flopCount
    let mut cdcMs := 0
    for idx in [0:28] do
      let nm := s!"cdc_level_to_pulse{idx}"
      let r ← checkBatch2Module sess rawDesign classified nm
        { tieDftZero := true, dropScanOuts := true, autoAliasCtsTo? := some "clk_faster"
        , multiClock := true, rebuildIcg := false }
        qCdcLevelToPulse (cdcL2pAlignSpec idx)
      cdcMs := cdcMs + r.elapsedMs
      if idx == 0 || idx == 27 then printRep "OK" r
      passed := passed + 1; totalFfs := totalFfs + r.flopCount
    IO.println s!"  [OK] cdc_level_to_pulse0..27: ALL 28/28 PASS (UNSAT rc=20, 112 FF, {cdcMs} ms)"
  -- Priority 2: S6b AXI-Lite Host Side (2 filters 0 FF + 2x330 FF CDC)
  if wantGroup only? "s6b" || wantGroup only? "s6b_filter" || wantGroup only? "s6b_cdc" ||
     only? == some "r102_smoke" then
    IO.println "\n[S6b AXI-Lite Host] axil_filter x2 (0 FF) + axil_cdc_{wr,rd,top} x2 (660 FF):"
    if wantGroup only? "s6b" || wantGroup only? "s6b_filter" then
      let qFiltSeq := combToSeqMod qAxilFilter
      let filtGroup : List String → Nat → Nat := fun p _ =>
        if p == ["m", "aw", "addr"] then 0
        else if p == ["m", "ar", "addr"] then 1
        else 2
      let rMemF ← checkBatch2Module sess rawDesign classified "axil_filter_RANGES41"
        { tieDftZero := true, dropScanOuts := true, multiClock := false, rebuildIcg := false }
        qFiltSeq (axilFilterAlignSpec "axil_filter_RANGES41" false)
        (workCap := 0x400000) (poShardGroup? := some filtGroup) (useFraigHints := true)
      printRep "OK" rMemF; passed := passed + 1
      let rPeriF ← checkBatch2Module sess rawDesign classified "axil_filter_RANGES40"
        { tieDftZero := true, dropScanOuts := true, multiClock := false, rebuildIcg := false }
        qFiltSeq (axilFilterAlignSpec "axil_filter_RANGES40" true)
        (workCap := 0x400000) (poShardGroup? := some filtGroup) (useFraigHints := true)
      printRep "OK" rPeriF; passed := passed + 1
    if wantGroup only? "s6b" || wantGroup only? "s6b_cdc" || only? == some "r102_smoke" then
      let rdAliases0 :=
        [ ("clock_opt_cts_func1_ZCTSNET_0", "m_clk")
        , ("clock_opt_cts_func1_ZCTSNET_1", "m_clk")
        , ("clock_opt_cts_func1_ZCTSNET_2", "s_clk")
        , ("clock_opt_cts_func1_ZCTSNET_3", "s_clk")
        , ("clock_opt_cts_func1_ZCTSNET_4", "s_clk") ]
      let rdAliases1 :=
        [ ("clock_opt_cts_func1_ZCTSNET_0", "m_clk")
        , ("clock_opt_cts_func1_ZCTSNET_1", "m_clk")
        , ("clock_opt_cts_func1_ZCTSNET_2", "s_clk")
        , ("clock_opt_cts_func1_ZCTSNET_3", "s_clk")
        , ("clock_opt_cts_func1_ZCTSNET_4", "s_clk")
        , ("clock_opt_cts_func1_ctosc_gls_14", "m_clk") ]
      let wrAliases0 :=
        [ ("clock_opt_cts_func1_ZCTSNET_0", "m_clk")
        , ("clock_opt_cts_func1_ZCTSNET_1", "s_clk")
        , ("clock_opt_cts_func1_ZCTSNET_2", "s_clk")
        , ("clock_opt_cts_func1_ctosc_gls_61", "s_clk")
        , ("clock_opt_cts_func1_ctosc_gls_62", "m_clk") ]
      let wrAliases1 :=
        [ ("clock_opt_cts_func1_ZCTSNET_0", "m_clk")
        , ("clock_opt_cts_func1_ZCTSNET_1", "m_clk")
        , ("clock_opt_cts_func1_ZCTSNET_2", "m_clk")
        , ("clock_opt_cts_func1_ZCTSNET_3", "s_clk")
        , ("clock_opt_cts_func1_ctosc_gls_61", "s_clk") ]
      let cdcAliases0 :=
        [ ("clock_opt_cts_func1_ZCTSNET_0", "m_clk")
        , ("clock_opt_cts_func1_ZCTSNET_1", "m_clk")
        , ("clock_opt_cts_func1_ZCTSNET_2", "s_clk")
        , ("clock_opt_cts_func1_ZCTSNET_3", "s_clk")
        , ("clock_opt_cts_func1_ZCTSNET_4", "s_clk")
        , ("clock_opt_cts_func1_ctosc_gls_61", "s_clk")
        , ("clock_opt_cts_func1_ctosc_gls_62", "m_clk") ]
      let cdcAliases1 :=
        [ ("clock_opt_cts_func1_ZCTSNET_0", "m_clk")
        , ("clock_opt_cts_func1_ZCTSNET_1", "m_clk")
        , ("clock_opt_cts_func1_ZCTSNET_2", "m_clk")
        , ("clock_opt_cts_func1_ZCTSNET_3", "m_clk")
        , ("clock_opt_cts_func1_ZCTSNET_4", "s_clk")
        , ("clock_opt_cts_func1_ZCTSNET_5", "s_clk")
        , ("clock_opt_cts_func1_ZCTSNET_6", "s_clk")
        , ("clock_opt_cts_func1_ctosc_gls_14", "m_clk")
        , ("clock_opt_cts_func1_ctosc_gls_61", "s_clk") ]
      if only? == some "r102_smoke" then
        let rCdc0 ← checkBatch2Module sess rawDesign classified
          "axil_cdc_DATA_WIDTH32_ADDR_WIDTH320"
          { tieDftZero := true, dropScanOuts := true, portAliases := cdcAliases0
          , multiClock := true, rebuildIcg := false }
          qAxilCdc (axilCdcAlignSpec 0)
        printRep "OK" rCdc0; passed := passed + 1; totalFfs := totalFfs + rCdc0.flopCount
      else
        for (idx, al) in [(0, rdAliases0), (1, rdAliases1)] do
          let nm := s!"axil_cdc_rd_DATA_WIDTH32_ADDR_WIDTH32_STRB_WIDTH4{idx}"
          let r ← checkBatch2Module sess rawDesign classified nm
            { tieDftZero := true, dropScanOuts := true, portAliases := al
            , multiClock := true, rebuildIcg := false }
            qAxilCdcRd (axilCdcRdAlignSpec idx)
          printRep "OK" r; passed := passed + 1; totalFfs := totalFfs + r.flopCount
        for (idx, al) in [(0, wrAliases0), (1, wrAliases1)] do
          let nm := s!"axil_cdc_wr_DATA_WIDTH32_ADDR_WIDTH32_STRB_WIDTH4{idx}"
          let r ← checkBatch2Module sess rawDesign classified nm
            { tieDftZero := true, dropScanOuts := true, portAliases := al
            , multiClock := true, rebuildIcg := false }
            qAxilCdcWr (axilCdcWrAlignSpec idx)
          printRep "OK" r; passed := passed + 1; totalFfs := totalFfs + r.flopCount
        for (idx, al) in [(0, cdcAliases0), (1, cdcAliases1)] do
          let nm := s!"axil_cdc_DATA_WIDTH32_ADDR_WIDTH32{idx}"
          let r ← checkBatch2Module sess rawDesign classified nm
            { tieDftZero := true, dropScanOuts := true, portAliases := al
            , multiClock := true, rebuildIcg := false }
            qAxilCdc (axilCdcAlignSpec idx)
          printRep "OK" r; passed := passed + 1
  -- Priority 3: S6a AXI-Lite Core Side (624 FF: prv_axil + axil_demux + leaves)
  if wantGroup only? "s6a" then
    IO.println "\n[S6a AXI-Lite Core] prv_axil (5 FF) + axil_demux leaves & full crossbar (619 FF):"
    let rAdp ← checkBatch2Module sess rawDesign classified
      "picorv32_axi_adapter_PIPELINE_AXI_MEM_READY1"
      { tieDftZero := true, dropScanOuts := true, multiClock := false, rebuildIcg := false }
      qPicoAxilAdapter picoAxilAdapterAlignSpec
    printRep "OK" rAdp; passed := passed + 1; totalFfs := totalFfs + rAdp.flopCount
    for idx in [0:4] do
      let nm :=
        "arbiter_PORTS1_ARB_TYPE_ROUND_ROBIN1_ARB_BLOCK1_" ++
        s!"ARB_BLOCK_ACK1_ARB_LSB_HIGH_PRIORITY1{idx}"
      let r ← checkBatch2Module sess rawDesign classified nm
        { tieDftZero := true, dropScanOuts := true, multiClock := false, rebuildIcg := false }
        qArbiter1 (arbiter1AlignSpec idx)
      printRep "OK" r; passed := passed + 1
    let rAddrRd ← checkBatch2Module sess rawDesign classified
      "axil_crossbar_addr_0_1_2_32_1_6000000040000000_0000001d0000001d_3_0_0"
      { tieDftZero := true, dropScanOuts := true, multiClock := false, rebuildIcg := false }
      qCrossbarAddrRd (crossbarAddrAlignSpec 0)
    printRep "OK" rAddrRd; passed := passed + 1
    let rAddrWr ← checkBatch2Module sess rawDesign classified
      "axil_crossbar_addr_0_1_2_32_1_6000000040000000_0000001d0000001d_3_0_1"
      { tieDftZero := true, dropScanOuts := true, multiClock := false, rebuildIcg := false }
      qCrossbarAddrWr (crossbarAddrAlignSpec 1)
    printRep "OK" rAddrWr; passed := passed + 1
    let rRegRdS ← checkBatch2Module sess rawDesign classified "axil_register_rd_32_32_4_0_2"
      { tieDftZero := true, dropScanOuts := true, autoAliasCtsTo? := some "clk"
      , multiClock := false, rebuildIcg := false }
      qAxilRegRdS (axilRegRdAlignSpec "axil_register_rd_32_32_4_0_2" true)
    printRep "OK" rRegRdS; passed := passed + 1
    let rEcoMut ← checkBatch2Module sess rawDesign classified "axil_register_rd_32_32_4_0_2"
      { tieDftZero := true, dropScanOuts := true, autoAliasCtsTo? := some "clk"
      , multiClock := false, rebuildIcg := false }
      qAxilRegRdSClean (axilRegRdAlignSpec "axil_register_rd_32_32_4_0_2_clean" true)
      (expectSat := true)
    printRep "ECO13" rEcoMut
    for nm in ["axil_register_rd_32_32_4_1_00", "axil_register_rd_32_32_4_1_01"] do
      let r ← checkBatch2Module sess rawDesign classified nm
        { tieDftZero := true, dropScanOuts := true, autoAliasCtsTo? := some "clk"
        , multiClock := false, rebuildIcg := false }
        qAxilRegRdM (axilRegRdAlignSpec nm false)
      printRep "OK" r; passed := passed + 1
    let rRegWrS ← checkBatch2Module sess rawDesign classified "axil_register_wr_32_32_4_0_0_1"
      { tieDftZero := true, dropScanOuts := true, autoAliasCtsTo? := some "clk"
      , multiClock := false, rebuildIcg := false }
      qAxilRegWrS (axilRegWrAlignSpec "axil_register_wr_32_32_4_0_0_1" false)
    printRep "OK" rRegWrS; passed := passed + 1
    for nm in ["axil_register_wr_32_32_4_1_2_00", "axil_register_wr_32_32_4_1_2_01"] do
      let r ← checkBatch2Module sess rawDesign classified nm
        { tieDftZero := true, dropScanOuts := true, autoAliasCtsTo? := some "clk"
        , multiClock := false, rebuildIcg := false }
        qAxilRegWrM (axilRegWrAlignSpec nm true)
      printRep "OK" r; passed := passed + 1
    let rXbarRd ← checkBatch2Module sess rawDesign classified
      ("axil_crossbar_rd_1_2_32_32_4_00000010_1_6000000040000000_" ++
       "0000001d0000001d_3_0000001000000010_0_0_2")
      { tieDftZero := true, dropScanOuts := true, autoAliasCtsTo? := some "clk"
      , multiClock := false, rebuildIcg := false }
      qCrossbarRd crossbarRdAlignSpec
    printRep "OK" rXbarRd; passed := passed + 1; totalFfs := totalFfs + rXbarRd.flopCount
    let rXbarWr ← checkBatch2Module sess rawDesign classified
      ("axil_crossbar_wr_1_2_32_32_4_00000010_1_6000000040000000_" ++
       "0000001d0000001d_3_0000001000000010_0_0_0_1")
      { tieDftZero := true, dropScanOuts := true, autoAliasCtsTo? := some "clk"
      , multiClock := false, rebuildIcg := false }
      qCrossbarWr crossbarWrAlignSpec
    printRep "OK" rXbarWr; passed := passed + 1; totalFfs := totalFfs + rXbarWr.flopCount
    let rXbarFull ← checkBatch2Module sess rawDesign classified
      "axil_crossbar_1_2_6000000040000000_0000001d0000001d"
      { tieDftZero := true, dropScanOuts := true, autoAliasCtsTo? := some "clk"
      , multiClock := false, rebuildIcg := false }
      qCrossbar crossbarFullAlignSpec
    printRep "OK" rXbarFull; passed := passed + 1
  -- Priority 4: S5 APB SFR (`apb_sfr2`, all 74/74 instances = 2,242 FF)
  if wantGroup only? "s5" then
    IO.println ("\n[S5 APB SFR] All 74/74 apb_sfr2_* instances " ++
      "(2,242 FF across 11 parameter shapes):")
    let sfrMods := (rawDesign.modules.filter fun m => m.name.startsWith "apb_sfr2_").toArray.qsort
      (fun a b => a.name < b.name)
    let mut sfrPassed := 0
    let mut sfrFfs := 0
    let mut sfrMs := 0
    let mut seenShape : Std.HashSet (Nat × Nat × Nat × Nat) := {}
    for rawMod in sfrMods do
      let some params := parseApbSfr2ModName? rawMod.name
        | throw <| IO.userError s!"[S5] failed to parse apb_sfr2 name `{rawMod.name}`"
      let (paddrConst, tieSrZero) ← IO.ofExcept <| findApbSfr2ParentInfo rawDesign rawMod.name
      let driven := drivenOutBitsOfRawMod rawDesign rawMod
      let spec := apbSfr2AlignSpec rawMod.name params.dw params.sfrcnt paddrConst tieSrZero
        (fun p b => driven.contains (p, b))
      let cfg : SubmoduleHarnessCfg :=
        { tieDftZero := true, dropScanOuts := true, multiClock := false, rebuildIcg := false }
      let rep ←
        if params.sfrcnt == 1 then
          checkBatch2Module sess rawDesign classified rawMod.name cfg
            (qApbSfr2Word params.dw params.iv params.rmask params.srmask) spec
            (shardSize := 4)
        else
          checkBatch2Module sess rawDesign classified rawMod.name cfg
            (qApbSfr2Multi params.dw params.iv params.rmask params.srmask params.sfrcnt) spec
            (shardSize := 4)
      sfrPassed := sfrPassed + 1
      sfrFfs := sfrFfs + rep.flopCount
      sfrMs := sfrMs + rep.elapsedMs
      passed := passed + 1; totalFfs := totalFfs + rep.flopCount
      let shapeKey := (params.dw, params.sfrcnt, params.rmask, params.srmask)
      if !seenShape.contains shapeKey then
        seenShape := seenShape.insert shapeKey
        printRep "OK" rep
    IO.println (s!"  [OK] apb_sfr2_*: ALL {sfrPassed}/{sfrMods.size} PASS " ++
      s!"(UNSAT rc=20, {sfrFfs} FF, {seenShape.size} distinct shapes, {sfrMs} ms)")
  -- Priority 5: S4 PicoRV32 Core Shells (`mach_0..3__core`, 4 x 525 local FF, cutting verified
  -- `cpuregs` (`picorv32_regs_bio0..3`, Batch 1) + `genblk1_pcpi_mul`)
  if wantGroup only? "s4" || only? == some "s4_0" || only? == some "s4_1" ||
     only? == some "s4_2" || only? == some "s4_3" then
    let copies :=
      if only? == some "s4_0" then [3]
      else if only? == some "s4_1" then [2]
      else if only? == some "s4_2" then [1]
      else if only? == some "s4_3" then [0]
      else [3, 2, 1, 0]
    IO.println ("\n[S4 PicoRV32] Core shells mach_0..3__core " ++
      "(4 x 525 local FF, cutting verified cpuregs + genblk1_pcpi_mul):")
    for idx in copies do
      let nm := picoRv32ModName idx
      let regsCut := s!"picorv32_regs_bio{idx}"
      let mulCut := s!"picorv32_pcpi_fast_mul{idx}"
      let r ← checkBatch2Module sess rawDesign classified nm
        { tieDftZero := true, dropScanOuts := true, multiClock := false, rebuildIcg := false }
        qPicoRv32Shell (picoRv32ShellAlignSpec idx)
        (workCap := 0x400000) (shardSize := 4) (maxJobs := 12)
        (useFraigHints := true) (cutModNames := [regsCut, mulCut])
      printRep "OK" r; passed := passed + 1; totalFfs := totalFfs + r.flopCount
  -- Fast alignment-only audit across all 133 Batch-2 modules (validating fail-closed P1-3)
  if only? == some "align_audit" then
    let checkAl {In State Out : QType} (nm : String) (cfg : SubmoduleHarnessCfg)
        (_qMod : QSeqModule In State Out) (spec : Batch2AlignSpec)
        (cuts : List String := []) : IO Unit := do
      let low ← IO.ofExcept <| lowerBioSubmoduleWithCuts rawDesign classified nm cfg cuts
      let regKeys := disambiguateReportRegKeysWithTriple low.report
      let _ ← IO.ofExcept <| alignBatch2Module In State Out spec low.elabBase low.domains
        low.multiClock low.piBitKeysMsb low.poBitKeysMsb regKeys
    let mut audited := 0
    checkAl "scc_ff_RESET0_WIDTH24"
      { tieDftZero := true, dropScanOuts := true, autoAliasCtsTo? := some "clk"
      , multiClock := false, rebuildIcg := false }
      qSccFf24 (sccFfAlignSpec "scc_ff_RESET0_WIDTH24" 24)
    audited := audited + 1
    for nm in ["scc_ff_RESET0_WIDTH320", "scc_ff_RESET0_WIDTH321"] do
      checkAl nm { tieDftZero := true, dropScanOuts := true, autoAliasCtsTo? := some "clk"
                 , multiClock := false, rebuildIcg := false } qSccFf32 (sccFfAlignSpec nm 32)
      audited := audited + 1
    for idx in [0:28] do
      checkAl s!"cdc_level_to_pulse{idx}"
        { tieDftZero := true, dropScanOuts := true, autoAliasCtsTo? := some "clk_faster"
        , multiClock := true, rebuildIcg := false } qCdcLevelToPulse (cdcL2pAlignSpec idx)
      audited := audited + 1
    let qFiltSeq := combToSeqMod qAxilFilter
    for (nm, tp) in [("axil_filter_RANGES41", false), ("axil_filter_RANGES40", true)] do
      checkAl nm { tieDftZero := true, dropScanOuts := true, multiClock := false
                 , rebuildIcg := false } qFiltSeq (axilFilterAlignSpec nm tp)
      audited := audited + 1
    checkAl "picorv32_axi_adapter_PIPELINE_AXI_MEM_READY1"
      { tieDftZero := true, dropScanOuts := true, multiClock := false, rebuildIcg := false }
      qPicoAxilAdapter picoAxilAdapterAlignSpec
    audited := audited + 1
    for idx in [0:4] do
      let nm := "arbiter_PORTS1_ARB_TYPE_ROUND_ROBIN1_ARB_BLOCK1_" ++
        s!"ARB_BLOCK_ACK1_ARB_LSB_HIGH_PRIORITY1{idx}"
      checkAl nm { tieDftZero := true, dropScanOuts := true, multiClock := false
                 , rebuildIcg := false } qArbiter1 (arbiter1AlignSpec idx)
      audited := audited + 1
    checkAl "axil_crossbar_addr_0_1_2_32_1_6000000040000000_0000001d0000001d_3_0_0"
      { tieDftZero := true, dropScanOuts := true, multiClock := false, rebuildIcg := false }
      qCrossbarAddrRd (crossbarAddrAlignSpec 0)
    checkAl "axil_crossbar_addr_0_1_2_32_1_6000000040000000_0000001d0000001d_3_0_1"
      { tieDftZero := true, dropScanOuts := true, multiClock := false, rebuildIcg := false }
      qCrossbarAddrWr (crossbarAddrAlignSpec 1)
    audited := audited + 2
    checkAl "axil_register_rd_32_32_4_0_2"
      { tieDftZero := true, dropScanOuts := true, autoAliasCtsTo? := some "clk"
      , multiClock := false, rebuildIcg := false }
      qAxilRegRdS (axilRegRdAlignSpec "axil_register_rd_32_32_4_0_2" true)
    for nm in ["axil_register_rd_32_32_4_1_00", "axil_register_rd_32_32_4_1_01"] do
      checkAl nm { tieDftZero := true, dropScanOuts := true, autoAliasCtsTo? := some "clk"
                 , multiClock := false, rebuildIcg := false }
        qAxilRegRdM (axilRegRdAlignSpec nm false)
    checkAl "axil_register_wr_32_32_4_0_0_1"
      { tieDftZero := true, dropScanOuts := true, autoAliasCtsTo? := some "clk"
      , multiClock := false, rebuildIcg := false }
      qAxilRegWrS (axilRegWrAlignSpec "axil_register_wr_32_32_4_0_0_1" false)
    for nm in ["axil_register_wr_32_32_4_1_2_00", "axil_register_wr_32_32_4_1_2_01"] do
      checkAl nm { tieDftZero := true, dropScanOuts := true, autoAliasCtsTo? := some "clk"
                 , multiClock := false, rebuildIcg := false }
        qAxilRegWrM (axilRegWrAlignSpec nm true)
    audited := audited + 6
    checkAl ("axil_crossbar_rd_1_2_32_32_4_00000010_1_6000000040000000_" ++
             "0000001d0000001d_3_0000001000000010_0_0_2")
      { tieDftZero := true, dropScanOuts := true, autoAliasCtsTo? := some "clk"
      , multiClock := false, rebuildIcg := false } qCrossbarRd crossbarRdAlignSpec
    checkAl ("axil_crossbar_wr_1_2_32_32_4_00000010_1_6000000040000000_" ++
             "0000001d0000001d_3_0000001000000010_0_0_0_1")
      { tieDftZero := true, dropScanOuts := true, autoAliasCtsTo? := some "clk"
      , multiClock := false, rebuildIcg := false } qCrossbarWr crossbarWrAlignSpec
    checkAl "axil_crossbar_1_2_6000000040000000_0000001d0000001d"
      { tieDftZero := true, dropScanOuts := true, autoAliasCtsTo? := some "clk"
      , multiClock := false, rebuildIcg := false } qCrossbar crossbarFullAlignSpec
    audited := audited + 3
    let sfrMods := (rawDesign.modules.filter fun m => m.name.startsWith "apb_sfr2_").toArray.qsort
      (fun a b => a.name < b.name)
    for rawMod in sfrMods do
      let some params := parseApbSfr2ModName? rawMod.name
        | throw <| IO.userError s!"[align_audit] bad apb_sfr2 `{rawMod.name}`"
      let (pa, srZ) ← IO.ofExcept <| findApbSfr2ParentInfo rawDesign rawMod.name
      let driven := drivenOutBitsOfRawMod rawDesign rawMod
      let spec := apbSfr2AlignSpec rawMod.name params.dw params.sfrcnt pa srZ
        (fun p b => driven.contains (p, b))
      let cfg : SubmoduleHarnessCfg :=
        { tieDftZero := true, dropScanOuts := true, multiClock := false, rebuildIcg := false }
      if params.sfrcnt == 1 then
        checkAl rawMod.name cfg (qApbSfr2Word params.dw params.iv params.rmask params.srmask) spec
      else
        checkAl rawMod.name cfg
          (qApbSfr2Multi params.dw params.iv params.rmask params.srmask params.sfrcnt) spec
      audited := audited + 1
    for idx in [3, 2, 1, 0] do
      checkAl (picoRv32ModName idx)
        { tieDftZero := true, dropScanOuts := true, multiClock := false, rebuildIcg := false }
        qPicoRv32Shell (picoRv32ShellAlignSpec idx)
        [s!"picorv32_regs_bio{idx}", s!"picorv32_pcpi_fast_mul{idx}"]
      audited := audited + 1
    IO.println s!"[align_audit] ALL {audited} Batch-2 modules PASSED fail-closed P1-3 alignment!"
    return 0
  let tEnd ← IO.monoNanosNow
  let rss ← readPeakRssKb
  let rssStr := match rss with | some kb => s!"{kb / 1024} MiB" | none => "n/a"
  IO.println (s!"\n[W2-B2] ALL {passed} REAL NETLIST MODULES PASSED VERIFIED CEC " ++
    s!"(unique_ff={totalFfs}, wall={(tEnd - tStart) / 1000000} ms, peak_rss={rssStr}).")
  return 0

end
