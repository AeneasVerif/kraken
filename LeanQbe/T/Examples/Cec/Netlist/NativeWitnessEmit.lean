/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Data.HashMap
public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Cec.Ref.Wire
public import LeanQbe.T.Examples.Cec.Seq.Aiger
public import LeanQbe.T.Examples.Cec.Seq.AigerMiter
public import LeanQbe.T.Examples.Cec.Netlist.SiliconAlign
public import LeanQbe.T.Examples.Cec.ShardCoverNative.Spec
public import LeanQbe.T.Examples.Cec.MulCutNative.Spec

@[expose] public section

/-!
# Chip-Agnostic Native Witness Emitters for `ShardCoverNative` & `MulCutNative`
  (`LeanQbe.T.Examples.Cec.Netlist.NativeWitnessEmit`)

Fast, `O(N)` runtime witness emitters producing packed `ByteArray` buffers ready for live
x86-64 attestation via `LeanQbe.Attest.runExec` / `runExecBatch`:

1. **Fast `ByteArray` Wire Encoders (`encodeCecProbBA`, `encodeMulCutProblemBA`):**
   Zero-list-allocation little-endian encoders matching `Cec.Ref.parseCecProb` (`CEC2`) and
   `MulCutNative.parseMulCutProblem`.
2. **Full 1-Step Miter + Witness-Emitting COI Trimmer (`fastBuildStepMiterProb`,
   `trimCecProbShard`, `buildFullMiterAndTrimShards`, `projectConnectedPoShards`):**
   Builds the full sequential 1-step `CecProb` from `(gGold, gImpl, rm)` and slices each shard
   while preserving `shard.orig.A = fullMiter.orig.A`, emitting per-shard `(subCec2BA, witBA)`
   buffers for `ShardCoverNative.trimWitnessProc` and one global `coverBA` buffer for
   `ShardCoverNative.maskCoverProc`.
3. **Structural AIG Cut/Substitution Witness Builder (`buildMulCutWitness`,
   `buildMulCutWitnessFromAigerSeq`):**
   Computes exact `(laneToTgt, shellToTgt)` target-literal witness arrays in linear time via
   structural AND-gate hashing and packs `MulCutProblem` into a `ByteArray` ready for
   `MulCutNative.aigCutSubstCheckProc`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Netlist.NativeWitnessEmit

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist.SiliconAlign
open LeanQbe.T.Examples.Cec.ShardCoverNative
open LeanQbe.T.Examples.Cec.MulCutNative

/-! ## 1. Fast `ByteArray` Wire Encoders (`CEC2` & `MulCutProblem`) -/

/-- Encode a `CecProb` directly into its canonical `CEC2` binary `ByteArray` (`O(N)`). -/
def encodeCecProbBA (p : CecProb) : ByteArray := Id.run do
  let nG := p.orig.nodes.size
  let nO := p.outs.length
  let mut ba := ByteArray.emptyWithCapacity (20 + 8 * nG + 8 * nO)
  ba := pushU32LE ba cec2Magic
  ba := pushU32LE ba cec2Version
  ba := pushU32LE ba (UInt32.ofNat p.orig.A)
  ba := pushU32LE ba (UInt32.ofNat nG)
  ba := pushU32LE ba (UInt32.ofNat nO)
  for (lhs, rhs) in p.orig.nodes do
    ba := pushU32LE ba lhs
    ba := pushU32LE ba rhs
  for (l1, l2) in p.outs do
    ba := pushU32LE ba l1
    ba := pushU32LE ba l2
  return ba

/-- Encode `(origIdx, outIdx)` witness arrays into a single tightly packed `u32` `ByteArray`
of byte length `4 * origIdx.size + 4 * outIdx.size` for `trimWitnessProc`. -/
def encodeTrimWitBA (origIdx outIdx : Array Nat) : ByteArray := Id.run do
  let mut ba := ByteArray.emptyWithCapacity (4 * origIdx.size + 4 * outIdx.size)
  for x in origIdx do ba := pushU32LE ba (UInt32.ofNat x)
  for x in outIdx do ba := pushU32LE ba (UInt32.ofNat x)
  return ba

/-- Encode a `MulCutProblem` directly into its flat little-endian `u32` `ByteArray` (`O(N)`),
matching `MulCutNative.encodeMulCutProblem` byte-for-byte. -/
def encodeMulCutProblemBA (p : MulCutProblem) : ByteArray := Id.run do
  let nTgt := p.tgt.nodes.size
  let nLane := p.lanes.nodes.size
  let nShell := p.shell.nodes.size
  let tot := mulCutTotalWords p.nCut p.nOut nTgt nLane nShell
  let mut ba := ByteArray.emptyWithCapacity (4 * tot)
  ba := pushU32LE ba (UInt32.ofNat p.nPi)
  ba := pushU32LE ba (UInt32.ofNat p.nCut)
  ba := pushU32LE ba (UInt32.ofNat p.nOut)
  ba := pushU32LE ba (UInt32.ofNat nTgt)
  ba := pushU32LE ba (UInt32.ofNat nLane)
  ba := pushU32LE ba (UInt32.ofNat nShell)
  for (a, b) in p.tgt.nodes do
    ba := pushU32LE ba a
    ba := pushU32LE ba b
  for w in p.tgtOuts do ba := pushU32LE ba w
  for (a, b) in p.lanes.nodes do
    ba := pushU32LE ba a
    ba := pushU32LE ba b
  for w in p.laneOuts do ba := pushU32LE ba w
  for w in p.laneToTgt do ba := pushU32LE ba w
  for (a, b) in p.shell.nodes do
    ba := pushU32LE ba a
    ba := pushU32LE ba b
  for w in p.shellOuts do ba := pushU32LE ba w
  for w in p.shellToTgt do ba := pushU32LE ba w
  return ba

/-! ## 2. Full 1-Step Miter & Witness-Emitting COI Trimmer (`ShardCoverNative`) -/

/-- Project an `AigerSeq` to keep only the PO indices in `keepPos` (in order). -/
def projectAigerSeqOuts (g : AigerSeq) (keepPos : Array Nat) : AigerSeq :=
  { g with O := keepPos.size, outs := keepPos.map fun j => g.outs.getD j 0 }

/-- Project `(gGold, gImpl)` onto the connected POs (`poNames[j] != "__unconnected__"`) and remap
each PO shard's `poIdxs` into the compacted `0 .. connCount - 1` PO index space. -/
def projectConnectedPoShards (gGold gImpl : AigerSeq) (poNames : Array String)
    (poShards : Array CecShard) : Except String (AigerSeq × AigerSeq × Array CecShard) := do
  if gGold.O != poNames.size || gImpl.O != poNames.size then
    .error s!"projectConnectedPoShards: O mismatch ({gGold.O}, {gImpl.O}) vs poNames={poNames.size}"
  let mut keepPos : Array Nat := Array.mkEmpty poNames.size
  let mut oldToNew : Array (Option Nat) := Array.replicate poNames.size none
  for j in [0:poNames.size] do
    if poNames[j]! != "__unconnected__" then
      let slot := keepPos.size
      keepPos := keepPos.push j
      oldToNew := oldToNew.set! j (some slot)
  let mut remapped : Array CecShard := Array.mkEmpty poShards.size
  for sh in poShards do
    let mut newIdxs : Array Nat := Array.mkEmpty sh.poIdxs.size
    for j in sh.poIdxs do
      match oldToNew.getD j none with
      | some slot => newIdxs := newIdxs.push slot
      | none => .error s!"projectConnectedPoShards: shard `{sh.name}` references unconnected PO {j}"
    remapped := remapped.push { sh with poIdxs := newIdxs }
  .ok (projectAigerSeqOuts gGold keepPos, projectAigerSeqOuts gImpl keepPos, remapped)

/-- Fast `O(I + L + A0 + A1)` builder for the exact 1-step miter `CecProb` matching
`Cec.Seq.buildStepMiterProb g0 g1 rm`, also returning `outsArr` and `latchOutIdx` (mapping each
impl latch `u < g1.L` to its `fullMiter.outs` index, or `none` if `.free`). -/
def fastBuildStepMiterProb (g0 g1 : AigerSeq) (rm : RMap) :
    Except String (CecProb × Array (UInt32 × UInt32) × Array (Option Nat)) := do
  if g0.I != g1.I then
    .error s!"fastBuildStepMiterProb: PI mismatch g0.I={g0.I} vs g1.I={g1.I}"
  if g0.O != g1.O then
    .error s!"fastBuildStepMiterProb: PO mismatch g0.O={g0.O} vs g1.O={g1.O}"
  if rm.entries.size != g1.L then
    .error s!"fastBuildStepMiterProb: RMap size {rm.entries.size} != g1.L={g1.L}"
  let mut piConstArr : Array (Option Bool) := Array.replicate g0.I none
  for (k, b) in rm.piConsts do
    if k < g0.I && (piConstArr[k]!).isNone then
      piConstArr := piConstArr.set! k (some b)
  let mut freeBefore : Array Nat := Array.mkEmpty (g1.L + 1)
  let mut freeCnt : Nat := 0
  for i in [0:g1.L] do
    freeBefore := freeBefore.push freeCnt
    match rm.entries.getD i .free with
    | .free => freeCnt := freeCnt + 1
    | _ => pure ()
  freeBefore := freeBefore.push freeCnt
  let nPiM := g0.I + g0.L + freeCnt
  let nGates := g0.A + g1.A
  if nPiM + 1 + nGates ≥ cecMaxNodes then
    .error s!"fastBuildStepMiterProb: origLen={nPiM + 1 + nGates} >= cecMaxNodes={cecMaxNodes}"
  let remapGoldLitFast (l : UInt32) : UInt32 :=
    let nd := (l >>> 1).toNat
    let base : UInt32 :=
      if nd == 0 then 0
      else if nd ≤ g0.I then
        match piConstArr[nd - 1]! with
        | some true => 1
        | some false => 0
        | none => UInt32.ofNat (2 * nd)
      else if nd ≤ g0.I + g0.L then
        UInt32.ofNat (2 * nd)
      else
        UInt32.ofNat (2 * (nPiM + 1 + (nd - (g0.I + g0.L + 1))))
    base ^^^ (l &&& 1)
  let remapImplLitFast (l : UInt32) : UInt32 :=
    let nd := (l >>> 1).toNat
    let base : UInt32 :=
      if nd == 0 then 0
      else if nd ≤ g0.I then
        match piConstArr[nd - 1]! with
        | some true => 1
        | some false => 0
        | none => UInt32.ofNat (2 * nd)
      else if nd ≤ g0.I + g1.L then
        let i := nd - (g0.I + 1)
        match rm.entries.getD i .free with
        | .goldBit idx inv =>
          UInt32.ofNat (2 * (g0.I + 1 + idx)) ^^^ (if inv then 1 else 0)
        | .constVal val => if val then 1 else 0
        | .free => UInt32.ofNat (2 * (g0.I + g0.L + 1 + freeBefore[i]!))
      else
        UInt32.ofNat (2 * (nPiM + 1 + g0.A + (nd - (g0.I + g1.L + 1))))
    base ^^^ (l &&& 1)
  let mut nodes : Array (UInt32 × UInt32) := Array.mkEmpty nGates
  for (r1, r0) in g0.ands do
    nodes := nodes.push (remapGoldLitFast r1, remapGoldLitFast r0)
  for (r1, r0) in g1.ands do
    nodes := nodes.push (remapImplLitFast r1, remapImplLitFast r0)
  let mut outsArr : Array (UInt32 × UInt32) := Array.mkEmpty (g0.O + g1.L)
  for j in [0:g0.O] do
    outsArr := outsArr.push
      (remapGoldLitFast (g0.outs.getD j 0), remapImplLitFast (g1.outs.getD j 0))
  let mut latchOutIdx : Array (Option Nat) := Array.mkEmpty g1.L
  for i in [0:g1.L] do
    match rm.entries.getD i .free with
    | .goldBit idx inv =>
      let gLit := remapGoldLitFast (g0.latchNext.getD idx 0)
      let lhs := if inv then gLit ^^^ 1 else gLit
      let rhs := remapImplLitFast (g1.latchNext.getD i 0)
      latchOutIdx := latchOutIdx.push (some outsArr.size)
      outsArr := outsArr.push (lhs, rhs)
    | .constVal val =>
      let lhs : UInt32 := if val then 1 else 0
      let rhs := remapImplLitFast (g1.latchNext.getD i 0)
      latchOutIdx := latchOutIdx.push (some outsArr.size)
      outsArr := outsArr.push (lhs, rhs)
    | .free =>
      latchOutIdx := latchOutIdx.push none
  if outsArr.isEmpty then
    outsArr := #[(0, 0)]
  if outsArr.size > cecMaxOut then
    .error s!"fastBuildStepMiterProb: nOut={outsArr.size} > cecMaxOut={cecMaxOut}"
  let prob : CecProb := { orig := { A := nPiM, nodes := nodes }, outs := outsArr.toList }
  .ok (prob, outsArr, latchOutIdx)

/-- One COI-trimmed shard together with its `CEC2` bytes and `trimWitnessProc` witness bytes. -/
structure TrimShardWitness where
  name : String
  subProb : CecProb
  subCec2BA : ByteArray
  origIdx : Array Nat
  outIdx : Array Nat
  witBA : ByteArray
  nGates : Nat
  nOuts : Nat

/-- Complete `ShardCoverNative` bundle for a full sequential step miter and all its shards. -/
structure FullMiterTrimBundle where
  origProb : CecProb
  origCec2BA : ByteArray
  shards : Array TrimShardWitness
  coverBA : ByteArray
  nOrigGates : Nat
  nOrigOuts : Nat
  totalCoverEntries : Nat

/-- Trim `fullMiter` to the active backward COI of `outIdxs`, preserving `sub.orig.A = full.orig.A`
and strictly ascending gate order so `(origCec2BA, subCec2BA, witBA)` satisfies
`ShardCoverNative.TrimWitnessOk`. -/
def trimCecProbShard (name : String) (fullMiter : CecProb)
    (outsArr : Array (UInt32 × UInt32)) (rawOutIdxs : Array Nat) :
    Except String TrimShardWitness := do
  let outIdxs := dedupNatArray rawOutIdxs
  if outIdxs.isEmpty then
    .error s!"trimCecProbShard `{name}`: empty output index list"
  let nPi := fullMiter.orig.A
  let nG := fullMiter.orig.nodes.size
  let mut keep : Array Bool := Array.replicate nG false
  let mut stack : Array Nat := Array.mkEmpty (outIdxs.size * 2)
  for oi in outIdxs do
    if oi ≥ outsArr.size then
      .error s!"trimCecProbShard `{name}`: outIdx {oi} >= nOrigO={outsArr.size}"
    let (l1, l2) := outsArr[oi]!
    let v1 := (l1 >>> 1).toNat
    let v2 := (l2 >>> 1).toNat
    if v1 > nPi then stack := stack.push (v1 - (nPi + 1))
    if v2 > nPi then stack := stack.push (v2 - (nPi + 1))
  while !stack.isEmpty do
    let gIdx := stack.back!
    stack := stack.pop
    if gIdx < nG && !keep[gIdx]! then
      keep := keep.set! gIdx true
      let (a, b) := fullMiter.orig.nodes[gIdx]!
      let va := (a >>> 1).toNat
      let vb := (b >>> 1).toNat
      if va > nPi then stack := stack.push (va - (nPi + 1))
      if vb > nPi then stack := stack.push (vb - (nPi + 1))
  let mut oldToNew : Array Nat := Array.replicate nG 0
  let mut origIdx : Array Nat := #[]
  let mut newNodes : Array (UInt32 × UInt32) := #[]
  let remapLit (m : Array Nat) (l : UInt32) : UInt32 :=
    let v := (l >>> 1).toNat
    if v ≤ nPi then l
    else UInt32.ofNat (2 * (nPi + 1 + m[v - (nPi + 1)]!)) ^^^ (l &&& 1)
  for i in [0:nG] do
    if keep[i]! then
      let newIdx := newNodes.size
      oldToNew := oldToNew.set! i newIdx
      origIdx := origIdx.push i
      let (a, b) := fullMiter.orig.nodes[i]!
      newNodes := newNodes.push (remapLit oldToNew a, remapLit oldToNew b)
  let mut subOuts : Array (UInt32 × UInt32) := Array.mkEmpty outIdxs.size
  for oi in outIdxs do
    let (l1, l2) := outsArr[oi]!
    subOuts := subOuts.push (remapLit oldToNew l1, remapLit oldToNew l2)
  let subProb : CecProb := { orig := { A := nPi, nodes := newNodes }, outs := subOuts.toList }
  let subCec2BA := encodeCecProbBA subProb
  let witBA := encodeTrimWitBA origIdx outIdxs
  .ok { name := name, subProb := subProb, subCec2BA := subCec2BA
      , origIdx := origIdx, outIdx := outIdxs, witBA := witBA
      , nGates := newNodes.size, nOuts := subOuts.size }

/-- Build the full 1-step miter `CecProb`, slice every shard with exact `(origIdx, outIdx)`
witnesses preserving `nPi`, and emit packed `ByteArray`s for `trimWitnessProc` and
`maskCoverProc`. -/
def buildFullMiterAndTrimShards (gGold gImpl : AigerSeq) (rm : RMap)
    (shards : Array CecShard) : Except String FullMiterTrimBundle := do
  let (origProb, outsArr, latchOutIdx) ← fastBuildStepMiterProb gGold gImpl rm
  let origCec2BA := encodeCecProbBA origProb
  let mut outShards : Array TrimShardWitness := Array.mkEmpty shards.size
  let mut allOutIdxs : Array Nat := Array.mkEmpty outsArr.size
  for sh in shards do
    let mut shOuts : Array Nat := Array.mkEmpty (sh.poIdxs.size + sh.latchIdxs.size)
    for j in sh.poIdxs do
      if j ≥ gGold.O then
        .error s!"buildFullMiterAndTrimShards `{sh.name}`: PO index {j} >= gGold.O={gGold.O}"
      shOuts := shOuts.push j
    for u in sh.latchIdxs do
      match latchOutIdx.getD u none with
      | some oi => shOuts := shOuts.push oi
      | none =>
        .error s!"buildFullMiterAndTrimShards `{sh.name}`: latch {u} is unmapped (.free) or OOB"
    let tw ← trimCecProbShard sh.name origProb outsArr shOuts
    outShards := outShards.push tw
    for oi in tw.outIdx do allOutIdxs := allOutIdxs.push oi
  let coverBA := encodeCoverBufBA outsArr.size allOutIdxs
  .ok { origProb := origProb, origCec2BA := origCec2BA
      , shards := outShards, coverBA := coverBA
      , nOrigGates := origProb.orig.nodes.size
      , nOrigOuts := outsArr.size
      , totalCoverEntries := allOutIdxs.size }

/-! ## 3. Structural AIG Cut/Substitution Witness Builder (`MulCutNative`) -/

/-- Trim an `Aig` to the active backward COI of `outs`, preserving `g.A` and topological gate
order. Also returns `origIdx` mapping each kept gate index to its original gate index in `g`. -/
def trimAigToOutsWithOrigIdx (g : Aig) (outs : Array UInt32) :
    Aig × Array UInt32 × Array Nat := Id.run do
  let nPi := g.A
  let nG := g.nodes.size
  let mut keep : Array Bool := Array.replicate nG false
  let mut stack : Array Nat := Array.mkEmpty outs.size
  for l in outs do
    let v := (l >>> 1).toNat
    if v > nPi then stack := stack.push (v - (nPi + 1))
  while !stack.isEmpty do
    let gi := stack.back!
    stack := stack.pop
    if gi < nG && !keep[gi]! then
      keep := keep.set! gi true
      let (a, b) := g.nodes[gi]!
      let va := (a >>> 1).toNat
      let vb := (b >>> 1).toNat
      if va > nPi then stack := stack.push (va - (nPi + 1))
      if vb > nPi then stack := stack.push (vb - (nPi + 1))
  let mut oldToNew : Array Nat := Array.replicate nG 0
  let mut origIdx : Array Nat := #[]
  let mut newNodes : Array (UInt32 × UInt32) := #[]
  let remapLit (m : Array Nat) (l : UInt32) : UInt32 :=
    let v := (l >>> 1).toNat
    if v ≤ nPi then l
    else UInt32.ofNat (2 * (nPi + 1 + m[v - (nPi + 1)]!)) ^^^ (l &&& 1)
  for i in [0:nG] do
    if keep[i]! then
      let ni := newNodes.size
      oldToNew := oldToNew.set! i ni
      origIdx := origIdx.push i
      let (a, b) := g.nodes[i]!
      newNodes := newNodes.push (remapLit oldToNew a, remapLit oldToNew b)
  let newOuts := outs.map (remapLit oldToNew)
  ({ A := nPi, nodes := newNodes }, newOuts, origIdx)

/-- Trim an `Aig` to the active backward COI of `outs`, preserving `g.A` and topological gate
order. -/
def trimAigToOuts (g : Aig) (outs : Array UInt32) : Aig × Array UInt32 :=
  let (aig, outs', _) := trimAigToOutsWithOrigIdx g outs
  (aig, outs')

/-- Compute exact `(laneToTgt, shellToTgt)` target-literal witness arrays in linear time and pack
the resulting `MulCutProblem` into a `ByteArray` ready for `MulCutNative.aigCutSubstCheckProc`.
Handles unstrashed `tgt` AIGs with duplicate AND gates via two-pass canonicalization + top-down
output-anchored pinning (with optional exact target-gate index hints). -/
def buildMulCutWitness (tgt : Aig) (tgtOuts : Array UInt32)
    (lanes : Aig) (laneOuts : Array UInt32)
    (shell : Aig) (shellOuts : Array UInt32)
    (laneOrigHint : Array Nat := #[]) (shellOrigHint : Array Nat := #[]) :
    Except String (MulCutProblem × ByteArray) := do
  let nPi := tgt.A
  let nCut := laneOuts.size
  let nOut := tgtOuts.size
  let nTgt := tgt.nodes.size
  let nLane := lanes.nodes.size
  let nShell := shell.nodes.size
  if lanes.A != nPi then
    .error s!"buildMulCutWitness: lanes.A={lanes.A} != tgt.A={nPi}"
  if shell.A != nPi + nCut then
    .error s!"buildMulCutWitness: shell.A={shell.A} != nPi+nCut={nPi + nCut}"
  if shellOuts.size != nOut then
    .error s!"buildMulCutWitness: shellOuts.size={shellOuts.size} != tgtOuts.size={nOut}"
  -- Pass 1: Bottom-up structural canonicalization over `tgt` (collapses duplicate AND gates)
  let mut tgtCanon : Array UInt32 := Array.mkEmpty nTgt
  let mut canonTable : Std.HashMap (UInt32 × UInt32) UInt32 :=
    Std.HashMap.emptyWithCapacity nTgt
  let canonTgtLit (tc : Array UInt32) (l : UInt32) : UInt32 :=
    let v := (l >>> 1).toNat
    if v ≤ nPi then l
    else (tc.getD (v - nPi - 1) 0) ^^^ (l &&& 1)
  let lookupCanon (ct : Std.HashMap (UInt32 × UInt32) UInt32) (ca cb : UInt32) : Option UInt32 :=
    if ca == 0 || cb == 0 then some 0
    else if ca == 1 then some cb
    else if cb == 1 then some ca
    else if ca == cb then some ca
    else ct.get? (if ca ≤ cb then (ca, cb) else (cb, ca))
  for ti in [0:nTgt] do
    let (ta, tb) := tgt.nodes[ti]!
    let ca := canonTgtLit tgtCanon ta
    let cb := canonTgtLit tgtCanon tb
    let lit := UInt32.ofNat (2 * (nPi + 1 + ti))
    let rep : UInt32 :=
      if ca == 0 || cb == 0 then 0
      else if ca == 1 then cb
      else if cb == 1 then ca
      else if ca == cb then ca
      else
        let key := if ca ≤ cb then (ca, cb) else (cb, ca)
        match canonTable.get? key with
        | some existing => existing
        | none => lit
    if rep == lit then
      let key := if ca ≤ cb then (ca, cb) else (cb, ca)
      canonTable := canonTable.insert key lit
    tgtCanon := tgtCanon.push rep
  -- Canonical target literal for every `lanes` and `shell` gate
  let mut laneCanon : Array UInt32 := Array.mkEmpty nLane
  for i in [0:nLane] do
    let (la, lb) := lanes.nodes[i]!
    let ca := mapLaneLit nPi laneCanon la
    let cb := mapLaneLit nPi laneCanon lb
    match lookupCanon canonTable ca cb with
    | some rep => laneCanon := laneCanon.push rep
    | none =>
      .error s!"buildMulCutWitness: lane gate {i} canon ({ca},{cb}) not found in tgt"
  let mut shellCanon : Array UInt32 := Array.mkEmpty nShell
  for j in [0:nShell] do
    let (la, lb) := shell.nodes[j]!
    let ca := mapShellLit nPi nCut laneCanon laneOuts shellCanon la
    let cb := mapShellLit nPi nCut laneCanon laneOuts shellCanon lb
    match lookupCanon canonTable ca cb with
    | some rep => shellCanon := shellCanon.push rep
    | none =>
      .error s!"buildMulCutWitness: shell gate {j} canon ({ca},{cb}) not found in tgt"
  -- Pass 2: Top-down pinning from `tgtOuts` into `shell` and `lanes` so duplicate gates
  -- in `tgt` resolve to the exact concrete target gate indices used by `tgtOuts`.
  let mut shellPin : Array (Option UInt32) := Array.replicate nShell none
  let mut lanePin : Array (Option UInt32) := Array.replicate nLane none
  let mut sStack : Array (UInt32 × UInt32) := Array.mkEmpty nOut
  let mut lStack : Array (UInt32 × UInt32) := #[]
  for o in [0:nOut] do
    sStack := sStack.push (shellOuts[o]!, tgtOuts[o]!)
  while !sStack.isEmpty do
    let (sLit, tLit) := sStack.back!; sStack := sStack.pop
    let sv := (sLit >>> 1).toNat
    let sInv := sLit &&& 1
    if sv > nPi && sv ≤ nPi + nCut then
      let c := sv - nPi - 1
      lStack := lStack.push (laneOuts.getD c 0, tLit ^^^ sInv)
    else if sv > nPi + nCut then
      let j := sv - nPi - nCut - 1
      if j < nShell && (shellPin[j]!).isNone then
        let tv := (tLit >>> 1).toNat
        let tNodeLit := tLit ^^^ sInv
        shellPin := shellPin.set! j (some tNodeLit)
        if (tNodeLit &&& 1) == 0 && tv > nPi && tv - nPi - 1 < nTgt then
          let (sa, sb) := shell.nodes[j]!
          let (ta, tb) := tgt.nodes[tv - nPi - 1]!
          let csa := mapShellLit nPi nCut laneCanon laneOuts shellCanon sa
          let csb := mapShellLit nPi nCut laneCanon laneOuts shellCanon sb
          let cta := canonTgtLit tgtCanon ta
          let ctb := canonTgtLit tgtCanon tb
          if csa == cta && csb == ctb then
            sStack := sStack.push (sa, ta)
            sStack := sStack.push (sb, tb)
          else if csa == ctb && csb == cta then
            sStack := sStack.push (sa, tb)
            sStack := sStack.push (sb, ta)
  while !lStack.isEmpty do
    let (lLit, tLit) := lStack.back!; lStack := lStack.pop
    let lv := (lLit >>> 1).toNat
    let lInv := lLit &&& 1
    if lv > nPi then
      let i := lv - nPi - 1
      if i < nLane && (lanePin[i]!).isNone then
        let tv := (tLit >>> 1).toNat
        let tNodeLit := tLit ^^^ lInv
        lanePin := lanePin.set! i (some tNodeLit)
        if (tNodeLit &&& 1) == 0 && tv > nPi && tv - nPi - 1 < nTgt then
          let (la, lb) := lanes.nodes[i]!
          let (ta, tb) := tgt.nodes[tv - nPi - 1]!
          let cla := mapLaneLit nPi laneCanon la
          let clb := mapLaneLit nPi laneCanon lb
          let cta := canonTgtLit tgtCanon ta
          let ctb := canonTgtLit tgtCanon tb
          if cla == cta && clb == ctb then
            lStack := lStack.push (la, ta)
            lStack := lStack.push (lb, tb)
          else if cla == ctb && clb == cta then
            lStack := lStack.push (la, tb)
            lStack := lStack.push (lb, ta)
  -- Concrete gate lookup table for any unpinned gates (e.g. dead cones)
  let mut exactTable : Std.HashMap (UInt32 × UInt32) UInt32 :=
    Std.HashMap.emptyWithCapacity nTgt
  for ti in [0:nTgt] do
    let (ta, tb) := tgt.nodes[ti]!
    let key := if ta ≤ tb then (ta, tb) else (tb, ta)
    if !exactTable.contains key then
      exactTable := exactTable.insert key (UInt32.ofNat (2 * (nPi + 1 + ti)))
  let resolveConcrete (ma mb : UInt32) (pin? : Option UInt32) (origHint? : Option Nat) :
      Option UInt32 :=
    match pin? with
    | some tl => if gateMatch tgt nPi ma mb tl then some tl else none
    | none =>
      let tryHint :=
        match origHint? with
        | some oi =>
          if oi < nTgt then
            let tl := UInt32.ofNat (2 * (nPi + 1 + oi))
            if gateMatch tgt nPi ma mb tl then some tl else none
          else none
        | none => none
      match tryHint with
      | some tl => some tl
      | none =>
        if ma == 0 || mb == 0 then some 0
        else if ma == 1 then some mb
        else if mb == 1 then some ma
        else if ma == mb then some ma
        else exactTable.get? (if ma ≤ mb then (ma, mb) else (mb, ma))
  let mut laneToTgt : Array UInt32 := Array.mkEmpty nLane
  for i in [0:nLane] do
    let (la, lb) := lanes.nodes[i]!
    let ma := mapLaneLit nPi laneToTgt la
    let mb := mapLaneLit nPi laneToTgt lb
    let oh? := if i < laneOrigHint.size then some laneOrigHint[i]! else none
    match resolveConcrete ma mb lanePin[i]! oh? with
    | some tl => laneToTgt := laneToTgt.push tl
    | none =>
      .error s!"buildMulCutWitness: lane gate {i} ({la},{lb}) -> ({ma},{mb}) not found in tgt"
  let mut shellToTgt : Array UInt32 := Array.mkEmpty nShell
  for j in [0:nShell] do
    let (la, lb) := shell.nodes[j]!
    let ma := mapShellLit nPi nCut laneToTgt laneOuts shellToTgt la
    let mb := mapShellLit nPi nCut laneToTgt laneOuts shellToTgt lb
    let oh? := if j < shellOrigHint.size then some shellOrigHint[j]! else none
    match resolveConcrete ma mb shellPin[j]! oh? with
    | some tl => shellToTgt := shellToTgt.push tl
    | none =>
      .error s!"buildMulCutWitness: shell gate {j} ({la},{lb}) -> ({ma},{mb}) not found in tgt"
  for o in [0:nOut] do
    let sl := shellOuts[o]!
    let got := mapShellLit nPi nCut laneToTgt laneOuts shellToTgt sl
    let want := tgtOuts[o]!
    if got != want then
      .error s!"buildMulCutWitness: out {o} mismatch: shell mapped to {got}, expected tgt {want}"
  let prob : MulCutProblem :=
    { nPi := nPi, nCut := nCut, nOut := nOut
    , tgt := tgt, tgtOuts := tgtOuts
    , lanes := lanes, laneOuts := laneOuts, laneToTgt := laneToTgt
    , shell := shell, shellOuts := shellOuts, shellToTgt := shellToTgt }
  .ok (prob, encodeMulCutProblemBA prob)

/-- Re-index a shell `AigerSeq` literal from `[1..I | I+1..I+nCut | I+nCut+1..I+nCut+L]` into
`MulCutNative` combinational layout `[1..I | I+1..I+L | I+L+1..I+L+nCut]`, keeping AND-gate
indices `I + L + nCut + 1 ..` unchanged. -/
def remapShellCombLit (nI nL nCut : Nat) (l : UInt32) : UInt32 :=
  let v := (l >>> 1).toNat
  let inv := l &&& 1
  if v ≤ nI then l
  else if v ≤ nI + nCut then
    UInt32.ofNat (2 * (nI + nL + (v - nI))) ^^^ inv
  else if v ≤ nI + nCut + nL then
    UInt32.ofNat (2 * (nI + (v - (nI + nCut)))) ^^^ inv
  else l

/-- Build a `MulCutProblem` + packed `ByteArray` directly from sequential `(gTgt, gShell, gLanes)`
where `gShell` introduces `nCut = gLanes.O` cut-point PIs at indices `gTgt.I + 1 .. gTgt.I + nCut`
(matching `buildGoldMul1ShellAndLanes` / `buildImplMul1ShellAndLanes`) and `targetLatchIdxs` selects
the latch next-state outputs to verify. When `trimLanesAndShell = true`, trims `lanes` and `shell`
to their active COI while keeping `tgt` intact so `tgtOuts` match `gTgt` directly. -/
def buildMulCutWitnessFromAigerSeq (gTgt gShell gLanes : AigerSeq)
    (targetLatchIdxs : Array Nat) (trimLanesAndShell : Bool := true) :
    Except String (MulCutProblem × ByteArray) := do
  let nI := gTgt.I
  let nL := gTgt.L
  let nCut := gLanes.O
  if gLanes.I != nI || gLanes.L != nL then
    .error s!"buildMulCutWitnessFromAigerSeq: lanes (I={gLanes.I},L={gLanes.L}) != tgt ({nI},{nL})"
  if gShell.I != nI + nCut || gShell.L != nL then
    .error s!"buildMulCutWitnessFromAigerSeq: shell (I={gShell.I},L={gShell.L}) != ({nI+nCut},{nL})"
  let nPi := nI + nL
  let tgtAig : Aig := { A := nPi, nodes := gTgt.ands }
  let mut tgtOuts : Array UInt32 := Array.mkEmpty targetLatchIdxs.size
  let mut shellOutsRaw : Array UInt32 := Array.mkEmpty targetLatchIdxs.size
  for u in targetLatchIdxs do
    if u ≥ nL then
      .error s!"buildMulCutWitnessFromAigerSeq: latch index {u} >= L={nL}"
    tgtOuts := tgtOuts.push (gTgt.latchNext.getD u 0)
    shellOutsRaw := shellOutsRaw.push (remapShellCombLit nI nL nCut (gShell.latchNext.getD u 0))
  let lanesRaw : Aig := { A := nPi, nodes := gLanes.ands }
  let laneOutsRaw := gLanes.outs
  let shellNodesRemapped := gShell.ands.map fun (a, b) =>
    (remapShellCombLit nI nL nCut a, remapShellCombLit nI nL nCut b)
  let shellRaw : Aig := { A := nPi + nCut, nodes := shellNodesRemapped }
  let (lanesAig, laneOuts, laneOrig) :=
    if trimLanesAndShell then trimAigToOutsWithOrigIdx lanesRaw laneOutsRaw
    else (lanesRaw, laneOutsRaw, Array.range lanesRaw.nodes.size)
  let (shellAig, shellOuts, shellOrig) :=
    if trimLanesAndShell then trimAigToOutsWithOrigIdx shellRaw shellOutsRaw
    else (shellRaw, shellOutsRaw, Array.range shellRaw.nodes.size)
  buildMulCutWitness tgtAig tgtOuts lanesAig laneOuts shellAig shellOuts laneOrig shellOrig

end LeanQbe.T.Examples.Cec.Netlist.NativeWitnessEmit

end
