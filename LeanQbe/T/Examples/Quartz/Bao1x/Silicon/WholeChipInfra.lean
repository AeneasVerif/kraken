/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lean.Data.Json
public import Lean.Data.Json
public import Std.Data.HashMap
public import Std.Data.HashSet
public import Std.Sync.Mutex
public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Cec.Ref.Miter
public import LeanQbe.T.Examples.Cec.Ref.Wire
public import LeanQbe.T.Examples.Cec.Seq.Aiger
public import LeanQbe.T.Examples.Cec.Seq.AigerEncode
public import LeanQbe.T.Examples.Cec.Seq.AigerMiter
public import LeanQbe.T.Examples.Cec.Netlist.Syntax
public import LeanQbe.T.Examples.Cec.Netlist.ClockTrace
public import LeanQbe.T.Examples.Cec.Netlist.Hier
public import LeanQbe.T.Examples.Cec.Netlist.AigLower
public import LeanQbe.T.Examples.Cec.Netlist.Lower
public import LeanQbe.T.Examples.Quartz.Backend.FastLower
public import LeanQbe.T.Examples.Quartz.Bao1x.Silicon.StdCellsSeq
public import LeanQbe.T.Examples.Quartz.Bao1x.Silicon.SeqBridge
public import LeanQbe.T.Examples.Quartz.Bao1x.Silicon.Harness
public import LeanQbe.T.Examples.Quartz.Bao1x.Silicon.ProveSeqSilicon
public import LeanQbe.T.Examples.Quartz.Bao1x.Silicon.NativeCecRunner

@[expose] public section

/-!
# Whole-Chip (`11,548`-FF) `cram_axi` Elaboration, 5-Clock Audit & Parallel COI-Sharded Native CEC
Engine
  (`LeanQbe.T.Examples.Quartz.Bao1x.Silicon.WholeChipInfra`)

Reusable verification infrastructure for Milestone A (`Baochip1xWholeCec.lean`):
1. **Bijective Permutation `RMap` Verification (`checkBijectivePermRMap`, `verifyBijectivePermRMap`,
   `invertBijectivePermRMap`, `goldLatchesToImplLatches`):** enforces `rm.entries.size == numFlops`
   and a strict 1-to-1 signed bijection (`0` `.free`, `0` `.constVal`, `0` duplicate/uncovered
   flops).
2. **Active-COI Pair Slicer (`slicePairCoi`):** given a single Gold `AigerSeq`, Silicon `AigerSeq`,
   and `RMap`, slices ONLY the active cone-of-influence of any requested subset of next-state latch
   indices and/or primary-output indices, constant-folding `rm.piConsts` and structurally hashing
   both halves into a canonical well-formed `(gGoldShard, gImplShard, rmShard)` pair.
3. **Parallel COI-Sharded Native CEC Engine (`runCecShardsParallel`):** dispatches up to
   `maxJobs := 8` native CEC binaries concurrently via `IO.Process.spawn` across a dynamic
   `Std.Mutex`-synchronized worker pool (`Task.Priority.dedicated`), supporting both
   `cec_pair_fd_cli` (with automatic `cec_sweep_gen` hint fallback) and `cec_hyb_cli --art-cut`
   (ARiSCA algebraic cut sweeper), collecting wall times, solver internal times, peak RSS,
   exit codes (`rc=20` / `rc=10`), and structured JSON reports.
4. **Full `11,548`-FF `cram_axi` Elaboration & 5-Clock Audit (`elabFullCramAxi11548`):** loads
   `../vex-sim/lib/netlist/vex-redacted-clean.v`, ties `ZCTSNET_{22,24,26} = always_on` and
   functional DFT/CTS ties (`test_se = 0`, `cmatpg/cmbist = 0`, `cts0/1 = 0`, `test_si* = 0`),
   cuts strictly the `18` `rdram*` SRAM macros (`allowBlackboxOracle = false`), elaborates all
   `11,548` flops across all `5` clock domains (`8853 aclk↑`, `1362 aon↑`, `1248 aclk↓`,
   `84 tck↑`, `1 tck↓`), verifies `fastCheckElabWf == true`, cross-checks every flop against
   `audit/flop_table.jsonl`, and audits the exact `cram_axi → VexRiscvAxi4` port wiring.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace LeanQbe.T.Examples.Quartz.Bao1x.Silicon.WholeChipInfra

open Lean
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Bao1x.Silicon.StdCellsSeq
open LeanQbe.T.Examples.Quartz.Bao1x.Silicon.SeqBridge
open LeanQbe.T.Examples.Quartz.Bao1x.Silicon.Harness
open LeanQbe.T.Examples.Quartz.Bao1x.Silicon.ProveSeqSilicon
open LeanQbe.T.Examples.Quartz.Bao1x.Silicon.NativeCecRunner

/-! ## 1. Bijective Permutation `RMap` Verification (`checkBijectivePermRMap`) -/

/-- Strictly check that `rm` defines a 1-to-1 signed bijection on `numFlops` registers:
- `rm.entries.size == numFlops`,
- every entry is `.goldBit idx _` with `idx < numFlops` (no `.free`, no `.constVal`),
- every Gold latch index `0 .. numFlops - 1` is mapped to by **exactly one** Impl latch. -/
def checkBijectivePermRMap (rm : RMap) (numFlops : Nat) : Bool := Id.run do
  if rm.entries.size != numFlops then
    return false
  let mut seen : Array Bool := Array.replicate numFlops false
  for i in [0:numFlops] do
    match rm.entries.getD i .free with
    | .goldBit idx _ =>
      if idx >= numFlops then
        return false
      if seen[idx]! then
        return false
      seen := seen.set! idx true
    | .constVal _ => return false
    | .free => return false
  return seen.all id

/-- Detailed diagnostic version of `checkBijectivePermRMap`, returning `.ok (numFlops, invCount)`
where `invCount` is the number of inverted (`inv = true`) entries, or an exact error naming the
first violating entry. -/
def verifyBijectivePermRMap (rm : RMap) (numFlops : Nat) (allowInv : Bool := true) :
    Except String (Nat × Nat) := do
  if rm.entries.size != numFlops then
    .error s!"RMap length mismatch: rm.entries.size={rm.entries.size} != numFlops={numFlops}"
  let mut seenBy : Array (Option Nat) := Array.replicate numFlops none
  let mut invCount : Nat := 0
  for i in [0:numFlops] do
    match rm.entries.getD i .free with
    | .goldBit idx inv =>
      if idx >= numFlops then
        .error s!"RMap entry[{i}] targets out-of-range goldBit {idx} >= {numFlops}"
      if inv && !allowInv then
        .error s!"RMap entry[{i}] has inv=true on goldBit {idx} with allowInv=false"
      if inv then
        invCount := invCount + 1
      match seenBy[idx]! with
      | some prev =>
        .error s!"RMap not injective: impl latches {prev} and {i} both map to goldBit {idx}"
      | none =>
        seenBy := seenBy.set! idx (some i)
    | .constVal v =>
      .error s!"RMap not bijective: entry[{i}] is .constVal {v} (expected .goldBit)"
    | .free =>
      .error s!"RMap not bijective: entry[{i}] is .free (expected .goldBit)"
  for gIdx in [0:numFlops] do
    if seenBy[gIdx]!.isNone then
      .error s!"RMap not surjective: goldBit {gIdx} has no mapped impl latch"
  .ok (numFlops, invCount)

/-- Invert a bijective permutation `RMap`: returns `invArr` of size `numFlops` such that
`invArr[goldIdx] = (implIdx, inv)` iff `rm.entries[implIdx] = .goldBit goldIdx inv`. -/
def invertBijectivePermRMap (rm : RMap) (numFlops : Nat) :
    Except String (Array (Nat × Bool)) := do
  let _ ← verifyBijectivePermRMap rm numFlops true
  let mut invArr : Array (Nat × Bool) := Array.replicate numFlops (0, false)
  for implIdx in [0:numFlops] do
    match rm.entries.getD implIdx .free with
    | .goldBit goldIdx inv =>
      invArr := invArr.set! goldIdx (implIdx, inv)
    | _ => .error s!"internal error: non-goldBit entry at {implIdx} after bijective check"
  .ok invArr

/-- Translate Gold state bit indices into Impl latch indices via a bijective `RMap`. -/
def goldLatchesToImplLatches (rm : RMap) (numFlops : Nat) (goldIdxs : Array Nat) :
    Except String (Array Nat) := do
  let invArr ← invertBijectivePermRMap rm numFlops
  let mut out : Array Nat := Array.mkEmpty goldIdxs.size
  for gIdx in goldIdxs do
    if gIdx >= numFlops then
      .error s!"goldLatchesToImplLatches: gold index {gIdx} >= {numFlops}"
    out := out.push (invArr[gIdx]!).1
  .ok out

-- Compile-time unit tests for `checkBijectivePermRMap`

/-! ## 2. Active-COI Slicer for `(gGold, gImpl, rm)` (`slicePairCoi`) -/

/-- Result of slicing a shard's active COI out of a full `(gGold, gImpl, rm)` pair. -/
structure SlicedShardPair where
  gGold : AigerSeq
  gImpl : AigerSeq
  rm : RMap
  /-- Number of requested next-state latch compare points. -/
  latchCount : Nat
  /-- Number of requested primary-output compare points. -/
  poCount : Nat
  /-- Total compare points (`latchCount + poCount`). -/
  comparePoints : Nat
  /-- `false` on the normal sequential shard path (always `false` for bijective `RMap`s);
      `true` only if an unowned impl latch aliased an owned gold latch in a non-bijective `RMap`. -/
  usedCombFallback : Bool
  deriving Repr

inductive SharedPiKey where
  | origPi (piIdx : Nat)
  | goldLatch (gIdx : Nat)
  | freeImplLatch (uIdx : Nat)
  deriving DecidableEq, Hashable, Repr, Inhabited

def dedupNatArray (xs : Array Nat) : Array Nat := Id.run do
  let mut seen : Std.HashSet Nat := {}
  let mut out : Array Nat := Array.mkEmpty xs.size
  for x in xs do
    if !seen.contains x then
      seen := seen.insert x
      out := out.push x
  return out

/-- Iterative post-order DFS over `src : AigerSeq` collecting only reachable non-const PIs,
reachable latches, and reachable AND gates (in topological post-order) from `rootLits`. -/
def collectActiveCoi (src : AigerSeq) (constPis : Std.HashMap Nat Bool)
    (rootLits : Array UInt32) : (Array Nat × Array Nat × Array Nat) := Id.run do
  let nI := src.I
  let nL := src.L
  let mut visited : Std.HashSet Nat := {}
  let mut usedPis : Array Nat := #[]
  let mut usedLatches : Array Nat := #[]
  let mut andOrder : Array Nat := #[]
  let mut stack : Array (Nat × Bool) := Array.mkEmpty (rootLits.size * 2)
  for lit in rootLits do
    let v := (lit >>> 1).toNat
    if v != 0 then
      stack := stack.push (v, false)
  while !stack.isEmpty do
    let (v, expanded) := stack.back!
    stack := stack.pop
    if v == 0 then
      continue
    if expanded then
      if v > nI + nL then
        andOrder := andOrder.push (v - (nI + nL + 1))
    else
      if visited.contains v then
        continue
      visited := visited.insert v
      if v ≤ nI then
        let piIdx := v - 1
        if !constPis.contains piIdx then
          usedPis := usedPis.push piIdx
      else if v ≤ nI + nL then
        let lIdx := v - (nI + 1)
        usedLatches := usedLatches.push lIdx
      else
        let aIdx := v - (nI + nL + 1)
        let (aLit, bLit) := src.ands.getD aIdx (0, 0)
        stack := stack.push (v, true)
        let vb := (bLit >>> 1).toNat
        let va := (aLit >>> 1).toNat
        if vb != 0 && !visited.contains vb then
          stack := stack.push (vb, false)
        if va != 0 && !visited.contains va then
          stack := stack.push (va, false)
  return (usedPis, usedLatches, andOrder)

def evalRemappedLit (varLit : Std.HashMap Nat Nat) (oldLit : UInt32) : Nat :=
  let v := (oldLit >>> 1).toNat
  let base := varLit.getD v 0
  if (oldLit &&& 1) == 1 then base ^^^ 1 else base

/-- Rebuild a structurally-hashed, constant-folded sub-AIG over `andOrder` with canonical
`(lo, hi)` (`lo ≤ hi`) AND operand ordering satisfying `AigerSeq.Wf`. -/
def rebuildAndsStrashed (src : AigerSeq) (newI newL : Nat)
    (initVarLit : Std.HashMap Nat Nat) (andOrder : Array Nat) :
    (Std.HashMap Nat Nat × Array (UInt32 × UInt32)) := Id.run do
  let nI := src.I
  let nL := src.L
  let mut varLit := initVarLit
  let mut newAnds : Array (UInt32 × UInt32) := Array.mkEmpty andOrder.size
  let mut strash : Std.HashMap (UInt32 × UInt32) Nat := {}
  for aIdx in andOrder do
    let oldV := nI + nL + 1 + aIdx
    let (aOld, bOld) := src.ands.getD aIdx (0, 0)
    let la := evalRemappedLit varLit aOld
    let lb := evalRemappedLit varLit bOld
    let mut resLit : Nat := 0
    if la == 0 || lb == 0 || la == (lb ^^^ 1) then
      resLit := 0
    else if la == 1 then
      resLit := lb
    else if lb == 1 || la == lb then
      resLit := la
    else
      let lo := if la ≤ lb then la else lb
      let hi := if la ≤ lb then lb else la
      let key : UInt32 × UInt32 := (UInt32.ofNat lo, UInt32.ofNat hi)
      match strash.get? key with
      | some hitLit => resLit := hitLit
      | none =>
        let lhsVar := newI + newL + 1 + newAnds.size
        let freshLit := 2 * lhsVar
        newAnds := newAnds.push key
        strash := strash.insert key freshLit
        resLit := freshLit
    varLit := varLit.insert oldV resLit
  return (varLit, newAnds)

/-- Slice ONLY the active cone-of-influence of `(latchIdxs, poIdxs)` out of a single Gold/Silicon
`(gGold, gImpl, rm)` pair.

- `latchIdxs` are Impl latch indices in `0 .. gImpl.L - 1` (each must be mapped to `.goldBit` or
  `.constVal` in `rm`, never `.free`).
- `poIdxs` are PO indices in `0 .. gImpl.O - 1`.
- All `rm.piConsts` are constant-folded directly into both sliced AIGs; any referenced unowned
  latch is promoted into the unified shared PI space.
- For every bijective `RMap` (and any non-aliasing `RMap`), emits a genuine sequential
  `(gGoldShard, gImplShard, rmShard)` pair with `L1 = latchIdxs.size` and `O = poIdxs.size`,
  compatible with both `cec_pair_fd_cli` (`gold.aig`, `impl.aig`, `rmap.bin`) and `cec_hyb_cli`
  (`miter.cec2`). -/
def slicePairCoi (gGold gImpl : AigerSeq) (rm : RMap)
    (latchIdxs poIdxs : Array Nat) : Except String SlicedShardPair := do
  if gGold.I != gImpl.I then
    .error s!"slicePairCoi: PI mismatch gGold.I={gGold.I} vs gImpl.I={gImpl.I}"
  if gGold.O != gImpl.O then
    .error s!"slicePairCoi: PO mismatch gGold.O={gGold.O} vs gImpl.O={gImpl.O}"
  if !checkRMapWf rm gGold.I gGold.L gImpl.L then
    .error (s!"slicePairCoi: checkRMapWf failed (I={gGold.I}, L0={gGold.L}, L1={gImpl.L}, " ++
      s!"entries={rm.entries.size})")

  let ownedImpl := dedupNatArray latchIdxs
  let selPos := dedupNatArray poIdxs
  if ownedImpl.isEmpty && selPos.isEmpty then
    .error "slicePairCoi: empty shard (both latchIdxs and poIdxs are empty)"

  let mut ownedImplPos : Std.HashMap Nat Nat := {}
  let mut ownedGold : Array Nat := #[]
  let mut ownedGoldPos : Std.HashMap Nat Nat := {}
  for k in [0:ownedImpl.size] do
    let u := ownedImpl[k]!
    if u >= gImpl.L then
      .error s!"slicePairCoi: latch index {u} >= gImpl.L={gImpl.L}"
    ownedImplPos := ownedImplPos.insert u k
    match rm.entries.getD u .free with
    | .goldBit gIdx _ =>
      if !ownedGoldPos.contains gIdx then
        ownedGoldPos := ownedGoldPos.insert gIdx ownedGold.size
        ownedGold := ownedGold.push gIdx
    | .constVal _ => pure ()
    | .free =>
      .error s!"slicePairCoi: requested impl latch {u} is .free in RMap (cannot form compare point)"
  for j in selPos do
    if j >= gImpl.O then
      .error s!"slicePairCoi: PO index {j} >= gImpl.O={gImpl.O}"

  let mut constPis : Std.HashMap Nat Bool := {}
  for (p, b) in rm.piConsts do
    constPis := constPis.insert p b

  -- Collect active roots in Gold and Impl
  let mut goldRoots : Array UInt32 := Array.mkEmpty (ownedGold.size + selPos.size)
  for gIdx in ownedGold do
    goldRoots := goldRoots.push (gGold.latchNext.getD gIdx 0)
  for j in selPos do
    goldRoots := goldRoots.push (gGold.outs.getD j 0)

  let mut implRoots : Array UInt32 := Array.mkEmpty (ownedImpl.size + selPos.size)
  for u in ownedImpl do
    implRoots := implRoots.push (gImpl.latchNext.getD u 0)
  for j in selPos do
    implRoots := implRoots.push (gImpl.outs.getD j 0)

  let (goldPis, goldLatches, goldAndOrder) := collectActiveCoi gGold constPis goldRoots
  let (implPis, implLatches, implAndOrder) := collectActiveCoi gImpl constPis implRoots

  -- Check if any unowned impl latch aliases an owned gold latch (impossible for bijective RMap)
  let mut hasNonBijAlias := false
  for u in implLatches do
    if !ownedImplPos.contains u then
      match rm.entries.getD u .free with
      | .goldBit gIdx _ =>
        if ownedGoldPos.contains gIdx then
          hasNonBijAlias := true
      | _ => pure ()

  if !hasNonBijAlias then
    -- Normal sequential shard path (`L1 = ownedImpl.size`, `L0 = ownedGold.size`, `O =
    -- selPos.size`)
    let mut sharedPis : Array SharedPiKey := #[]
    let mut sharedPiPos : Std.HashMap SharedPiKey Nat := {}
    let addSharedPi (key : SharedPiKey)
        (arr : Array SharedPiKey) (mp : Std.HashMap SharedPiKey Nat) :
        Array SharedPiKey × Std.HashMap SharedPiKey Nat :=
      if mp.contains key then (arr, mp)
      else (arr.push key, mp.insert key arr.size)

    for p in goldPis do
      let (a, m) := addSharedPi (.origPi p) sharedPis sharedPiPos
      sharedPis := a; sharedPiPos := m
    for p in implPis do
      let (a, m) := addSharedPi (.origPi p) sharedPis sharedPiPos
      sharedPis := a; sharedPiPos := m
    for gIdx in goldLatches do
      if !ownedGoldPos.contains gIdx then
        let (a, m) := addSharedPi (.goldLatch gIdx) sharedPis sharedPiPos
        sharedPis := a; sharedPiPos := m
    for u in implLatches do
      if !ownedImplPos.contains u then
        match rm.entries.getD u .free with
        | .goldBit gIdx _ =>
          let (a, m) := addSharedPi (.goldLatch gIdx) sharedPis sharedPiPos
          sharedPis := a; sharedPiPos := m
        | .free =>
          let (a, m) := addSharedPi (.freeImplLatch u) sharedPis sharedPiPos
          sharedPis := a; sharedPiPos := m
        | .constVal _ => pure ()

    let newI := sharedPis.size
    let newL0 := ownedGold.size
    let newL1 := ownedImpl.size
    let newO := selPos.size

    -- Build Gold shard variable map
    let mut goldVarLit : Std.HashMap Nat Nat := {}
    goldVarLit := goldVarLit.insert 0 0
    for (p, b) in rm.piConsts do
      goldVarLit := goldVarLit.insert (p + 1) (if b then 1 else 0)
    for slot in [0:sharedPis.size] do
      let lit := 2 * (slot + 1)
      match sharedPis[slot]! with
      | .origPi p => goldVarLit := goldVarLit.insert (p + 1) lit
      | .goldLatch gIdx => goldVarLit := goldVarLit.insert (gGold.I + 1 + gIdx) lit
      | .freeImplLatch _ => pure ()
    for k in [0:newL0] do
      let gIdx := ownedGold[k]!
      goldVarLit := goldVarLit.insert (gGold.I + 1 + gIdx) (2 * (newI + 1 + k))

    let (goldVarLit2, goldNewAnds) :=
      rebuildAndsStrashed gGold newI newL0 goldVarLit goldAndOrder

    let mut goldLatchNext : Array UInt32 := Array.mkEmpty newL0
    for gIdx in ownedGold do
      goldLatchNext := goldLatchNext.push
        (UInt32.ofNat (evalRemappedLit goldVarLit2 (gGold.latchNext.getD gIdx 0)))
    let mut goldOuts : Array UInt32 := Array.mkEmpty newO
    for j in selPos do
      goldOuts := goldOuts.push
        (UInt32.ofNat (evalRemappedLit goldVarLit2 (gGold.outs.getD j 0)))

    -- Build Impl shard variable map
    let mut implVarLit : Std.HashMap Nat Nat := {}
    implVarLit := implVarLit.insert 0 0
    for (p, b) in rm.piConsts do
      implVarLit := implVarLit.insert (p + 1) (if b then 1 else 0)
    for slot in [0:sharedPis.size] do
      let lit := 2 * (slot + 1)
      match sharedPis[slot]! with
      | .origPi p => implVarLit := implVarLit.insert (p + 1) lit
      | .freeImplLatch u => implVarLit := implVarLit.insert (gImpl.I + 1 + u) lit
      | .goldLatch _ => pure ()
    for k in [0:newL1] do
      let u := ownedImpl[k]!
      implVarLit := implVarLit.insert (gImpl.I + 1 + u) (2 * (newI + 1 + k))
    for u in implLatches do
      if !ownedImplPos.contains u then
        match rm.entries.getD u .free with
        | .constVal b =>
          implVarLit := implVarLit.insert (gImpl.I + 1 + u) (if b then 1 else 0)
        | .goldBit gIdx inv =>
          let slot := sharedPiPos.get! (.goldLatch gIdx)
          let lit := (2 * (slot + 1)) ^^^ (if inv then 1 else 0)
          implVarLit := implVarLit.insert (gImpl.I + 1 + u) lit
        | .free => pure ()

    let (implVarLit2, implNewAnds) :=
      rebuildAndsStrashed gImpl newI newL1 implVarLit implAndOrder

    let mut implLatchNext : Array UInt32 := Array.mkEmpty newL1
    for u in ownedImpl do
      implLatchNext := implLatchNext.push
        (UInt32.ofNat (evalRemappedLit implVarLit2 (gImpl.latchNext.getD u 0)))
    let mut implOuts : Array UInt32 := Array.mkEmpty newO
    for j in selPos do
      implOuts := implOuts.push
        (UInt32.ofNat (evalRemappedLit implVarLit2 (gImpl.outs.getD j 0)))

    let mut rmEntries : Array RMapEntry := Array.mkEmpty newL1
    for u in ownedImpl do
      match rm.entries.getD u .free with
      | .goldBit gIdx inv =>
        rmEntries := rmEntries.push (.goldBit (ownedGoldPos.get! gIdx) inv)
      | .constVal b =>
        rmEntries := rmEntries.push (.constVal b)
      | .free =>
        .error s!"internal error: unexpected .free on owned impl latch {u}"

    let gGoldShard : AigerSeq :=
      { I := newI, L := newL0, O := newO, A := goldNewAnds.size
      , latchNext := goldLatchNext
      , latchReset := Array.replicate newL0 .undef
      , outs := goldOuts
      , ands := goldNewAnds }
    let gImplShard : AigerSeq :=
      { I := newI, L := newL1, O := newO, A := implNewAnds.size
      , latchNext := implLatchNext
      , latchReset := Array.replicate newL1 .undef
      , outs := implOuts
      , ands := implNewAnds }
    let rmShard : RMap := { entries := rmEntries, piConsts := [] }
    if !checkRMapWf rmShard gGoldShard.I gGoldShard.L gImplShard.L then
      .error "slicePairCoi: internal checkRMapWf failed on sliced shard"
    return {
      gGold := gGoldShard
      gImpl := gImplShard
      rm := rmShard
      latchCount := newL1
      poCount := newO
      comparePoints := newL1 + newO
      usedCombFallback := false
    }
  else
    -- Non-bijective alias fallback: promote ALL referenced latches to shared PIs and compare
    -- every next-state + PO as primary outputs (`L = 0`, `O = ownedImpl.size + selPos.size`).
    let mut sharedPis : Array SharedPiKey := #[]
    let mut sharedPiPos : Std.HashMap SharedPiKey Nat := {}
    let addSharedPi (key : SharedPiKey)
        (arr : Array SharedPiKey) (mp : Std.HashMap SharedPiKey Nat) :
        Array SharedPiKey × Std.HashMap SharedPiKey Nat :=
      if mp.contains key then (arr, mp)
      else (arr.push key, mp.insert key arr.size)

    for p in goldPis do
      let (a, m) := addSharedPi (.origPi p) sharedPis sharedPiPos
      sharedPis := a; sharedPiPos := m
    for p in implPis do
      let (a, m) := addSharedPi (.origPi p) sharedPis sharedPiPos
      sharedPis := a; sharedPiPos := m
    for gIdx in goldLatches do
      let (a, m) := addSharedPi (.goldLatch gIdx) sharedPis sharedPiPos
      sharedPis := a; sharedPiPos := m
    for u in implLatches do
      match rm.entries.getD u .free with
      | .goldBit gIdx _ =>
        let (a, m) := addSharedPi (.goldLatch gIdx) sharedPis sharedPiPos
        sharedPis := a; sharedPiPos := m
      | .free =>
        let (a, m) := addSharedPi (.freeImplLatch u) sharedPis sharedPiPos
        sharedPis := a; sharedPiPos := m
      | .constVal _ => pure ()

    let newI := sharedPis.size
    let totalO := ownedImpl.size + selPos.size

    let mut goldVarLit : Std.HashMap Nat Nat := {}
    goldVarLit := goldVarLit.insert 0 0
    for (p, b) in rm.piConsts do
      goldVarLit := goldVarLit.insert (p + 1) (if b then 1 else 0)
    for slot in [0:sharedPis.size] do
      let lit := 2 * (slot + 1)
      match sharedPis[slot]! with
      | .origPi p => goldVarLit := goldVarLit.insert (p + 1) lit
      | .goldLatch gIdx => goldVarLit := goldVarLit.insert (gGold.I + 1 + gIdx) lit
      | .freeImplLatch _ => pure ()
    let (goldVarLit2, goldNewAnds) :=
      rebuildAndsStrashed gGold newI 0 goldVarLit goldAndOrder

    let mut implVarLit : Std.HashMap Nat Nat := {}
    implVarLit := implVarLit.insert 0 0
    for (p, b) in rm.piConsts do
      implVarLit := implVarLit.insert (p + 1) (if b then 1 else 0)
    for slot in [0:sharedPis.size] do
      let lit := 2 * (slot + 1)
      match sharedPis[slot]! with
      | .origPi p => implVarLit := implVarLit.insert (p + 1) lit
      | .freeImplLatch u => implVarLit := implVarLit.insert (gImpl.I + 1 + u) lit
      | .goldLatch _ => pure ()
    for u in implLatches do
      match rm.entries.getD u .free with
      | .constVal b =>
        implVarLit := implVarLit.insert (gImpl.I + 1 + u) (if b then 1 else 0)
      | .goldBit gIdx inv =>
        let slot := sharedPiPos.get! (.goldLatch gIdx)
        implVarLit :=
          implVarLit.insert (gImpl.I + 1 + u) ((2 * (slot + 1)) ^^^ (if inv then 1 else 0))
      | .free => pure ()
    let (implVarLit2, implNewAnds) :=
      rebuildAndsStrashed gImpl newI 0 implVarLit implAndOrder

    let mut goldOuts : Array UInt32 := Array.mkEmpty totalO
    let mut implOuts : Array UInt32 := Array.mkEmpty totalO
    for u in ownedImpl do
      let gLit : Nat :=
        match rm.entries.getD u .free with
        | .goldBit gIdx inv =>
          (evalRemappedLit goldVarLit2 (gGold.latchNext.getD gIdx 0)) ^^^ (if inv then 1 else 0)
        | .constVal b => if b then 1 else 0
        | .free => 0
      goldOuts := goldOuts.push (UInt32.ofNat gLit)
      implOuts :=
        implOuts.push (UInt32.ofNat (evalRemappedLit implVarLit2 (gImpl.latchNext.getD u 0)))
    for j in selPos do
      goldOuts := goldOuts.push (UInt32.ofNat (evalRemappedLit goldVarLit2 (gGold.outs.getD j 0)))
      implOuts := implOuts.push (UInt32.ofNat (evalRemappedLit implVarLit2 (gImpl.outs.getD j 0)))

    let gGoldShard : AigerSeq :=
      { I := newI, L := 0, O := totalO, A := goldNewAnds.size
      , latchNext := #[], latchReset := #[], outs := goldOuts, ands := goldNewAnds }
    let gImplShard : AigerSeq :=
      { I := newI, L := 0, O := totalO, A := implNewAnds.size
      , latchNext := #[], latchReset := #[], outs := implOuts, ands := implNewAnds }
    return {
      gGold := gGoldShard
      gImpl := gImplShard
      rm := { entries := #[], piConsts := [] }
      latchCount := ownedImpl.size
      poCount := selPos.size
      comparePoints := totalO
      usedCombFallback := true
    }

-- Compile-time unit test for `slicePairCoi`:
-- 2 PIs (p0, p1 with p1=1 const), 2 latches (l0, l1 where impl swaps+inverts l1):
-- Gold: l0' = p0 & l0, l1' = (p1 & l1) = l1, out0 = l0 ^ l1 (here just l0 & l1)
-- Impl: u0 maps to goldBit 1 true (so u0 = ~l1), u1 maps to goldBit 0 false (so u1 = l0)
--       u0' = ~l1' = u0, u1' = p0 & u1, out0 = u1 & (~u0)
def testGoldSeq : AigerSeq :=
  { I := 2, L := 2, O := 1, A := 3
  , latchNext := #[10, 12] -- and0 = p0(2) & l0(6), and1 = p1(4) & l1(8)
  , latchReset := #[.undef, .undef]
  , outs := #[14]          -- and2 = l0(6) & l1(8)
  , ands := #[(2, 6), (4, 8), (6, 8)] }

def testImplSeq : AigerSeq :=
  { I := 2, L := 2, O := 1, A := 2
  , latchNext := #[6, 10]  -- u0' = u0(6); and0 = p0(2) & u1(8)
  , latchReset := #[.undef, .undef]
  , outs := #[12]          -- and1 = (~u0)(7) & u1(8)
  , ands := #[(2, 8), (7, 8)] }

def testSwapRMap : RMap :=
  { entries := #[.goldBit 1 true, .goldBit 0 false]
  , piConsts := [(1, true)] }


/-- Slice ONLY the active combinational cone-of-influence of a subset of primary outputs `poIdxs`
out of `(gGold, gImpl, rm)` (`L = 0`, `O = poIdxs.size`, `rm.entries = #[]`), promoting every
referenced PI and state latch into the unified shared PI space (with `rm` inversions and
`rm.piConsts` / `.constVal` constant-folded). Ideal for 100% external PO CEC shards. -/
def slicePairPoCoi (gGold gImpl : AigerSeq) (rm : RMap) (poIdxs : Array Nat) :
    Except String SlicedShardPair :=
  slicePairCoi gGold gImpl rm #[] poIdxs

/-- Slice ONLY the active COI of primary outputs selected by a Boolean mask `poMask`
(`poMask[j] = true`). -/
def slicePairPoCoiByMask (gGold gImpl : AigerSeq) (rm : RMap) (poMask : Array Bool) :
    Except String SlicedShardPair := do
  let mut idxs : Array Nat := #[]
  for j in [0:min gImpl.O poMask.size] do
    if poMask[j]! then
      idxs := idxs.push j
  if idxs.isEmpty then
    .error "slicePairPoCoiByMask: mask selected 0 primary outputs"
  slicePairPoCoi gGold gImpl rm idxs

/-- Slice ONLY the active COI of primary outputs whose names in `poNames` satisfy `pred`. -/
def slicePairPoCoiByName (gGold gImpl : AigerSeq) (rm : RMap)
    (poNames : Array String) (pred : String → Bool) :
    Except String SlicedShardPair := do
  if poNames.size != gImpl.O then
    .error s!"slicePairPoCoiByName: poNames.size={poNames.size} != gImpl.O={gImpl.O}"
  let mut idxs : Array Nat := #[]
  for j in [0:poNames.size] do
    if pred poNames[j]! then
      idxs := idxs.push j
  if idxs.isEmpty then
    .error "slicePairPoCoiByName: predicate matched 0 primary outputs"
  slicePairPoCoi gGold gImpl rm idxs


/-! ## 3. Parallel COI-Sharded Native CEC Engine (`runCecShardsParallel`) -/

/-- Native CEC solver backend selected per shard. -/
inductive ShardSolverBackend where
  /-- Verified front-door binary AIGER+RMAP1 checker (`cec_pair_fd_cli`, fallback `cec_pair_cli`),
      with automatic `cec_sweep_gen` hint generation if unguided check is undecided. -/
  | pairFd
  /-- Hybrid ARiSCA algebraic cut checker (`cec_hyb_gen --art-cut` + `cec_hyb_cli`). -/
  | hybArtCut (noPreArtSweep : Bool := true)
  deriving DecidableEq, Repr, Inhabited

def ShardSolverBackend.label : ShardSolverBackend → String
  | .pairFd => "cec_pair_fd_cli"
  | .hybArtCut true => "cec_hyb_cli --art-cut --no-pre-art-sweep"
  | .hybArtCut false => "cec_hyb_cli --art-cut"

/-- Specification of one named COI shard inside a parallel Native CEC batch. -/
structure CecShardSpec where
  name : String
  /-- Subset of Impl next-state latch indices (`0 .. gImpl.L - 1`) to verify. -/
  latchIdxs : Array Nat := #[]
  /-- Subset of primary-output indices (`0 .. gImpl.O - 1`) to verify. -/
  poIdxs : Array Nat := #[]
  /-- Native solver backend (`pairFd` or `hybArtCut`). -/
  backend : ShardSolverBackend := .pairFd
  /-- Expected return code (`20` = EQUIVALENT, `10` = COUNTEREXAMPLE). -/
  expectedRc : Nat := 20
  /-- Generate `cec_sweep_gen` hints before the first `cec_pair_fd_cli` run. -/
  sweepFirst : Bool := false
  /-- Optional per-shard `--work-mb` arena override. -/
  workMb? : Option Nat := none
  /-- Free-form notes propagated to the JSON report. -/
  notes : String := ""
  deriving Repr, Inhabited

/-- Construct a PO-only `CecShardSpec` (`latchIdxs := #[]`) for `runCecShardsParallel` using
`slicePairPoCoi` semantics. -/
def buildPoShard (name : String) (poIdxs : Array Nat)
    (backend : ShardSolverBackend := .pairFd)
    (expectedRc : Nat := 20) (sweepFirst : Bool := false)
    (workMb? : Option Nat := none) (notes : String := "") : CecShardSpec :=
  { name := name
  , latchIdxs := #[]
  , poIdxs := poIdxs
  , backend := backend
  , expectedRc := expectedRc
  , sweepFirst := sweepFirst
  , workMb? := workMb?
  , notes := notes }

/-- Construct a PO-only `CecShardSpec` selecting all PO indices whose name in `poNames` satisfies
`pred` (rejecting empty matches to prevent silent zero-output shards). -/
def buildPoShardByName (name : String) (poNames : Array String) (pred : String → Bool)
    (backend : ShardSolverBackend := .pairFd)
    (expectedRc : Nat := 20) (sweepFirst : Bool := false)
    (workMb? : Option Nat := none) (notes : String := "") : Except String CecShardSpec := do
  let mut idxs : Array Nat := #[]
  for j in [0:poNames.size] do
    if pred poNames[j]! then
      idxs := idxs.push j
  if idxs.isEmpty then
    .error s!"buildPoShardByName `{name}`: predicate matched 0 outputs out of {poNames.size}"
  .ok (buildPoShard name idxs backend expectedRc sweepFirst workMb? notes)

/-- Partition `poNames` into named PO-only `CecShardSpec`s (`(shardName, pred, notes)`), returning
`(shards, uncoveredPoIdxs)` so callers can assert `uncoveredPoIdxs.isEmpty` for 100% PO coverage. -/
def buildNamedPoShards (poNames : Array String)
    (groups : Array (String × (String → Bool) × String))
    (backend : ShardSolverBackend := .pairFd) :
    Except String (Array CecShardSpec × Array Nat) := do
  let mut covered : Array Bool := Array.replicate poNames.size false
  let mut shards : Array CecShardSpec := Array.mkEmpty groups.size
  for (nm, pred, notes) in groups do
    let sh ← buildPoShardByName nm poNames pred backend 20 false none notes
    for j in sh.poIdxs do
      covered := covered.set! j true
    shards := shards.push sh
  let mut uncovered : Array Nat := #[]
  for j in [0:poNames.size] do
    if !covered[j]! then
      uncovered := uncovered.push j
  .ok (shards, uncovered)


/-- Execution configuration for `runCecShardsParallel`. -/
structure ParallelCecOpts where
  /-- Maximum number of concurrent native CEC subprocesses dispatched via `IO.Process.spawn`
      (defaults to `16` for 16-way parallel COI sharding; alias for `maxWorkers`). -/
  maxJobs : Nat := 16
  /-- Maximum number of concurrent worker threads / native CEC binaries (`16`-way default;
      takes precedence if explicitly overridden from `16`, while preserving `{ maxJobs := k }`). -/
  maxWorkers : Nat := 16
  /-- Primary front-door AIGER+RMAP1 checker (`cec_pair_fd_cli`). -/
  pairFdBin : String := "../lean_proof_q/native_cec/ram_bin/cec_pair_fd_cli"
  /-- Fallback front-door checker (`cec_pair_cli`) if `pairFdBin` is absent. -/
  pairCliFallbackBin : String := "./native_cec/bin/cec_pair_cli"
  /-- Hint sweeper for `pairFd` (`cec_sweep_gen`). -/
  sweepGenBin : String := "./native_cec/bin/cec_sweep_gen"
  /-- ARiSCA hybrid hint generator (`cec_hyb_gen`). -/
  hybGenBin : String := "./native_cec/bin/cec_hyb_gen"
  /-- ARiSCA hybrid checker (`cec_hyb_cli`). -/
  hybCliBin : String := "./native_cec/bin/cec_hyb_cli"
  /-- Standalone `CEC2` checker fallback (`cec_cli`). -/
  cec2CliBin : String := "./native_cec/bin/cec_cli"
  /-- Default `--work-mb` for `cec_pair_fd_cli`. -/
  defaultWorkMb : Nat := 128
  /-- Default `--work-mb` for `cec_hyb_cli`. -/
  hybWorkMb : Nat := 1024
  /-- Optional persistent work directory for emitted shard `.aig`/`.rmap`/`.cec2`/`.ceh2` files.
      If `none`, runs inside a fresh temporary directory via `IO.FS.withTempDir`. -/
  workDir? : Option String := none
  /-- Optional path to write the complete JSON summary report. -/
  summaryJsonPath? : Option String := none
  /-- If `true`, enforces `checkBijectivePermRMap rm gImpl.L == true` before launching shards. -/
  requireBijectiveRMap : Bool := false
  /-- Print per-shard progress lines as shards complete. -/
  verbose : Bool := true
  deriving Repr, Inhabited

/-- Effective bounded concurrency (`≥ 1`) for `runCecShardsParallel`. -/
def ParallelCecOpts.effectiveWorkers (opts : ParallelCecOpts) : Nat :=
  let w :=
    if opts.maxWorkers != 16 then opts.maxWorkers
    else if opts.maxJobs != 16 then opts.maxJobs
    else 16
  max 1 w

/-- Helper setting both `maxJobs` and `maxWorkers` (e.g. `withMaxWorkers 16`). -/
def ParallelCecOpts.withMaxWorkers (opts : ParallelCecOpts) (n : Nat) : ParallelCecOpts :=
  { opts with maxJobs := n, maxWorkers := n }

/-- Structured execution outcome for a single COI shard. -/
structure ShardCecResult where
  name : String
  backend : String
  runnerUsed : String
  expectedRc : Nat
  actualRc : Nat
  verdict : String
  passed : Bool
  latches : Nat
  pos : Nat
  comparePoints : Nat
  shardPis : Nat
  goldAnds : Nat
  implAnds : Nat
  usedCombFallback : Bool
  sliceMs : Nat
  sweepMs : Nat
  checkerMs : Nat
  wallMs : Nat
  solverInternalMs : String
  rssKib : Nat
  notes : String
  outputSnippet : String
  deriving Repr, Inhabited

/-- Aggregate outcome for an entire `runCecShardsParallel` invocation. -/
structure ParallelCecSummary where
  totalShards : Nat
  passedShards : Nat
  failedShards : Nat
  allPassed : Bool
  maxJobs : Nat
  totalLatches : Nat
  totalPos : Nat
  totalComparePoints : Nat
  totalWallMs : Nat
  sumShardWallMs : Nat
  maxRssKib : Nat
  bijectiveRMapChecked : Bool
  shards : Array ShardCecResult
  deriving Repr, Inhabited

def shardResultToJson (r : ShardCecResult) : Json :=
  Json.mkObj
    [ ("name", Json.str r.name)
    , ("backend", Json.str r.backend)
    , ("runner_used", Json.str r.runnerUsed)
    , ("expected_rc", Json.num r.expectedRc)
    , ("actual_rc", Json.num r.actualRc)
    , ("verdict", Json.str r.verdict)
    , ("passed", Json.bool r.passed)
    , ("latches", Json.num r.latches)
    , ("pos", Json.num r.pos)
    , ("compare_points", Json.num r.comparePoints)
    , ("shard_pis", Json.num r.shardPis)
    , ("gold_ands", Json.num r.goldAnds)
    , ("impl_ands", Json.num r.implAnds)
    , ("used_comb_fallback", Json.bool r.usedCombFallback)
    , ("slice_ms", Json.num r.sliceMs)
    , ("sweep_ms", Json.num r.sweepMs)
    , ("checker_ms", Json.num r.checkerMs)
    , ("wall_ms", Json.num r.wallMs)
    , ("solver_internal_ms", Json.str r.solverInternalMs)
    , ("rss_kib", Json.num r.rssKib)
    , ("notes", Json.str r.notes)
    , ("output_snippet", Json.str r.outputSnippet) ]

def parallelSummaryToJson (s : ParallelCecSummary) : Json :=
  Json.mkObj
    [ ("total_shards", Json.num s.totalShards)
    , ("passed_shards", Json.num s.passedShards)
    , ("failed_shards", Json.num s.failedShards)
    , ("all_passed", Json.bool s.allPassed)
    , ("max_jobs", Json.num s.maxJobs)
    , ("total_latches", Json.num s.totalLatches)
    , ("total_pos", Json.num s.totalPos)
    , ("total_compare_points", Json.num s.totalComparePoints)
    , ("total_wall_ms", Json.num s.totalWallMs)
    , ("sum_shard_wall_ms", Json.num s.sumShardWallMs)
    , ("max_rss_kib", Json.num s.maxRssKib)
    , ("bijective_rmap_checked", Json.bool s.bijectiveRMapChecked)
    , ("shards", Json.arr (s.shards.map shardResultToJson)) ]

def sanitizeFileTag (s : String) : String :=
  String.ofList <| s.toList.map fun c =>
    if c.isAlphanum || c == '_' || c == '-' then c else '_'

/-- Spawn a child process directly via `IO.Process.spawn`, draining stdout on a dedicated task
while reading stderr so pipes never deadlock, returning `(exitCode, wallMs, stdout, stderr)`. -/
def spawnAndCapture (cmd : String) (args : Array String) :
    IO (UInt32 × Nat × String × String) := do
  let t0 ← IO.monoMsNow
  let child ← IO.Process.spawn
    { cmd := cmd
    , args := args
    , stdin := .null
    , stdout := .piped
    , stderr := .piped }
  let stdoutTask ← IO.asTask child.stdout.readToEnd Task.Priority.dedicated
  let stderr ← child.stderr.readToEnd
  let rc ← child.wait
  let stdout ← IO.ofExcept stdoutTask.get
  let t1 ← IO.monoMsNow
  return (rc, t1 - t0, stdout, stderr)

def parseNativeMetrics (rc : UInt32) (combined : String) : (String × String × Nat) := Id.run do
  let mut verdict :=
    if rc == 20 then "EQUIVALENT"
    else if rc == 10 then "COUNTEREXAMPLE"
    else s!"RC_{rc}"
  let mut timeMs := "?"
  let mut rssKib : Nat := 0
  for rawLine in combined.splitOn "\n" do
    let line := rawLine.trimAscii.toString
    if line == "s EQUIVALENT" then verdict := "EQUIVALENT"
    else if line == "s COUNTEREXAMPLE" then verdict := "COUNTEREXAMPLE"
    for rawTok in line.splitOn " " do
      let tok := rawTok.trimAscii.toString
      if tok.startsWith "time_ms=" then
        timeMs := (tok.drop 8).toString
      else if tok.startsWith "rss_kib=" then
        rssKib := (tok.drop 8).toString.toNat?.getD rssKib
      else if tok == "EQUIVALENT" || tok == "COUNTEREXAMPLE" || tok == "UNDECIDED" then
        verdict := tok
  return (verdict, timeMs, rssKib)

def runSingleShard (opts : ParallelCecOpts) (pairBin : String)
    (workRoot : System.FilePath) (shardIdx : Nat)
    (gGold gImpl : AigerSeq) (rm : RMap) (spec : CecShardSpec) : IO ShardCecResult := do
  let tAll0 ← IO.monoMsNow
  let tSlice0 ← IO.monoMsNow
  let sp ← IO.ofExcept (slicePairCoi gGold gImpl rm spec.latchIdxs spec.poIdxs)
  let tSlice1 ← IO.monoMsNow
  let sliceMs := tSlice1 - tSlice0

  let tag := s!"s{shardIdx}_{sanitizeFileTag spec.name}"
  let sDir := workRoot / tag
  IO.FS.createDirAll sDir

  let goldPath := sDir / "gold.aig"
  let implPath := sDir / "impl.aig"
  let rmapPath := sDir / "rmap.bin"
  let cec2Path := sDir / "miter.cec2"
  let ceh2Path := sDir / "hints.ceh2"

  IO.FS.writeBinFile goldPath (fastEncodeAigerSeqBA sp.gGold)
  IO.FS.writeBinFile implPath (fastEncodeAigerSeqBA sp.gImpl)
  IO.FS.writeBinFile rmapPath (fastEncodeRMapBA sp.rm)

  let mut sweepMs : Nat := 0
  let mut checkerMs : Nat := 0
  let mut rc : UInt32 := 0
  let mut runnerUsed : String := ""
  let mut combinedOut : String := ""

  match spec.backend with
  | .pairFd =>
    let wMb := spec.workMb?.getD opts.defaultWorkMb
    let needSweepFirst := spec.sweepFirst || spec.expectedRc == 10
    if !needSweepFirst then
      let (rc1, ms1, o1, e1) ← spawnAndCapture pairBin
        #[goldPath.toString, implPath.toString, rmapPath.toString, "-", "--work-mb", toString wMb]
      rc := rc1
      checkerMs := ms1
      runnerUsed := s!"{pairBin}(-)"
      combinedOut := o1 ++ "\n" ++ e1
    if needSweepFirst || (rc != 20 && rc != 10) then
      let some prob := fastBuildStepMiterProb sp.gGold sp.gImpl sp.rm
        | throw <| IO.userError s!"[{spec.name}] fastBuildStepMiterProb failed on sliced shard"
      IO.FS.writeBinFile cec2Path (fastEncodeCecProbBA prob)
      let (swRc, swMs, swO, swE) ← spawnAndCapture opts.sweepGenBin
        #[cec2Path.toString, ceh2Path.toString, "-q"]
      sweepMs := swMs
      if swRc != 0 then
        throw <| IO.userError s!"[{spec.name}] cec_sweep_gen failed rc={swRc}: {swO} {swE}"
      let (rc2, ms2, o2, e2) ← spawnAndCapture pairBin
        #[goldPath.toString, implPath.toString, rmapPath.toString, ceh2Path.toString,
          "--work-mb", toString wMb]
      rc := rc2
      checkerMs := checkerMs + ms2
      runnerUsed := s!"{pairBin}(sweep)"
      combinedOut := o2 ++ "\n" ++ e2
      if rc != 20 && rc != 10 && wMb < 512 then
        let (rc3, ms3, o3, e3) ← spawnAndCapture pairBin
          #[goldPath.toString, implPath.toString, rmapPath.toString, ceh2Path.toString,
            "--work-mb", "512"]
        rc := rc3
        checkerMs := checkerMs + ms3
        runnerUsed := s!"{pairBin}(sweep,512MB)"
        combinedOut := o3 ++ "\n" ++ e3
      if rc != 20 && rc != 10 then
        let (rc4, ms4, o4, e4) ← spawnAndCapture opts.cec2CliBin
          #[cec2Path.toString, ceh2Path.toString, "--work-mb", "512"]
        rc := rc4
        checkerMs := checkerMs + ms4
        runnerUsed := s!"{opts.cec2CliBin}(sweep,512MB)"
        combinedOut := o4 ++ "\n" ++ e4
  | .hybArtCut noPreArtSweep =>
    let wMb := spec.workMb?.getD opts.hybWorkMb
    let some prob := fastBuildStepMiterProb sp.gGold sp.gImpl sp.rm
      | throw <| IO.userError s!"[{spec.name}] fastBuildStepMiterProb failed on sliced hyb shard"
    IO.FS.writeBinFile cec2Path (fastEncodeCecProbBA prob)
    let genArgs : Array String :=
      if spec.expectedRc == 10 then
        #[cec2Path.toString, ceh2Path.toString]
      else if noPreArtSweep then
        #["--art-cut", "--no-pre-art-sweep", cec2Path.toString, ceh2Path.toString]
      else
        #["--art-cut", cec2Path.toString, ceh2Path.toString]
    let (swRc, swMs, swO, swE) ← spawnAndCapture opts.hybGenBin genArgs
    sweepMs := swMs
    if swRc != 0 then
      throw <| IO.userError s!"[{spec.name}] cec_hyb_gen failed rc={swRc}: {swO} {swE}"
    let (rc1, ms1, o1, e1) ← spawnAndCapture opts.hybCliBin
      #["--work-mb", toString wMb, cec2Path.toString, ceh2Path.toString]
    rc := rc1
    checkerMs := ms1
    runnerUsed := s!"{opts.hybCliBin}(art-cut)"
    combinedOut := o1 ++ "\n" ++ e1

  let tAll1 ← IO.monoMsNow
  let (verdict, solverMs, rssKib) := parseNativeMetrics rc combinedOut
  let passed := rc.toNat == spec.expectedRc
  let snippet := (combinedOut.trimAscii.toString.take 240).toString
  return {
    name := spec.name
    backend := spec.backend.label
    runnerUsed := runnerUsed
    expectedRc := spec.expectedRc
    actualRc := rc.toNat
    verdict := verdict
    passed := passed
    latches := sp.latchCount
    pos := sp.poCount
    comparePoints := sp.comparePoints
    shardPis := sp.gImpl.I
    goldAnds := sp.gGold.A
    implAnds := sp.gImpl.A
    usedCombFallback := sp.usedCombFallback
    sliceMs := sliceMs
    sweepMs := sweepMs
    checkerMs := checkerMs
    wallMs := tAll1 - tAll0
    solverInternalMs := solverMs
    rssKib := rssKib
    notes := spec.notes
    outputSnippet := snippet
  }

/-- Slice only the active COI of each shard in `shards` out of `(gGold, gImpl, rm)` and dispatch
up to `opts.maxJobs` (default `8`) native CEC binaries concurrently via `IO.Process.spawn`,
returning ordered per-shard results, aggregate timings/RSS, and optional JSON report output. -/
def runCecShardsParallel (opts : ParallelCecOpts)
    (gGold gImpl : AigerSeq) (rm : RMap) (shards : Array CecShardSpec) :
    IO ParallelCecSummary := do
  let tTotal0 ← IO.monoMsNow
  if gGold.I != gImpl.I || gGold.O != gImpl.O then
    throw <| IO.userError
      (s!"runCecShardsParallel: I/O mismatch gold=({gGold.I},{gGold.L},{gGold.O}) " ++
        s!"impl=({gImpl.I},{gImpl.L},{gImpl.O})")
  if !checkRMapWf rm gGold.I gGold.L gImpl.L then
    throw <| IO.userError
      s!"runCecShardsParallel: checkRMapWf failed (I={gGold.I}, L0={gGold.L}, L1={gImpl.L})"
  if opts.requireBijectiveRMap then
    let _ ← IO.ofExcept (verifyBijectivePermRMap rm gImpl.L true)

  let pairFdResolved ← resolveNativeCecBin "cec_pair_fd_cli" opts.pairFdBin
  let pairCliResolved ← resolveNativeCecBin "cec_pair_cli" opts.pairCliFallbackBin
  let sweepGenResolved ← resolveNativeCecBin "cec_sweep_gen" opts.sweepGenBin
  let hybGenResolved ← resolveNativeCecBin "cec_hyb_gen" opts.hybGenBin
  let hybCliResolved ← resolveNativeCecBin "cec_hyb_cli" opts.hybCliBin
  let cec2CliResolved ← resolveNativeCecBin "cec_cli" opts.cec2CliBin
  let opts : ParallelCecOpts :=
    { opts with
      pairFdBin := pairFdResolved
      pairCliFallbackBin := pairCliResolved
      sweepGenBin := sweepGenResolved
      hybGenBin := hybGenResolved
      hybCliBin := hybCliResolved
      cec2CliBin := cec2CliResolved }
  let pairBin ← do
    if ← System.FilePath.pathExists opts.pairFdBin then
      pure opts.pairFdBin
    else if ← System.FilePath.pathExists opts.pairCliFallbackBin then
      pure opts.pairCliFallbackBin
    else
      throw <| IO.userError s!"neither `{opts.pairFdBin}` nor `{opts.pairCliFallbackBin}` exists"

  let runInWorkDir (workRoot : System.FilePath) : IO (Array ShardCecResult) := do
    IO.FS.createDirAll workRoot
    if shards.isEmpty then
      return #[]
    let maxW := opts.effectiveWorkers
    let nWorkers := min maxW shards.size
    let nextIdxMu ← Std.Mutex.new (0 : Nat)
    let resultsMu ← Std.Mutex.new (Array.replicate shards.size (none : Option ShardCecResult))
    let printMu ← Std.Mutex.new ()

    let workerLoop : IO Unit := do
      let mut keepGoing := true
      while keepGoing do
        let idx ← nextIdxMu.atomically do
          let cur ← get
          if cur < shards.size then
            set (cur + 1)
            pure (some cur)
          else
            pure none
        match idx with
        | none => keepGoing := false
        | some i =>
          let spec := shards[i]!
          let res ← runSingleShard opts pairBin workRoot i gGold gImpl rm spec
          resultsMu.atomically do
            let arr ← get
            set (arr.set! i (some res))
          if opts.verbose then
            printMu.atomically do
              let tag := if res.passed then "PASS" else "FAIL"
              IO.println (
                s!"[{tag}] shard {i + 1}/{shards.size} `{res.name}` [{res.backend}] " ++
                  s!"rc={res.actualRc} {res.verdict} (exp {res.expectedRc}) L={res.latches} " ++
                  s!"PO={res.pos} PI={res.shardPis} A=({res.goldAnds},{res.implAnds}) " ++
                  s!"slice={res.sliceMs}ms sweep={res.sweepMs}ms chk={res.checkerMs}ms " ++
                  s!"wall={res.wallMs}ms rss={res.rssKib}KiB")

    let mut tasks : Array (Task (Except IO.Error Unit)) := Array.mkEmpty nWorkers
    for _ in [0:nWorkers] do
      let t ← IO.asTask workerLoop Task.Priority.dedicated
      tasks := tasks.push t
    for t in tasks do
      IO.ofExcept t.get

    let optArr ← resultsMu.atomically get
    let mut out : Array ShardCecResult := Array.mkEmpty shards.size
    for i in [0:shards.size] do
      match optArr[i]! with
      | some r => out := out.push r
      | none => throw <| IO.userError s!"internal error: missing result for shard {i}"
    return out

  let shardResults ←
    match opts.workDir? with
    | some wd => runInWorkDir (System.FilePath.mk wd)
    | none => IO.FS.withTempDir runInWorkDir

  let tTotal1 ← IO.monoMsNow
  let mut passedCnt : Nat := 0
  let mut failedCnt : Nat := 0
  let mut totLatches : Nat := 0
  let mut totPos : Nat := 0
  let mut totCps : Nat := 0
  let mut sumWall : Nat := 0
  let mut maxRss : Nat := 0
  for r in shardResults do
    if r.passed then passedCnt := passedCnt + 1 else failedCnt := failedCnt + 1
    totLatches := totLatches + r.latches
    totPos := totPos + r.pos
    totCps := totCps + r.comparePoints
    sumWall := sumWall + r.wallMs
    maxRss := max maxRss r.rssKib

  let summary : ParallelCecSummary :=
    { totalShards := shardResults.size
    , passedShards := passedCnt
    , failedShards := failedCnt
    , allPassed := failedCnt == 0
    , maxJobs := opts.effectiveWorkers
    , totalLatches := totLatches
    , totalPos := totPos
    , totalComparePoints := totCps
    , totalWallMs := tTotal1 - tTotal0
    , sumShardWallMs := sumWall
    , maxRssKib := maxRss
    , bijectiveRMapChecked := opts.requireBijectiveRMap
    , shards := shardResults }

  if let some jsonPath := opts.summaryJsonPath? then
    let fp := System.FilePath.mk jsonPath
    if let some parent := fp.parent then
      IO.FS.createDirAll parent
    IO.FS.writeFile fp ((parallelSummaryToJson summary).pretty 2 ++ "\n")
  return summary

/-! ## 4. Full `11,548`-FF `cram_axi` Elaboration & 5-Clock Domain Audit (`elabFullCramAxi11548`) -/

/-- Exact top-level module name of Baochip-1x `cram_axi` in `vex-redacted-clean.v`. -/
def cramAxiTopModuleName : String :=
  "cram_axi_I_rbif_rdram1kx32_rbif_slavedp_AW_10_DW_32I_rbif_rdram128x22_rbif_slavedp_AW_7_DW_" ++
    "22I_rbif_rdram512x64_rbif_slavedp_AW_9_DW_64"

/-- Exact `VexRiscvAxi4` submodule name instantiated inside `cram_axi`. -/
def vexRiscvModuleName : String :=
  "VexRiscvAxi4_I_rbif_rdram1kx32_rbif_slavedp_AW_10_DW_32I_rbif_rdram128x22_rbif_slavedp_AW_7" ++
    "_DW_22I_rbif_rdram512x64_rbif_slavedp_AW_9_DW_64"

/-- Top-level functional-mode harness metadata for `cram_axi` (`ZCTSNET_{22,24,26} = always_on`,
`test_se = 0`, `cmatpg/cmbist = 0`, `cts0/1 = 0`, `test_si* = 0`, `test_so*` left open). -/
structure CramAxiTopHarness where
  harnessName : String
  harnessVerilog : String
  tiedZeroPorts : Array String
  alwaysOnTiedPorts : Array String
  unconnectedScanOuts : Array String
  exposedInputPorts : Array String
  exposedOutputPorts : Array String
  deriving Repr, Inhabited

/-- Build the top-level functional-mode Verilog harness `H_cram_axi_11548` directly from `rawDesign`
without running a redundant full-chip flatten beforehand. -/
def buildCramAxiTopHarness (rawDesign : VerilogDesign)
    (harnessName : String := "H_cram_axi_11548") : Except String CramAxiTopHarness := do
  let some rawMod := rawDesign.findModule? cramAxiTopModuleName
    | .error s!"top module `{cramAxiTopModuleName}` not found in rawDesign"
  let dt := buildDeclTable rawMod
  let mut hdrPorts : Array String := #[]
  let mut declLines : Array String := #[]
  let mut connItems : Array String := #[]
  let mut tiedZero : Array String := #[]
  let mut aonTied : Array String := #[]
  let mut scanOuts : Array String := #[]
  let mut expIns : Array String := #[]
  let mut expOuts : Array String := #[]

  for p in rawMod.ports do
    let some d := dt.get? p
      | .error s!"port `{p}` of `{cramAxiTopModuleName}` missing declaration"
    let rngStr := match d.range with
      | some r => s!"[{r.msb}:{r.lsb}] "
      | none => ""
    if isFunctionalZeroTiePort p then
      connItems := connItems.push s!".{p}({d.width}'h0)"
      tiedZero := tiedZero.push p
    else if isTopAlwaysOnBranchPort true p then
      connItems := connItems.push s!".{p}(always_on)"
      aonTied := aonTied.push p
    else if isScanOutPort p then
      connItems := connItems.push s!".{p}()"
      scanOuts := scanOuts.push p
    else
      hdrPorts := hdrPorts.push p
      let dirStr ← match d.dir with
        | some .input =>
          expIns := expIns.push p
          .ok "input"
        | some .output =>
          expOuts := expOuts.push p
          .ok "output"
        | _ => .error s!"unsupported port direction on `{cramAxiTopModuleName}.{p}`"
      declLines := declLines.push s!"  {dirStr} {rngStr}{p};"
      connItems := connItems.push s!".{p}({p})"

  let verilog :=
    s!"module {harnessName} ({", ".intercalate hdrPorts.toList});\n" ++
    "\n".intercalate declLines.toList ++ "\n" ++
    s!"  {cramAxiTopModuleName} u ({", ".intercalate connItems.toList});\n" ++
    "endmodule\n"
  .ok {
    harnessName := harnessName
    harnessVerilog := verilog
    tiedZeroPorts := tiedZero
    alwaysOnTiedPorts := aonTied
    unconnectedScanOuts := scanOuts
    exposedInputPorts := expIns
    exposedOutputPorts := expOuts
  }

/-- One audited clock domain row comparing elaborated `ElabNetlist` flops against
  `flop_table.jsonl`.
-/
structure ClockDomainAuditEntry where
  domainIdx : Nat
  clockRoot : String
  polarity : String
  elabCount : Nat
  flopTableCount : Nat
  exactMatch : Bool
  deriving Repr, Inhabited

/-- Reset class breakdown across all `11,548` flip-flops. -/
structure ResetClassCounts where
  noneOrSync : Nat
  asyncClear : Nat
  asyncSet : Nat
  deriving Repr, Inhabited

/-- Complete elaborated whole-chip `11,548`-FF `cram_axi` artifact and audit summary. -/
structure FullCramAxiElab where
  harness : CramAxiTopHarness
  nlRaw : ElabNetlist
  nlTicks : ElabNetlist
  report : ClockTraceReport
  domains : Array ClockDomain
  domainAudit : Array ClockDomainAuditEntry
  resetCounts : ResetClassCounts
  cutSramMacroNames : Array (String × String)
  cutSramPorts : List CutBlackboxPort
  piBitKeysMsb : Array (String × Nat)
  poBitKeysMsb : Array (String × Nat)
  fastWfRaw : Bool
  fastWfTicks : Bool
  checkWfFastRaw : Bool
  checkWfFastTicks : Bool
  flopTableExactMatches : Nat
  flopTableMismatches : List String
  loadMs : Nat
  flattenMs : Nat
  cutMs : Nat
  elabMs : Nat
  wfMs : Nat
  totalMs : Nat
  peakRssKb : Nat

def collectModulePortBitKeysMsb (m : NetlistModule) :
    (Array (String × Nat) × Array (String × Nat)) := Id.run do
  let dt := buildDeclTable m
  let mut ins : Array (String × Nat) := #[]
  let mut outs : Array (String × Nat) := #[]
  for p in m.ports do
    if let some d := dt.get? p then
      if d.dir == some .input then
        for b in d.indices do
          ins := ins.push (p, if d.range.isSome then b else 0)
      else if d.dir == some .output then
        for b in d.indices do
          outs := outs.push (p, if d.range.isSome then b else 0)
  return (ins, outs)

def normalizeTopClockRoot (clkName : String) : String :=
  if clkName == "clock_opt_cts_func1_ZCTSNET_22" ||
     clkName == "clock_opt_cts_func1_ZCTSNET_24" ||
     clkName == "clock_opt_cts_func1_ZCTSNET_26" then
    "always_on"
  else
    clkName

def polArrow : ClockPolarity → String
  | .posedge => "posedge"
  | .negedge => "negedge"

/-- Elaborate the full `11,548`-FF `cram_axi` top module from an already-loaded `SiliconDesignCtx`,
cutting strictly the `18` `rdram*` SRAM macros (`allowBlackboxOracle = false`), verifying
`fastCheckElabWf == true`, and auditing all `11,548` flops and all `5` clock domains against
`audit/flop_table.jsonl`. -/
def elabFullCramAxi11548FromCtx (ctx : SiliconDesignCtx) (loadMs : Nat := 0) :
    IO FullCramAxiElab := do
  let tAll0 ← IO.monoMsNow
  let harness ← IO.ofExcept (buildCramAxiTopHarness ctx.rawDesign "H_cram_axi_11548")
  let designH ← IO.ofExcept (appendHarnessToDesign ctx.canonDesign tsmcLib harness.harnessVerilog)

  let tFlat0 ← IO.monoMsNow
  -- `cutMods = {}`: flatten EVERY submodule in `cram_axi` (`VexRiscvAxi4`, AXI fabric,
  -- 18 `Ram_1w_1rs_*` wrappers, `fdre_cosim`, `AesZkn` ROM, all CSR peripherals), leaving
  -- strictly the 18 primitive `rdram*` SRAM macro blackboxes registered in `tsmcLib`!
  let (flatMod0, flatLib) ← IO.ofExcept (Hier.flattenDesign designH harness.harnessName tsmcLib {})
  let tFlat1 ← IO.monoMsNow

  -- Inventory cut SRAM macro instances before `cutBlackboxes`
  let mut sramMacros : Array (String × String) := #[]
  for inst in flatMod0.insts do
    if let some (.blackbox _) := flatLib.lookup inst.cellType then
      sramMacros := sramMacros.push (inst.instName, inst.cellType)
  if sramMacros.size != 18 then
    throw <| IO.userError s!"expected strictly 18 cut rdram* SRAM macros, found {sramMacros.size}"

  let tCut0 ← IO.monoMsNow
  let (cutMod, cutPorts) ← IO.ofExcept (cutBlackboxes flatMod0 flatLib)
  let tCut1 ← IO.monoMsNow

  let tElab0 ← IO.monoMsNow
  -- `allowBlackboxOracle = false`: strictly zero uncut blackboxes permitted!
  let (nlRaw, report) ← IO.ofExcept (elaborateModuleMultiClock cutMod flatLib false)
  let tElab1 ← IO.monoMsNow

  if nlRaw.flops.size != 11548 then
    throw <| IO.userError s!"expected 11548 elaborated flops, got {nlRaw.flops.size}"
  if !nlRaw.blackboxes.isEmpty then
    throw <| IO.userError s!"expected 0 uncut blackboxes, got {nlRaw.blackboxes.length}"

  let domains := nlRaw.clockDomains
  let nlTicks := ticksToEnables nlRaw domains

  let tWf0 ← IO.monoMsNow
  let checkWfFastRaw := checkElabWfFast nlRaw
  let checkWfFastTicks := checkElabWfFast nlTicks
  let fastWfRaw := fastCheckElabWf nlRaw
  let fastWfTicks := fastCheckElabWf nlTicks
  let tWf1 ← IO.monoMsNow

  let (piKeys, poKeys) := collectModulePortBitKeysMsb cutMod
  -- Map PI NetId -> top port name so we can label `ClockDomain`s cleanly
  let mut piNameById : Std.HashMap NetId String := {}
  for i in [0:min piKeys.size nlRaw.piIds.size] do
    piNameById := piNameById.insert nlRaw.piIds[i]! (piKeys[i]!).1

  -- Count expected flops per normalized `(clock_root, edge)` from `audit/flop_table.jsonl`
  let mut ftDomCounts : Std.HashMap (String × String) Nat := {}
  for (_, row) in ctx.flopTable.toList do
    let key := (normalizeTopClockRoot row.clockRoot, row.edge)
    ftDomCounts := ftDomCounts.insert key (ftDomCounts.getD key 0 + 1)

  -- Cross-check EVERY ONE of the 11,548 elaborated flops against `audit/flop_table.jsonl`
  let mut elabDomCounts : Std.HashMap (String × String) Nat := {}
  let mut exactMatches : Nat := 0
  let mut mismatches : Array String := #[]
  let mut nNone : Nat := 0
  let mut nClear : Nat := 0
  let mut nSet : Nat := 0

  for i in [0:nlRaw.flops.size] do
    let ef := nlRaw.flops[i]!
    let tf := report.flops[i]!
    let (origInst, lane) := unwrapHarnessFlopInst tf.instName
    let clkRoot :=
      match tf.rootClock with
      | .net nb => nb.name
      | .const b => s!"<const:{b}>"
    let edgeStr := polArrow tf.polarity
    elabDomCounts := elabDomCounts.insert (clkRoot, edgeStr) (elabDomCounts.getD (clkRoot,
      edgeStr) 0 + 1)

    if ef.rst.kind == .async then
      nClear := nClear + 1
    else if ef.rst.setKind == .async then
      nSet := nSet + 1
    else
      nNone := nNone + 1

    match ctx.flopTable.get? (origInst, lane) with
    | none =>
      if mismatches.size < 16 then
        mismatches := mismatches.push s!"missing from flop_table.jsonl: ({origInst}, {lane})"
    | some fte =>
      let expClk := normalizeTopClockRoot fte.clockRoot
      let okClk := clkRoot == expClk
      let okEdge := edgeStr == fte.edge
      let okIcg := tf.effEnables.length == fte.icgDepth
      let okRst :=
        (fte.resetKind == "none" && ef.rst.kind == .none && ef.rst.setKind == .none) ||
        (fte.resetKind == "async_clear" && ef.rst.kind == .async) ||
        (fte.resetKind == "async_set" && ef.rst.setKind == .async)
      if okClk && okEdge && okIcg && okRst then
        exactMatches := exactMatches + 1
      else if mismatches.size < 16 then
        mismatches := mismatches.push (
          s!"mismatch on ({origInst}, {lane}): clk=({clkRoot} vs {expClk}) edge=({edgeStr} vs " ++
            s!"{fte.edge}) icg=({tf.effEnables.length} vs {fte.icgDepth}) rst={fte.resetKind}")

  let mut domAudit : Array ClockDomainAuditEntry := Array.mkEmpty domains.size
  for dIdx in [0:domains.size] do
    let d := domains[dIdx]!
    let rootNm :=
      match d.rootClock with
      | .net nid => piNameById.getD nid s!"net#{nid}"
      | .const b => s!"<const:{b}>"
    let pStr := polArrow d.clkPol
    let ec := elabDomCounts.getD (rootNm, pStr) 0
    let fc := ftDomCounts.getD (rootNm, pStr) 0
    domAudit := domAudit.push
      { domainIdx := dIdx
      , clockRoot := rootNm
      , polarity := pStr
      , elabCount := ec
      , flopTableCount := fc
      , exactMatch := ec == fc }

  let tAll1 ← IO.monoMsNow
  let peakRss ← currentPeakRssKb
  return {
    harness := harness
    nlRaw := nlRaw
    nlTicks := nlTicks
    report := report
    domains := domains
    domainAudit := domAudit
    resetCounts := { noneOrSync := nNone, asyncClear := nClear, asyncSet := nSet }
    cutSramMacroNames := sramMacros
    cutSramPorts := cutPorts
    piBitKeysMsb := piKeys
    poBitKeysMsb := poKeys
    fastWfRaw := fastWfRaw
    fastWfTicks := fastWfTicks
    checkWfFastRaw := checkWfFastRaw
    checkWfFastTicks := checkWfFastTicks
    flopTableExactMatches := exactMatches
    flopTableMismatches := mismatches.toList
    loadMs := loadMs
    flattenMs := tFlat1 - tFlat0
    cutMs := tCut1 - tCut0
    elabMs := tElab1 - tElab0
    wfMs := tWf1 - tWf0
    totalMs := loadMs + (tAll1 - tAll0)
    peakRssKb := peakRss
  }

/-- Load `../vex-sim/lib/netlist/vex-redacted-clean.v` + `Cells/tsmc_seq_wrappers.v` +
`audit/flop_table.jsonl` and elaborate the full `11,548`-FF `cram_axi` top module. -/
def elabFullCramAxi11548
    (netlistPath : String := "")
    (canonWrappersPath : String := defaultCanonWrappersPath)
    (vsyncWrappersPath : String := defaultVsyncWrappersPath)
    (flopTablePath : String := "")
    (pinJsonPath? : Option String := none) : IO (SiliconDesignCtx × FullCramAxiElab) := do
  let pinPath := pinJsonPath?.getD ""
  let t0 ← IO.monoMsNow
  let ctx ← loadSiliconDesignCtx netlistPath canonWrappersPath vsyncWrappersPath flopTablePath
    pinPath
  let t1 ← IO.monoMsNow
  let elabRes ← elabFullCramAxi11548FromCtx ctx (t1 - t0)
  return (ctx, elabRes)

def fullCramAxiAuditToJson (e : FullCramAxiElab) : Json :=
  let domJson (d : ClockDomainAuditEntry) : Json :=
    Json.mkObj
      [ ("domain_idx", Json.num d.domainIdx)
      , ("clock_root", Json.str d.clockRoot)
      , ("polarity", Json.str d.polarity)
      , ("elab_count", Json.num d.elabCount)
      , ("flop_table_count", Json.num d.flopTableCount)
      , ("exact_match", Json.bool d.exactMatch) ]
  Json.mkObj
    [ ("top_module", Json.str cramAxiTopModuleName)
    , ("harness_module", Json.str e.harness.harnessName)
    , ("num_nets_raw", Json.num e.nlRaw.numNets)
    , ("num_nets_ticks", Json.num e.nlTicks.numNets)
    , ("pi_bits_raw", Json.num e.nlRaw.piIds.size)
    , ("pi_bits_ticks", Json.num e.nlTicks.piIds.size)
    , ("po_bits", Json.num e.nlRaw.poSigs.size)
    , ("flops", Json.num e.nlRaw.flops.size)
    , ("comb_drivers", Json.num e.nlRaw.drivers.length)
    , ("uncut_blackboxes", Json.num e.nlRaw.blackboxes.length)
    , ("cut_sram_macros", Json.num e.cutSramMacroNames.size)
    , ("cut_sram_ports", Json.num e.cutSramPorts.length)
    , ("fast_check_elab_wf_raw", Json.bool e.fastWfRaw)
    , ("fast_check_elab_wf_ticks", Json.bool e.fastWfTicks)
    , ("check_elab_wf_fast_raw", Json.bool e.checkWfFastRaw)
    , ("check_elab_wf_fast_ticks", Json.bool e.checkWfFastTicks)
    , ("clock_domains", Json.arr (e.domainAudit.map domJson))
    , ("reset_classes", Json.mkObj
        [ ("none_or_sync", Json.num e.resetCounts.noneOrSync)
        , ("async_clear", Json.num e.resetCounts.asyncClear)
        , ("async_set", Json.num e.resetCounts.asyncSet) ])
    , ("flop_table_exact_matches", Json.num e.flopTableExactMatches)
    , ("flop_table_mismatches", Json.arr (e.flopTableMismatches.map Json.str).toArray)
    , ("timing_ms", Json.mkObj
        [ ("load_ms", Json.num e.loadMs)
        , ("flatten_ms", Json.num e.flattenMs)
        , ("cut_ms", Json.num e.cutMs)
        , ("elab_ms", Json.num e.elabMs)
        , ("wf_ms", Json.num e.wfMs)
        , ("total_ms", Json.num e.totalMs) ])
    , ("peak_rss_kb", Json.num e.peakRssKb) ]

/-! ## 5. `cram_axi → VexRiscvAxi4` Port Wiring Auditor (`auditCramAxiToVexWiring`) -/

/-- Structural summary of one port connection on `cram_axi.VexRiscvAxi4`. -/
structure VexPortWireRow where
  portName : String
  dir : String
  width : Nat
  category : String
  bindingKind : String
  targetExpr : String
  peerSummary : String
  deriving Repr, Inhabited

/-- Complete `cram_axi → VexRiscvAxi4` port-wiring audit summary for Milestone A stitching. -/
structure CramAxiVexWiringSummary where
  vexInstName : String
  totalPorts : Nat
  totalBits : Nat
  functionalRows : Array VexPortWireRow
  rbifPortCount : Nat
  rbifBitCount : Nat
  rbifRemapNotes : Array String
  dftPortCount : Nat
  dftBitCount : Nat
  dftSharedFuncNotes : Array String
  deriving Repr, Inhabited

def classifyVexPort (p : String) : String :=
  if p.startsWith "rbif_" || p == "sramtrm" || p == "CMATPG" || p == "CMBIST" then "sram_bist_trim"
  else if p.startsWith "test_si" || p.startsWith "test_so" || p == "test_se" ||
          p == "Internal_scan_in" || p == "ScanCompression_mode_in" || p == "cts0" ||
            p == "cts1" then "dft_scan_cts"
  else if p == "clk" || p.startsWith "clock_opt_cts" then "clock"
  else if p == "reset" || p == "debugReset" || p == "debug_resetOut" ||
    p == "externalResetVector" then "reset_boot"
  else if p.startsWith "jtag_" then "jtag"
  else if p.endsWith "Interrupt" || p.startsWith "externalInterrupt" then "interrupt"
  else if p.startsWith "iBusAxi_" then "iBusAxi"
  else if p.startsWith "dBusAxi_" then "dBusAxi"
  else if p.startsWith "CsrPlugin_" || p.startsWith "MmuPlugin_" then "csr_mmu_status"
  else "other"

partial def formatNetExprShort : LeanQbe.T.Examples.Cec.Netlist.Expr → String
  | .const bits =>
    let allZero := bits.all (!·)
    let allOne := bits.all id
    if allZero then s!"{bits.length}'h0"
    else if allOne then s!"{bits.length}'h" ++ (if bits.length == 1 then "1" else "all1")
    else s!"{bits.length}'b" ++ String.ofList (bits.map fun b => if b then '1' else '0')
  | .ident nm => nm
  | .bitSelect nm idx => s!"{nm}[{idx}]"
  | .partSelect nm hi lo => s!"{nm}[{hi}:{lo}]"
  | .concat es =>
    if es.length ≤ 4 then
      "{" ++ ", ".intercalate (es.map formatNetExprShort) ++ "}"
    else
      let first2 := (es.take 2).map formatNetExprShort
      let last1 := formatNetExprShort (es.getLastD (.ident "?"))
      s!"\{{", ".intercalate first2}, ... ({es.length} items) ..., {last1}}"

def shortSubmodTag (cellType instName : String) : String :=
  if cellType.length > 36 then s!"{instName}:{(cellType.take 28).toString}..."
  else s!"{instName}:{cellType}"

/-- Inspect the `VexRiscvAxi4` instantiation inside `cram_axi` and produce an exact port-by-port
wiring summary (identifying top-level passthroughs, constants, `SYNOPSYS_UNCONNECTED` pruned ports,
crossbar/peripheral peer submodules, DFT-shared functional bits, and `rbif_*` channel remapping). -/
def auditCramAxiToVexWiring (rawDesign : VerilogDesign) :
    Except String CramAxiVexWiringSummary := do
  let some topMod := rawDesign.findModule? cramAxiTopModuleName
    | .error s!"top module `{cramAxiTopModuleName}` not found"
  let some vexMod := rawDesign.findModule? vexRiscvModuleName
    | .error s!"submodule `{vexRiscvModuleName}` not found"
  let some vexInst := topMod.insts.find? (fun inst => inst.cellType == vexRiscvModuleName)
    | .error s!"instance of `{vexRiscvModuleName}` not found in `{cramAxiTopModuleName}`"

  let topDecls := buildDeclTable topMod
  let vexDecls := buildDeclTable vexMod

  -- Build top-level port set and non-Vex instance peer index by net name
  let mut topPortDir : Std.HashMap String PortDir := {}
  for p in topMod.ports do
    if let some d := topDecls.get? p then
      if let some dir := d.dir then
        topPortDir := topPortDir.insert p dir

  -- Map wireName -> peer submodule/cell tags touching that wire inside `cram_axi`
  let mut peerSubmodsByNet : Std.HashMap String (Array String) := {}
  let mut gateCountByNet : Std.HashMap String Nat := {}
  for inst in topMod.insts do
    if inst.instName != vexInst.instName then
      let isPrim := (tsmcLib.lookup inst.cellType).isSome
      let tag := shortSubmodTag inst.cellType inst.instName
      let mut touched : Std.HashSet String := {}
      for c in inst.conns do
        if let some e := c.expr then
          if let .ok sigs := flattenExpr topDecls e then
            for s in sigs do
              if let .net nb := s then
                touched := touched.insert nb.name
      for wn in touched.toList do
        if isPrim then
          gateCountByNet := gateCountByNet.insert wn (gateCountByNet.getD wn 0 + 1)
        else
          let prev := peerSubmodsByNet.getD wn #[]
          if !prev.contains tag && prev.size < 6 then
            peerSubmodsByNet := peerSubmodsByNet.insert wn (prev.push tag)

  let mut funcRows : Array VexPortWireRow := #[]
  let mut rbifPorts : Nat := 0
  let mut rbifBits : Nat := 0
  let mut rbifNotes : Array String := #[]
  let mut dftPorts : Nat := 0
  let mut dftBits : Nat := 0
  let mut dftShared : Array String := #[]
  let mut totalBits : Nat := 0

  for p in vexMod.ports do
    let some pd := vexDecls.get? p
      | .error s!"port `{p}` missing in `{vexRiscvModuleName}` decls"
    let w := pd.width
    totalBits := totalBits + w
    let dirStr := match pd.dir with
      | some .input => "in"
      | some .output => "out"
      | some .inout => "inout"
      | none => "?"
    let cat := classifyVexPort p
    let connExpr? := (vexInst.conns.find? (·.port == p)).bind (·.expr)
    let exprStr := match connExpr? with | none => "<open>" | some e => formatNetExprShort e

    if cat == "dft_scan_cts" then
      dftPorts := dftPorts + 1
      dftBits := dftBits + w
    else if cat == "sram_bist_trim" then
      rbifPorts := rbifPorts + 1
      rbifBits := rbifBits + w
      -- Highlight index remaps like `rbif_rdram1kx32_0__ramaddr` -> `rbif_rdram1kx32_2__ramaddr`
      if p.endsWith "__ramaddr" && exprStr != p then
        rbifNotes := rbifNotes.push s!"{p} <-> {exprStr}"
      if p == "sramtrm" || p == "CMATPG" || p == "CMBIST" then
        funcRows := funcRows.push
          { portName := p, dir := dirStr, width := w, category := cat
          , bindingKind := "bist_trim", targetExpr := exprStr, peerSummary := "" }
    else
      let (bKind, peerStr) ←
        match connExpr? with
        | none => pure ("unconnected", "open")
        | some e =>
          let sigs ← flattenExpr topDecls e
          let mut nConst : Nat := 0
          let mut nUnconn : Nat := 0
          let mut nTop : Nat := 0
          let mut nInt : Nat := 0
          let mut netNames : Array String := #[]
          let mut seenNet : Std.HashSet String := {}
          for bitIdx in [0:sigs.length] do
            match sigs[bitIdx]! with
            | .const _ => nConst := nConst + 1
            | .net nb =>
              if nb.name.startsWith "SYNOPSYS_UNCONNECTED" then
                nUnconn := nUnconn + 1
              else
                if isScanOutPort nb.name then
                  let msbBit := sigs.length - 1 - bitIdx
                  dftShared :=
                    dftShared.push s!"VexRiscvAxi4.{p}[{msbBit}] shares top scan wire `{nb.name}`"
                if topPortDir.contains nb.name then nTop := nTop + 1 else nInt := nInt + 1
                if !seenNet.contains nb.name then
                  seenNet := seenNet.insert nb.name
                  netNames := netNames.push nb.name
          let kind :=
            if nConst == sigs.length then "const"
            else if nUnconn == sigs.length then "unconnected"
            else if nTop == sigs.length then "top_port"
            else if nInt == sigs.length then "internal"
            else "mixed"
          let mut peers : Array String := #[]
          let mut gateHits : Nat := 0
          for wn in netNames do
            if let some td := topPortDir.get? wn then
              let tStr :=
                match td with | .input => "top_in" | .output => "top_out" | .inout => "top_io"
              if peers.size < 4 then peers := peers.push s!"{tStr}:{wn}"
            for ps in peerSubmodsByNet.getD wn #[] do
              if !peers.contains ps && peers.size < 6 then
                peers := peers.push ps
            gateHits := gateHits + gateCountByNet.getD wn 0
          let peerSummary :=
            if kind == "const" then s!"const({exprStr})"
            else if kind == "unconnected" then "SYNOPSYS_UNCONNECTED"
            else
              let base := ", ".intercalate peers.toList
              if gateHits > 0 then
                if base.isEmpty
                  then s!"{gateHits} stdcell gate(s)" else s!"{base} (+{gateHits} gates)"
              else base
          pure (kind, peerSummary)
      funcRows := funcRows.push
        { portName := p, dir := dirStr, width := w, category := cat
        , bindingKind := bKind, targetExpr := exprStr, peerSummary := peerStr }

  .ok {
    vexInstName := vexInst.instName
    totalPorts := vexMod.ports.length
    totalBits := totalBits
    functionalRows := funcRows
    rbifPortCount := rbifPorts
    rbifBitCount := rbifBits
    rbifRemapNotes := rbifNotes
    dftPortCount := dftPorts
    dftBitCount := dftBits
    dftSharedFuncNotes := dftShared
  }

def vexWiringSummaryToJson (w : CramAxiVexWiringSummary) : Json :=
  let rowJson (r : VexPortWireRow) : Json :=
    Json.mkObj
      [ ("port", Json.str r.portName)
      , ("dir", Json.str r.dir)
      , ("width", Json.num r.width)
      , ("category", Json.str r.category)
      , ("binding_kind", Json.str r.bindingKind)
      , ("target_expr", Json.str r.targetExpr)
      , ("peers", Json.str r.peerSummary) ]
  Json.mkObj
    [ ("vex_inst", Json.str w.vexInstName)
    , ("total_ports", Json.num w.totalPorts)
    , ("total_bits", Json.num w.totalBits)
    , ("functional_port_rows", Json.arr (w.functionalRows.map rowJson))
    , ("rbif_port_count", Json.num w.rbifPortCount)
    , ("rbif_bit_count", Json.num w.rbifBitCount)
    , ("rbif_remap_notes", Json.arr (w.rbifRemapNotes.map Json.str))
    , ("dft_port_count", Json.num w.dftPortCount)
    , ("dft_bit_count", Json.num w.dftBitCount)
    , ("dft_shared_func_notes", Json.arr (w.dftSharedFuncNotes.map Json.str)) ]

/-- Format a concise, readable report of the `cram_axi → VexRiscvAxi4` port wiring grouped by
subsystem category. -/
def formatVexWiringSummary (w : CramAxiVexWiringSummary) : String := Id.run do
  let mut lines : Array String := #[]
  lines :=
    lines.push (
      s!"=== cram_axi -> VexRiscvAxi4 Port Wiring Summary ({w.totalPorts} ports, " ++
        s!"{w.totalBits} bits) ===")
  lines :=
    lines.push (
      s!"  Functional/BIST-trim ports: {w.functionalRows.size} | rbif_* SRAM-BIST: " ++
        s!"{w.rbifPortCount} ports ({w.rbifBitCount} bits) | DFT/scan/CTS: {w.dftPortCount} " ++
        s!"ports ({w.dftBitCount} bits)")
  let cats := ["clock", "reset_boot", "interrupt", "jtag", "csr_mmu_status", "iBusAxi", "dBusAxi",
    "sram_bist_trim", "other"]
  for cat in cats do
    let rows := w.functionalRows.filter (·.category == cat)
    if !rows.isEmpty then
      let catBits := rows.foldl (fun acc r => acc + r.width) 0
      lines := lines.push s!"\n  [{cat}] ({rows.size} ports, {catBits} bits):"
      for r in rows do
        lines :=
          lines.push (
            s!"    {r.dir} [{r.width}] {r.portName} -> {r.targetExpr} ({r.bindingKind}; " ++
              s!"{r.peerSummary})")
  if !w.rbifRemapNotes.isEmpty then
    lines := lines.push "\n  [rbif_rdram channel remaps]:"
    for n in w.rbifRemapNotes do
      lines := lines.push s!"    {n}"
  if !w.dftSharedFuncNotes.isEmpty then
    lines := lines.push "\n  [DFT-shared functional wires (preserved internally)]:"
    for n in w.dftSharedFuncNotes do
      lines := lines.push s!"    {n}"
  return "\n".intercalate lines.toList

/-! ## 6. Self-Contained Smoke Probe (`smokeTestParallelCec` & `runWholeChipProbe`) -/

/-- Synthetic parallel smoke test exercising `runCecShardsParallel` across BOTH `cec_pair_fd_cli`
(positive `rc=20` + negative-control mutant `rc=10`) AND `cec_hyb_cli --art-cut` (`rc=20`)
concurrently with `maxJobs := 8`. -/
def smokeTestParallelCec (opts : ParallelCecOpts := {}) : IO ParallelCecSummary := do
  -- Build a small 4-bit sequential circuit with an inverted permutation RMap and a constant PI:
  -- Gold: I=4 (p0,p1,p2,p3), L=4, O=2
  --   l0' = p0 & l0
  --   l1' = p1 & l1
  --   l2' = (p0 & p1) & l2
  --   l3' = p2 & l3
  --   out0 = l0 & l1, out1 = l2 & l3
  let gGold : AigerSeq :=
    { I := 4, L := 4, O := 2, A := 7
    , latchNext := #[18, 20, 24, 26] -- vars 9,10,11,12,13,14,15
    , latchReset := Array.replicate 4 .undef
    , outs := #[28, 30]
    , ands :=
        #[ (2, 10)  -- var 9  (lit 18): p0 & l0
         , (4, 12)  -- var 10 (lit 20): p1 & l1
         , (2, 4)   -- var 11 (lit 22): p0 & p1
         , (14, 22) -- var 12 (lit 24): l2 & (p0 & p1)
         , (6, 16)  -- var 13 (lit 26): p2 & l3
         , (10, 12) -- var 14 (lit 28): l0 & l1
         , (14, 16) -- var 15 (lit 30): l2 & l3
         ] }
  -- Impl: reverses latches [l3, l2, ~l1, l0] (bijective signed permutation!)
  --   u0 = l3 (var 5, lit 10), u1 = l2 (var 6, lit 12), u2 = ~l1 (var 7, lit 14), u3 = l0 (var 8,
  --   lit 16)
  --   u0' = p2 & u0
  --   u1' = (p0 & p1) & u1
  --   u2' = ~(p1 & ~u2)
  --   u3' = p0 & u3
  --   out0 = u3 & ~u2, out1 = u1 & u0
  let gImpl : AigerSeq :=
    { I := 4, L := 4, O := 2, A := 7
    , latchNext := #[18, 22, 25, 26]
    , latchReset := Array.replicate 4 .undef
    , outs := #[28, 30]
    , ands :=
        #[ (6, 10)  -- var 9  (lit 18): p2 & u0
         , (2, 4)   -- var 10 (lit 20): p0 & p1
         , (12, 20) -- var 11 (lit 22): u1 & (p0 & p1)
         , (4, 15)  -- var 12 (lit 24): p1 & (~u2) => ~lit 24 = lit 25
         , (2, 16)  -- var 13 (lit 26): p0 & u3
         , (15, 16) -- var 14 (lit 28): (~u2) & u3
         , (10, 12) -- var 15 (lit 30): u0 & u1
         ] }
  let rm : RMap :=
    { entries := #[.goldBit 3 false, .goldBit 2 false, .goldBit 1 true, .goldBit 0 false]
    , piConsts := [(3, false)] }
  -- Mutated gold flipping l3' (goldBit 3 -> impl latch 0) to test negative-control rc=10
  let gMut : AigerSeq :=
    { gGold with latchNext := gGold.latchNext.set! 3 ((gGold.latchNext[3]!) ^^^ 1) }

  let posShards : Array CecShardSpec :=
    #[ { name := "smoke_pairfd_latches_01", latchIdxs := #[0, 1], poIdxs := #[],
         backend := .pairFd, expectedRc := 20 }
     , { name := "smoke_pairfd_latches_23_pos", latchIdxs := #[2, 3], poIdxs := #[0, 1],
         backend := .pairFd, expectedRc := 20 }
     , { name := "smoke_hyb_artcut_all", latchIdxs := #[0, 1, 2, 3], poIdxs := #[0, 1],
         backend := .hybArtCut true, expectedRc := 20 }
     , buildPoShard "smoke_pairfd_po_only" #[0,
       1] .pairFd 20 false none "PO-only shard via buildPoShard" ]
  let sPos ← runCecShardsParallel { opts with requireBijectiveRMap :=
    true } gGold gImpl rm posShards
  let mutShards : Array CecShardSpec :=
    #[ { name := "smoke_pairfd_mutant_l3", latchIdxs := #[0], poIdxs := #[], backend := .pairFd,
         expectedRc := 10 } ]
  let sMut ← runCecShardsParallel { opts with requireBijectiveRMap := true } gMut gImpl rm mutShards
  let merged := sPos.shards ++ sMut.shards
  let failed := sPos.failedShards + sMut.failedShards
  return {
    totalShards := merged.size
    passedShards := sPos.passedShards + sMut.passedShards
    failedShards := failed
    allPassed := failed == 0
    maxJobs := max 1 opts.maxJobs
    totalLatches := sPos.totalLatches + sMut.totalLatches
    totalPos := sPos.totalPos + sMut.totalPos
    totalComparePoints := sPos.totalComparePoints + sMut.totalComparePoints
    totalWallMs := sPos.totalWallMs + sMut.totalWallMs
    sumShardWallMs := sPos.sumShardWallMs + sMut.sumShardWallMs
    maxRssKib := max sPos.maxRssKib sMut.maxRssKib
    bijectiveRMapChecked := true
    shards := merged
  }

/-- Executable whole-chip infrastructure smoke probe:
1. Runs `smokeTestParallelCec` (verifying `checkBijectivePermRMap`, `slicePairCoi`, and parallel
   `IO.Process.spawn` dispatch across both `cec_pair_fd_cli` and `cec_hyb_cli --art-cut`).
2. Runs `elabFullCramAxi11548` on the full taped-out `11,548`-FF `cram_axi` netlist, printing:
   - exact `ElabNetlist` counts (`numNets`, `piIds.size`, `flops.size == 11548`, `poSigs.size`,
     `drivers.length`, `cutSramMacros == 18`, `fastCheckElabWf == true`),
   - exact 5-clock domain flop breakdown (`8853 aclk↑, 1362 aon↑, 1248 aclk↓, 84 tck↑, 1 tck↓`)
     and 3 reset classes matching `audit/flop_table.jsonl`,
   - exact `cram_axi → VexRiscvAxi4` port wiring summary. -/
def runWholeChipProbe : IO UInt32 := do
  IO.println "=== [1/3] Parallel COI-Sharded Native CEC Smoke Test ==="
  let smoke ← smokeTestParallelCec { maxJobs := 16, verbose := true }
  IO.println (
    s!"[SMOKE] {smoke.passedShards}/{smoke.totalShards} shards passed " ++
      s!"(allPassed={smoke.allPassed}, wall={smoke.totalWallMs}ms, " ++
      s!"sumShardWall={smoke.sumShardWallMs}ms, maxRss={smoke.maxRssKib}KiB)")
  if !smoke.allPassed then
    IO.eprintln "[ERROR] Parallel CEC smoke test failed!"
    return 1

  IO.println "\n=== [2/3] Full 11,548-FF cram_axi Elaboration & 5-Clock Domain Audit ==="
  let (ctx, e) ← elabFullCramAxi11548
  IO.println s!"[ELAB] Top module: {cramAxiTopModuleName}"
  IO.println (
    s!"[ELAB] Harness: {e.harness.harnessName} (tiedZero={e.harness.tiedZeroPorts.size}, " ++
      s!"alwaysOnTied={e.harness.alwaysOnTiedPorts.toList}, " ++
      s!"openScanOuts={e.harness.unconnectedScanOuts.size})")
  IO.println (
    s!"[ELAB] Cut SRAM macros: {e.cutSramMacroNames.size} (ports={e.cutSramPorts.length}, " ++
      s!"uncutBlackboxes={e.nlRaw.blackboxes.length}, allowBlackboxOracle=false)")
  IO.println (
    s!"[ELAB] ElabNetlist (raw):   numNets={e.nlRaw.numNets} piIds={e.nlRaw.piIds.size} " ++
      s!"flops={e.nlRaw.flops.size} poSigs={e.nlRaw.poSigs.size} drivers={e.nlRaw.drivers.length}")
  IO.println (
    s!"[ELAB] ElabNetlist (ticks): numNets={e.nlTicks.numNets} piIds={e.nlTicks.piIds.size} " ++
      s!"flops={e.nlTicks.flops.size} poSigs={e.nlTicks.poSigs.size} " ++
      s!"drivers={e.nlTicks.drivers.length}")
  IO.println (
    s!"[ELAB] Well-formedness: fastCheckElabWf(raw)={e.fastWfRaw} " ++
      s!"fastCheckElabWf(ticks)={e.fastWfTicks} | checkElabWfFast(raw)={e.checkWfFastRaw} " ++
      s!"checkElabWfFast(ticks)={e.checkWfFastTicks}")
  IO.println s!"[ELAB] 5-Clock Domain Breakdown ({e.domainAudit.size} domains):"
  for d in e.domainAudit do
    let arrow := if d.polarity == "posedge" then "↑" else "↓"
    IO.println (
      s!"  domain[{d.domainIdx}]: {d.clockRoot}{arrow} ({d.polarity}) -> elab={d.elabCount}, " ++
        s!"flop_table={d.flopTableCount}, exactMatch={d.exactMatch}")
  IO.println (
    s!"[ELAB] Reset Classes: none/sync={e.resetCounts.noneOrSync}, " ++
      s!"async_clear={e.resetCounts.asyncClear}, async_set={e.resetCounts.asyncSet} " ++
      s!"(sum={e.resetCounts.noneOrSync + e.resetCounts.asyncClear + e.resetCounts.asyncSet})")
  IO.println (
    s!"[ELAB] flop_table.jsonl Cross-Check: {e.flopTableExactMatches}/11548 exact matches, " ++
      s!"mismatches={e.flopTableMismatches.length}")
  for m in e.flopTableMismatches do
    IO.println s!"  [MISMATCH] {m}"
  IO.println (
    s!"[ELAB] Timing: load={e.loadMs}ms flatten={e.flattenMs}ms cut={e.cutMs}ms " ++
      s!"elab={e.elabMs}ms wf={e.wfMs}ms total={e.totalMs}ms | peakRss={e.peakRssKb}KiB")

  -- Also benchmark whole-chip `fastElabToAigerSeq nlTicks` (Milestone A silicon AIGER readiness!)
  let tAig0 ← IO.monoMsNow
  let aigOk ← match fastElabToAigerSeq e.nlTicks with
    | some gImpl =>
      let tAig1 ← IO.monoMsNow
      let peakRss2 ← currentPeakRssKb
      IO.println (
        s!"[AIG]  fastElabToAigerSeq(nlTicks): I={gImpl.I} L={gImpl.L} O={gImpl.O} " ++
          s!"A={gImpl.A} in {tAig1 - tAig0}ms | peakRss={peakRss2}KiB")
      pure (gImpl.L == 11548)
    | none =>
      IO.eprintln "[ERROR] fastElabToAigerSeq(nlTicks) returned none!"
      pure false

  IO.println "\n=== [3/3] cram_axi -> VexRiscvAxi4 Port Wiring Audit ==="
  let wiring ← IO.ofExcept (auditCramAxiToVexWiring ctx.rawDesign)
  IO.println (formatVexWiringSummary wiring)

  let domOk := e.domainAudit.size == 5 && e.domainAudit.all (·.exactMatch)
  let ok := smoke.allPassed && e.nlRaw.flops.size == 11548 && e.cutSramMacroNames.size == 18 &&
            e.fastWfRaw && e.fastWfTicks && domOk && e.flopTableExactMatches == 11548 && aigOk
  IO.println s!"\n=== WholeChipInfra PROBE VERDICT: {if ok then "PASS" else "FAIL"} ==="
  return if ok then 0 else 1

end LeanQbe.T.Examples.Quartz.Bao1x.Silicon.WholeChipInfra

end
