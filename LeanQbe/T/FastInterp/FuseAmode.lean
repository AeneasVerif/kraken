/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Instr
public import LeanQbe.T.FastInterp.FuseLive
public import LeanQbe.T.FastInterp.LimbKernel
public import LeanQbe.T.FastInterp.Pack64NatDiv
public import LeanQbe.T.FastInterp.Pack64NatGcd
public import LeanQbe.T.FastInterp.Pack64StdKernel

/-!
# Verified Block-Local CISC Address-Mode Folding & Dead-Temp Elimination (`FuseAmode`)

Implements `fuseAmode : Prog → Prog`, a two-stage verified post-fusion pass that folds block-local
`addI` / `shlI` / `addM` address arithmetic into CISC scaled/displaced memory instructions
(`ld8x`, `st8x`, `ld4x`, `st4x`, `ld1x`, `st1x`, `ld8d`, `st8d`, `ld4d`, `st4d`, `ld1d`, `st1d`)
and eliminates dead address-arithmetic temporaries via backward liveness validation:

1. **Stage 1 (`foldAmodeProg`)**: 1-to-1 instruction replacement with identical PCs, CFG, and
   frame state after every step (`checkFoldSlice`), guarded by an untrusted profitability filter
   that only folds a load/store when its address temporary becomes dead and eliminated.
2. **Stage 2 (`elimDeadProg1`, iterated up to 3 rounds)**: liveness-validated elimination of dead
   pure `.addM` / `.addI` / `.shlI` instructions (`verifyDeadElim0`), preserving all live slots
   and remapping branch targets cleanly.
3. **Kernel preservation**: Untrusted heuristic respects already-recognized macro-kernel regions
   (`LimbKernel`, `NatDivKernel`, `StdKernel` families) so existing C-speed kernels never lose
   recognition. Soundness relies purely on the trusted Boolean validators `checkFoldSlice` and
   `verifyDeadElim0`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.FastInterp

/-! ## 1. Symbolic Address Expressions & Trusted Stage-1 Validator (`checkFoldSlice`) -/

/-- Block-local symbolic address expression tracked per slot. -/
inductive AddrExpr where
  /-- `(frame[idx] <<< scale) + disp` (`scale ∈ {2, 3}`). -/
  | scaled (idx : Slot) (scale : UInt8) (disp : UInt64)
  /-- `frame[base] + off`. -/
  | disp (base : Slot) (off : UInt64)
  /-- `frame[base] + (frame[idx] <<< scale) + off` (`scale ∈ {0, 2, 3}`). -/
  | baseIdx (base idx : Slot) (scale : UInt8) (off : UInt64)
  deriving DecidableEq, Repr, Inhabited

/-- Check that every slot in `e` is `< ns` and its shift scale is valid. -/
def AddrExpr.valid (ns : Nat) : AddrExpr → Bool
  | .scaled i sh _ => decide (i.toNat < ns) && (sh == 2 || sh == 3)
  | .disp b _ => decide (b.toNat < ns)
  | .baseIdx b i sh _ =>
    decide (b.toNat < ns) && decide (i.toNat < ns) && (sh == 0 || sh == 2 || sh == 3)

/-- Check whether `e` references slot index `v`. -/
def AddrExpr.usesSlot (v : Nat) : AddrExpr → Bool
  | .scaled i _ _ => v == i.toNat
  | .disp b _ => v == b.toNat
  | .baseIdx b i _ _ => v == b.toNat || v == i.toNat

/-- True iff `ins` ends a straight-line basic block (branch, jump, call, ret, trap). -/
def isAmodeBarrier : Instr → Bool
  | .jmp _ | .jnz .. | .jeq .. | .jne .. | .jult .. | .juge ..
  | .jeqI .. | .jneI .. | .jtst .. | .jntst ..
  | .jvgt .. | .jvge .. | .jsgt8 .. | .jslt8 .. | .incjlt ..
  | .call .. | .ret _ | .trap => true
  | _ => false

/-- Invalidate any binding in `env` defined at `v` or depending on `v`. -/
def killAmodeSlot (env : Array (Option AddrExpr)) (v : Nat) : Array (Option AddrExpr) :=
  env.mapIdx fun r oe =>
    if r == v then none
    else match oe with
      | none => none
      | some e => if e.usesSlot v then none else some e

/-- Invalidate all entries in `env` affected by the destination slot(s) of a non-barrier `ins`. -/
def killAmodeDefs (fns : Array FnInfo) (env : Array (Option AddrExpr)) (ins : Instr) :
    Array (Option AddrExpr) :=
  env.mapIdx fun r oe =>
    if isDefSlot fns ins r then none
    else match oe with
      | none => none
      | some (.scaled i _ _) => if isDefSlot fns ins i.toNat then none else oe
      | some (.disp b _) => if isDefSlot fns ins b.toNat then none else oe
      | some (.baseIdx b i _ _) =>
        if isDefSlot fns ins b.toNat || isDefSlot fns ins i.toNat then none else oe

/-- Full 64-bit mask constant. -/
def amodeFullMask64 : UInt64 := 0xffffffffffffffff

/-- Compute any new symbolic address binding produced by `ins` from pre-state `env`. -/
def amodeNewDef? (env : Array (Option AddrExpr)) (ins : Instr) : Option (Slot × AddrExpr) :=
  match ins with
  | .shlI d a amt m =>
    if m == amodeFullMask64 && (amt == 2 || amt == 3) then
      match env.getD a.toNat none with
      | some (.disp b off) => some (d, .scaled b amt (off <<< amt.toUInt64))
      | _ => some (d, .scaled a amt 0)
    else none
  | .addI d a imm m =>
    if m == amodeFullMask64 then
      match env.getD a.toNat none with
      | some (.disp b off) => some (d, .disp b (off + imm))
      | some (.scaled i sh off) => some (d, .scaled i sh (off + imm))
      | some (.baseIdx b i sh off) => some (d, .baseIdx b i sh (off + imm))
      | none => some (d, .disp a imm)
    else none
  | .addM d a b m =>
    if m == amodeFullMask64 then
      match env.getD a.toNat none, env.getD b.toNat none with
      | none, some (.scaled i sh off) => some (d, .baseIdx a i sh off)
      | some (.scaled i sh off), none => some (d, .baseIdx b i sh off)
      | some (.disp base off1), some (.scaled i sh off2) =>
        some (d, .baseIdx base i sh (off1 + off2))
      | some (.scaled i sh off2), some (.disp base off1) =>
        some (d, .baseIdx base i sh (off1 + off2))
      | some (.disp base off), none => some (d, .baseIdx base b 0 off)
      | none, some (.disp base off) => some (d, .baseIdx base a 0 off)
      | none, none => some (d, .baseIdx a b 0 0)
      | _, _ => none
    else none
  | _ => none

/-- Advance symbolic address environment `env` across `ins` (clearing at barriers). -/
def amodeStepEnv (fns : Array FnInfo) (ns : Nat) (env : Array (Option AddrExpr))
    (ins : Instr) : Array (Option AddrExpr) :=
  if isAmodeBarrier ins then
    Array.replicate ns none
  else
    let nd := amodeNewDef? env ins
    let env1 := killAmodeDefs fns env ins
    match nd with
    | some (d, e) =>
      if d.toNat < ns && e.valid ns && !e.usesSlot d.toNat then
        env1.setIfInBounds d.toNat (some e)
      else env1
    | none => env1

/-- Check slot fits in packed 1-byte register operand (`< 256`). -/
@[inline] def amodeRegOk (s : Slot) : Bool := s.toNat < 256

/-- Check unsigned displacement fits in packed 32-bit immediate (`≤ 0xffffffff`). -/
@[inline] def amodeDispOk (off : UInt64) : Bool := off ≤ 0xffffffff

/-- Attempt to fold a memory instruction `ins` using symbolic address environment `env`. -/
def foldInstrWithEnv (env : Array (Option AddrExpr)) (ins : Instr) : Option Instr :=
  match ins with
  | .ld8 d p m =>
    if amodeRegOk d && m == amodeFullMask64 then
      match env.getD p.toNat none with
      | some (.baseIdx b i 3 off) =>
        if amodeRegOk b && amodeRegOk i && amodeDispOk off then some (.ld8x d b i off m) else none
      | some (.disp b off) =>
        if amodeRegOk b && amodeDispOk off then some (.ld8d d b off m) else none
      | _ => none
    else none
  | .st8 v p =>
    if amodeRegOk v then
      match env.getD p.toNat none with
      | some (.baseIdx b i 3 off) =>
        if amodeRegOk b && amodeRegOk i && amodeDispOk off then some (.st8x v b i off) else none
      | some (.disp b off) =>
        if amodeRegOk b && amodeDispOk off then some (.st8d v b off) else none
      | _ => none
    else none
  | .ld8d d p off0 m =>
    if amodeRegOk d && m == amodeFullMask64 then
      match env.getD p.toNat none with
      | some (.baseIdx b i 3 off) =>
        let tot := off + off0
        if amodeRegOk b && amodeRegOk i && amodeDispOk tot then some (.ld8x d b i tot m) else none
      | some (.disp b off) =>
        let tot := off + off0
        if amodeRegOk b && amodeDispOk tot then some (.ld8d d b tot m) else none
      | _ => none
    else none
  | .st8d v p off0 =>
    if amodeRegOk v then
      match env.getD p.toNat none with
      | some (.baseIdx b i 3 off) =>
        let tot := off + off0
        if amodeRegOk b && amodeRegOk i && amodeDispOk tot then some (.st8x v b i tot) else none
      | some (.disp b off) =>
        let tot := off + off0
        if amodeRegOk b && amodeDispOk tot then some (.st8d v b tot) else none
      | _ => none
    else none
  | .ld4 d p m =>
    if amodeRegOk d && m == 0xffffffff then
      match env.getD p.toNat none with
      | some (.baseIdx b i 2 off) =>
        if amodeRegOk b && amodeRegOk i && amodeDispOk off then some (.ld4x d b i off m) else none
      | some (.disp b off) =>
        if amodeRegOk b && amodeDispOk off then some (.ld4d d b off m) else none
      | _ => none
    else none
  | .st4 v p =>
    if amodeRegOk v then
      match env.getD p.toNat none with
      | some (.baseIdx b i 2 off) =>
        if amodeRegOk b && amodeRegOk i && amodeDispOk off then some (.st4x v b i off) else none
      | some (.disp b off) =>
        if amodeRegOk b && amodeDispOk off then some (.st4d v b off) else none
      | _ => none
    else none
  | .ld4d d p off0 m =>
    if amodeRegOk d && m == 0xffffffff then
      match env.getD p.toNat none with
      | some (.baseIdx b i 2 off) =>
        let tot := off + off0
        if amodeRegOk b && amodeRegOk i && amodeDispOk tot then some (.ld4x d b i tot m) else none
      | some (.disp b off) =>
        let tot := off + off0
        if amodeRegOk b && amodeDispOk tot then some (.ld4d d b tot m) else none
      | _ => none
    else none
  | .st4d v p off0 =>
    if amodeRegOk v then
      match env.getD p.toNat none with
      | some (.baseIdx b i 2 off) =>
        let tot := off + off0
        if amodeRegOk b && amodeRegOk i && amodeDispOk tot then some (.st4x v b i tot) else none
      | some (.disp b off) =>
        let tot := off + off0
        if amodeRegOk b && amodeDispOk tot then some (.st4d v b tot) else none
      | _ => none
    else none
  | .ld1 d p m =>
    if amodeRegOk d && m == 0xff then
      match env.getD p.toNat none with
      | some (.baseIdx b i 0 off) =>
        if amodeRegOk b && amodeRegOk i && amodeDispOk off then some (.ld1x d b i off m) else none
      | some (.disp b off) =>
        if amodeRegOk b && amodeDispOk off then some (.ld1d d b off m) else none
      | _ => none
    else none
  | .st1 v p =>
    if amodeRegOk v then
      match env.getD p.toNat none with
      | some (.baseIdx b i 0 off) =>
        if amodeRegOk b && amodeRegOk i && amodeDispOk off then some (.st1x v b i off) else none
      | some (.disp b off) =>
        if amodeRegOk b && amodeDispOk off then some (.st1d v b off) else none
      | _ => none
    else none
  | .ld1d d p off0 m =>
    if amodeRegOk d && m == 0xff then
      match env.getD p.toNat none with
      | some (.baseIdx b i 0 off) =>
        let tot := off + off0
        if amodeRegOk b && amodeRegOk i && amodeDispOk tot then some (.ld1x d b i tot m) else none
      | some (.disp b off) =>
        let tot := off + off0
        if amodeRegOk b && amodeDispOk tot then some (.ld1d d b tot m) else none
      | _ => none
    else none
  | .st1d v p off0 =>
    if amodeRegOk v then
      match env.getD p.toNat none with
      | some (.baseIdx b i 0 off) =>
        let tot := off + off0
        if amodeRegOk b && amodeRegOk i && amodeDispOk tot then some (.st1x v b i tot) else none
      | some (.disp b off) =>
        let tot := off + off0
        if amodeRegOk b && amodeDispOk tot then some (.st1d v b tot) else none
      | _ => none
    else none
  | _ => none

/-- Compute the pre-state symbolic address environment at each local offset `k` of `slice`. -/
def amodeEnvLoop (fns : Array FnInfo) (ns : Nat) (targets : Array Bool)
    (slice : Array Instr) : Nat → Array (Option AddrExpr) → Array (Array (Option AddrExpr)) →
    Array (Array (Option AddrExpr))
  | k, env, acc =>
    if hk : k < slice.size then
      let envIn := if k == 0 || targets.getD k false then Array.replicate ns none else env
      let envNext := amodeStepEnv fns ns envIn slice[k]
      amodeEnvLoop fns ns targets slice (k + 1) envNext (acc.push envIn)
    else acc
termination_by k => slice.size - k

/-- Pre-state symbolic address environments for all offsets in `slice`. -/
def computeAmodeEnvs (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr) :
    Array (Array (Option AddrExpr)) :=
  let targets := computeTargets fn.entry.toNat slice
  amodeEnvLoop fns fn.numSlots.toNat targets slice 0
    (Array.replicate fn.numSlots.toNat none) (Array.mkEmpty slice.size)

/-- Trusted Boolean validator for Stage-1 1-to-1 address-mode folding on a single function slice. -/
def checkFoldSlice (fns : Array FnInfo) (fn : FnInfo) (slice out : Array Instr) : Bool :=
  let n := slice.size
  out.size == n &&
  let envs := computeAmodeEnvs fns fn slice
  allBelow n fun k =>
    let ins := slice.getD k .trap
    let ins' := out.getD k .trap
    ins' == ins || foldInstrWithEnv (envs.getD k #[]) ins == some ins'

/-- Check that every function in `P'` is a valid Stage-1 address-mode fold of `P`. -/
def checkFoldProg (P P' : Prog) : Bool :=
  P'.fns == P.fns &&
  P'.fnNames == P.fnNames &&
  P'.code.size == P.code.size &&
  allBelow P.fns.size fun i =>
    match P.fns[i]? with
    | none => false
    | some fn =>
      checkFoldSlice P.fns fn (extractSlice P.code fn) (extractSlice P'.code fn)

/-! ## 2. Trusted Stage-2 Dead Pure Address-Op Elimination (`verifyDeadElim0`) -/

/-- Pure single-def address-arithmetic instructions eligible for dead-def elimination. -/
def isElimPure : Instr → Option Slot
  | .addM d .. | .addI d .. | .shlI d .. => some d
  | _ => none

/-- Trusted Boolean validator for one round of dead pure-instruction elimination on a `0`-based
function slice `slice → out` with backward liveness `liveIn` and mapping `pcMap`. -/
def verifyDeadElim0 (fns : Array FnInfo) (fn : FnInfo) (slice out : Array Instr)
    (liveIn : Array (Array Bool)) (pcMap : Array Nat) : Bool :=
  let n := slice.size
  let fn0 : FnInfo := { fn with entry := 0, codeLen := UInt32.ofNat n }
  let fnOut : FnInfo := { fn with entry := 0, codeLen := UInt32.ofNat out.size }
  0 < n && 0 < out.size && out.size ≤ n &&
  pcMap.size == n &&
  checkFnLive fns fn0 slice liveIn &&
  pcMap.getD 0 1 == 0 &&
  isTerm (out.getD (out.size - 1) .trap) &&
  wfRange out fns fnOut 0 out.size &&
  allBelow n fun k =>
    let j := pcMap.getD k out.size
    if !(j < out.size) then false
    else
      let ins := slice[k]!
      let dropped :=
        match isElimPure ins with
        | some d =>
          k + 1 < n && deadAt liveIn (k + 1) d && pcMap.getD (k + 1) out.size == j
        | none => false
      if dropped then true
      else
        let fallOk :=
          if isTerm ins then true
          else k + 1 < n && j + 1 < out.size && pcMap.getD (k + 1) out.size == j + 1
        let tgtOk :=
          match instrTgt? ins with
          | none => true
          | some tgt => tgt.toNat < n && pcMap.getD tgt.toNat out.size < out.size
        out[j]! == remapInstr pcMap 0 0 ins && fallOk && tgtOk

/-- Untrusted single-round dead pure-instruction elimination on a `0`-based slice,
never dropping offsets marked in `prot`. -/
def elimDeadSlice0Raw (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (prot : Array Bool) : Array Instr × Array (Array Bool) × Array Nat × Bool :=
  let n := slice.size
  let fn0 : FnInfo := { fn with entry := 0, codeLen := UInt32.ofNat n }
  let liveIn := (computeLiveHintsBits fns fn0 slice).map (bitsToRow fn.numSlots.toNat)
  let (kept, pcMap, didDrop) := Id.run do
    let mut out : Array Instr := Array.mkEmpty n
    let mut pm : Array Nat := Array.replicate n 0
    let mut droppedAny := false
    for k in [:n] do
      let ins := slice.getD k .trap
      pm := pm.setIfInBounds k out.size
      let canDrop :=
        !(prot.getD k false) &&
        match isElimPure ins with
        | some d => k + 1 < n && deadAt liveIn (k + 1) d
        | none => false
      if canDrop then
        droppedAny := true
      else
        out := out.push ins
    return (out, pm, droppedAny)
  if !didDrop then (slice, liveIn, Array.range n, false)
  else (kept.map (remapInstr pcMap 0 0), liveIn, pcMap, true)

/-- Checked single-round dead pure-instruction elimination on a `0`-based slice. -/
def elimDeadSlice0Checked (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (prot : Array Bool) : Array Instr × Array Bool × Bool :=
  let (out, liveIn, pcMap, didDrop) := elimDeadSlice0Raw fns fn slice prot
  if didDrop && verifyDeadElim0 fns fn slice out liveIn pcMap then
    let prot' := Id.run do
      let mut p := Array.replicate out.size false
      for k in [:slice.size] do
        if prot.getD k false then
          let j := pcMap.getD k out.size
          if j < out.size then p := p.setIfInBounds j true
      return p
    (out, prot', true)
  else
    (slice, prot, false)

/-! ## 3. Kernel-Region Protection & Profitability-Filtered Driver (`fuseAmode`) -/

/-- Mark `[lo, hi]` inclusive in `arr` (clamped to `arr.size`). -/
def markRange (arr : Array Bool) (lo hi : Nat) : Array Bool := Id.run do
  let mut a := arr
  let hi' := min hi (a.size - 1)
  if a.size == 0 || lo > hi' then return a
  for k in [lo : hi' + 1] do
    a := a.setIfInBounds k true
  return a

/-- Find the maximum offset in `slice` whose jump target lands on `entry + hdr` or `entry + lo`,
ensuring loop bodies whose `exitOff < headerOff` are protected through their back-edge latch. -/
def findBackEdgeHi (entry : Nat) (slice : Array Instr) (hdr lo hi : Nat) : Nat :=
  Id.run do
    let mut best := hi
    for k in [:slice.size] do
      match instrTgt? (slice.getD k .trap) with
      | some tgt =>
        let t := tgt.toNat
        if t == entry + hdr || t == entry + lo then
          if k > best then best := k
      | none => pure ()
    return best

/-- Extract `(headerOff, lo, hi)` for a recognized `StdKernelDesc`. -/
def stdKernelSpan : StdKernelDesc → Option (Nat × Nat × Nat)
  | .mem d =>
    let lo := min d.headerOff d.bodyOff
    let hi := max (max d.headerOff d.bodyOff) d.exitOff
    some (d.headerOff, lo, hi)
  | .limbAdd d => some (d.headerOff, min d.headerOff d.exitOff, max d.headerOff d.exitOff)
  | .addMul d => some (d.headerOff, min d.headerOff d.exitOff, max d.headerOff d.exitOff)
  | .scan (.u64AndNz d) =>
    some (d.headerOff, min d.headerOff (min d.foundOff d.exitOff),
      max (max d.headerOff d.foundOff) d.exitOff)
  | .scan (.u8Ws d) =>
    some (d.headerOff, min d.headerOff (min d.eofOff d.nonWsOff),
      max (max d.headerOff d.eofOff) d.nonWsOff)
  | .scan (.u8WsRot d) =>
    some (d.headerOff, min d.headerOff (min d.eofOff d.nonWsOff),
      max (max d.headerOff d.eofOff) d.nonWsOff)
  | .scan (.u8Dec d) =>
    some (d.headerOff, min d.headerOff (min d.nonDigOff (min d.ovfOff d.eofOff)),
      max (max d.headerOff d.nonDigOff) (max d.ovfOff d.eofOff))
  | .scan (.u32OrEq d) =>
    some (d.headerOff, min d.headerOff d.exitOff, max d.headerOff d.exitOff)
  | .scan (.u32ShlEq d) =>
    some (d.headerOff, min d.headerOff (min d.foundOff d.exitOff),
      max (max d.headerOff d.foundOff) d.exitOff)
  | .leb128 d =>
    let lo := min (min d.headerOff d.contOff) (min d.doneOff d.failOff)
    let hi := max (max d.headerOff d.contOff) (max d.doneOff d.failOff)
    some (d.headerOff, lo, hi)
  | .memBit d =>
    let lo := min (min d.headerOff d.bodyOff) d.exitOff
    let hi := max (max d.headerOff d.bodyOff) d.exitOff
    some (d.headerOff, lo, hi)
  | .indirectScan (.u32U8 d) =>
    some (d.headerOff, min d.headerOff (min d.foundOff d.exitOff),
      max (max d.headerOff d.foundOff) d.exitOff)
  | .indirectScan (.i32AbsScan d) =>
    some (d.headerOff, min d.headerOff (min d.nonNegOff (min d.zeroOff d.failOff)),
      max (max d.headerOff d.nonNegOff) (max d.zeroOff d.failOff))
  | .indirectScan (.i32AbsClear d) =>
    some (d.headerOff, min d.headerOff d.exitOff, max d.headerOff d.exitOff)
  | .indirectScan (.u32U32Count d) =>
    some (d.headerOff, min d.headerOff (min d.exitSkipOff d.exitHitOff),
      max (max d.headerOff d.exitSkipOff) d.exitHitOff)
  | .indirectScan (.link32U8 d) =>
    some (d.headerOff, min d.headerOff (min d.breakOff d.endOff),
      max (max d.headerOff d.breakOff) d.endOff)
  | .sortShift d =>
    some (d.headerOff, min d.headerOff d.exitOff, max (d.headerOff + 11) d.exitOff)
  | .natGcd | .float64 _ => none

/-- Compute per-function protection masks for all already-recognized macro-kernels in `P`,
plus a boolean array marking functions that contain whole-function or loop kernels. -/
def computeKernelProt (P : Prog) : Array (Array Bool) × Array Bool := Id.run do
  let mut prot : Array (Array Bool) :=
    P.fns.map fun fn => Array.replicate fn.codeLen.toNat false
  let mut wholeFn : Array Bool := Array.replicate P.fns.size false
  let wfClosed := P.wf && progClosed P
  if !wfClosed then return (prot, wholeFn)
  let dirtyOk := checkProgLiveEntry P
  -- 1. Whole-function canonical `bn_divmod` (`natDivOpcode`)
  for fnIdx in findBnDivModFns P do
    if fnIdx < P.fns.size then
      wholeFn := wholeFn.setIfInBounds fnIdx true
      prot := prot.setIfInBounds fnIdx (Array.replicate P.fns[fnIdx]!.codeLen.toNat true)
  -- 2. `LimbKernel` (`limbOpcode`) loop ranges
  let mut skipPcs := Array.replicate P.code.size false
  if dirtyOk then
    for (fnIdx, d) in recognizeProgLimbKernels P do
      if fnIdx < P.fns.size then
        let fn := P.fns[fnIdx]!
        let sl := extractSlice P.code fn
        let lo := min d.headerOff (min d.bodyOff d.exitOff)
        let hi := findBackEdgeHi fn.entry.toNat sl d.headerOff lo
          (max (max d.headerOff d.bodyOff) d.exitOff)
        prot := prot.modify fnIdx (fun a => markRange a (lo - 2) (hi + 1))
        let pc := fn.entry.toNat + d.headerOff
        if pc < skipPcs.size then skipPcs := skipPcs.setIfInBounds pc true
  for fnIdx in findBnDivModFns P do
    if fnIdx < P.fns.size then
      let pc := P.fns[fnIdx]!.entry.toNat
      if pc < skipPcs.size then skipPcs := skipPcs.setIfInBounds pc true
  -- 3. Unified `StdKernel` (`stdKernelOpcode`) functions & loop ranges
  for (_, ent) in recognizeProgStdKernels P dirtyOk skipPcs do
    let fnIdx := ent.fnIdx.toNat
    if fnIdx < P.fns.size then
      match ent.desc with
      | .natGcd =>
        for cIdx in collectCallClosure P fnIdx do
          if cIdx < P.fns.size then
            wholeFn := wholeFn.setIfInBounds cIdx true
            prot := prot.setIfInBounds cIdx (Array.replicate P.fns[cIdx]!.codeLen.toNat true)
      | .float64 _ =>
        wholeFn := wholeFn.setIfInBounds fnIdx true
        prot := prot.setIfInBounds fnIdx (Array.replicate P.fns[fnIdx]!.codeLen.toNat true)
      | other =>
        match stdKernelSpan other with
        | some (hdr, lo, hi) =>
          let fn := P.fns[fnIdx]!
          let sl := extractSlice P.code fn
          let hi' := findBackEdgeHi fn.entry.toNat sl hdr lo hi
          -- Expand loop range conservatively by 2 ops before header in case of setup/latch ops.
          prot := prot.modify fnIdx (fun a => markRange a (lo - 2) (hi' + 1))
        | none => pure ()
  -- 4. Also protect standalone `MemBitKernel` and `ScanKernel` loops (even when `dirtyOk = false`
  --    on un-slot-allocated programs tested directly by `MemBitKernelTest` / `ScanLimbKernelTest`).
  for (fnIdx, d) in recognizeProgMemBitKernels P do
    if fnIdx < P.fns.size then
      if let some (hdr, lo, hi) := stdKernelSpan (.memBit d) then
        let fn := P.fns[fnIdx]!
        let sl := extractSlice P.code fn
        let hi' := findBackEdgeHi fn.entry.toNat sl hdr lo hi
        prot := prot.modify fnIdx (fun a => markRange a (lo - 2) (hi' + 1))
  for (fnIdx, d) in recognizeProgScanKernels P do
    if fnIdx < P.fns.size then
      if let some (hdr, lo, hi) := stdKernelSpan (.scan d) then
        let fn := P.fns[fnIdx]!
        let sl := extractSlice P.code fn
        let hi' := findBackEdgeHi fn.entry.toNat sl hdr lo hi
        prot := prot.modify fnIdx (fun a => markRange a (lo - 2) (hi' + 1))
  return (prot, wholeFn)

/-- Extract the address register read by a foldable load/store instruction. -/
def memAddrSlot? : Instr → Option Slot
  | .ld8 _ p _ | .st8 _ p | .ld8d _ p _ _ | .st8d _ p _
  | .ld4 _ p _ | .st4 _ p | .ld4d _ p _ _ | .st4d _ p _
  | .ld1 _ p _ | .st1 _ p | .ld1d _ p _ _ | .st1d _ p _ => some p
  | _ => none

/-- Check whether a folded address-mode instruction packs inline into `Pack64` without `coldOpcode`
(`255`) escape (`st8x` = 138, `ld4x` = 4, `st4x` = 22, `ld4d` = 139 are primary-42; `ld8x` = 137 is
secondary in `stepPackSecondary` and guarded below against cannibalizing chained superops). -/
def isPrimaryPackableAmode : Instr → Bool
  | .ld8x d b i disp m =>
    d.toNat < 256 && b.toNat < 256 && i.toNat < 256 &&
      disp.toNat < 2 ^ 32 && m == 0xffffffffffffffff
  | .st8x v b i disp =>
    v.toNat < 256 && b.toNat < 256 && i.toNat < 256 && disp.toNat < 2 ^ 32
  | .ld4x d b i disp m =>
    d.toNat < 256 && b.toNat < 256 && i.toNat < 256 &&
      disp.toNat < 2 ^ 32 && m == 0xffffffff
  | .st4x v b i disp =>
    v.toNat < 256 && b.toNat < 256 && i.toNat < 256 && disp.toNat < 2 ^ 32
  | .ld4d d b disp m =>
    d.toNat < 256 && b.toNat < 256 && disp.toNat < 2 ^ 32 && m == 0xffffffff
  | _ => false

/-- True iff `slice[k0..k0+2]` forms a non-target `Pack64` `op 60` (`addM64 + ld8 + subb`,
`triAddLdSubb`) single-dispatch chained superop. -/
def isOp60SuperAt (slice : Array Instr) (targets : Array Bool) (k0 : Nat) : Bool :=
  k0 + 2 < slice.size && !(targets.getD (k0 + 1) false) && !(targets.getD (k0 + 2) false) &&
    match slice.getD k0 .trap, slice.getD (k0 + 1) .trap, slice.getD (k0 + 2) .trap with
    | .addM d1 a1 a2 m1, .ld8 d2 p m2, .subb s1 s2 a b c m3 =>
      m1 == amodeFullMask64 && m2 == amodeFullMask64 && m3 == amodeFullMask64 &&
        amodeRegOk d1 && amodeRegOk a1 && amodeRegOk a2 &&
        amodeRegOk d2 && amodeRegOk s1 && amodeRegOk s2 &&
        amodeRegOk a && amodeRegOk b && amodeRegOk c &&
        d1 == p && d2 == a && d2 != b && d2 != c && d1 != b && d1 != c
    | _, _, _ => false

/-- Syntactic check for a non-target `op 38` (`addM64 + ld8 + st8`, `triAddLdSt8`) triple. -/
def isOp38ShapeAt (slice : Array Instr) (targets : Array Bool) (k0 : Nat) : Bool :=
  k0 + 3 < slice.size && !(targets.getD (k0 + 1) false) && !(targets.getD (k0 + 2) false) &&
    match slice.getD k0 .trap, slice.getD (k0 + 1) .trap, slice.getD (k0 + 2) .trap with
    | .addM d1 a1 a2 m1, .ld8 d2 p m2, .st8 v dst =>
      m1 == amodeFullMask64 && m2 == amodeFullMask64 &&
        amodeRegOk d1 && amodeRegOk a1 && amodeRegOk a2 &&
        amodeRegOk d2 && amodeRegOk v && amodeRegOk dst &&
        d1 == p && d2 == v && d2 != dst && d1 != dst
    | _, _, _ => false

/-- Exact `skipDead = 3` liveness-verified check for primary `op 38` (`addM64 + ld8 + st8`). -/
def isOp38SuperAt (slice : Array Instr) (targets : Array Bool)
    (origLive : Array (Array UInt64)) (k0 : Nat) : Bool :=
  isOp38ShapeAt slice targets k0 &&
    match slice.getD k0 .trap, slice.getD (k0 + 1) .trap with
    | .addM d1 .., .ld8 d2 .. =>
      !(liveBitGet (origLive.getD (k0 + 3) #[]) d1.toNat) &&
        !(liveBitGet (origLive.getD (k0 + 3) #[]) d2.toNat)
    | _, _ => false

/-- True iff folding `ins` at `k` into `fIns` (`ld8x`/`st8x`) would cannibalize an `op 60`
(`addM64 + ld8 + subb`) or primary `op 38` (`addM64 + ld8 + st8`, `skipDead = 3`) superop. -/
def blocksChainedSuperOp (slice : Array Instr) (targets : Array Bool)
    (origLive : Array (Array UInt64)) (k : Nat) (ins fIns : Instr) : Bool :=
  match ins, fIns with
  | .ld8 .., .ld8x .. =>
    k > 0 && (isOp60SuperAt slice targets (k - 1) || isOp38SuperAt slice targets origLive (k - 1))
  | .st8 .., .st8x .. =>
    k ≥ 2 && isOp38SuperAt slice targets origLive (k - 2)
  | _, _ => false

/-- Compute profitability-filtered Stage-1 folded slice for a single function:
only keeps a folded load/store if (a) the folded instruction packs inline without `coldOpcode`
escape (`isPrimaryPackableAmode`) and does not cannibalize an `op 60` (`addM64 + ld8 + subb`)
or primary `op 38` (`addM64 + ld8 + st8`) superop (`blocksChainedSuperOp`), (b) its address
register's defining op in the same basic block is unprotected and becomes dead after folding,
and (c) if that `addM` immediately follows a `shlI` defining one of its operands (which `Pack64`
already fuses into `op 2`/`op 5`/`op 7`), the `shlI` temporary also becomes dead. -/
def foldAmodeSliceRaw (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (prot : Array Bool) : Array Instr × Bool :=
  let n := slice.size
  let ns := fn.numSlots.toNat
  let targets := computeTargets fn.entry.toNat slice
  let envs := computeAmodeEnvs fns fn slice
  let hasOp38Cand : Bool := Id.run do
    for k0 in [:n] do
      if isOp38ShapeAt slice targets k0 then return true
    return false
  let origLive := if hasOp38Cand then computeLiveHintsBits fns fn slice else #[]
  -- Tentative fold of every non-protected eligible memory op, tracking last-def PC of each slot.
  let (tent, defPc, anyTent) := Id.run do
    let mut out : Array Instr := Array.mkEmpty n
    let mut lastDef : Array (Option Nat) := Array.replicate ns none
    let mut addrDef : Array (Option Nat) := Array.replicate n none
    let mut anyF := false
    for k in [:n] do
      if k == 0 || targets.getD k false then
        lastDef := Array.replicate ns none
      let ins := slice.getD k .trap
      let folded? :=
        if prot.getD k false then none
        else
          match foldInstrWithEnv (envs.getD k #[]) ins with
          | some fIns =>
            if isPrimaryPackableAmode fIns &&
                !(blocksChainedSuperOp slice targets origLive k ins fIns) then
              some fIns
            else none
          | none => none
      match folded? with
      | some fIns =>
        out := out.push fIns
        anyF := true
        match memAddrSlot? ins with
        | some p => addrDef := addrDef.setIfInBounds k (lastDef.getD p.toNat none)
        | none => pure ()
      | none =>
        out := out.push ins
      if isAmodeBarrier ins then
        lastDef := Array.replicate ns none
      else
        match isElimPure ins with
        | some d => lastDef := lastDef.setIfInBounds d.toNat (some k)
        | none =>
          for v in [:ns] do
            if isDefSlot fns ins v then
              lastDef := lastDef.setIfInBounds v none
    return (out, addrDef, anyF)
  if !anyTent then (slice, false)
  else
    -- Pass 1 liveness on `tent`: identify which `addM`/`addI`/`shlI` defs became dead.
    let liveBits := computeLiveHintsBits fns fn tent
    -- Pass 2 liveness on `tentNoDead`: neutralize dead `addM`/`addI` defs to `.movI d 0` (0 uses,
    -- same PCs) so shared `shlI` temporaries whose only remaining uses were dead `addM`s show up
    -- accurately as dead!
    let tentNoDead : Array Instr := Id.run do
      let mut arr := tent
      for k in [:n] do
        if !(prot.getD k false) && k + 1 < n then
          match isElimPure (arr.getD k .trap) with
          | some d =>
            if !(liveBitGet (liveBits.getD (k + 1) #[]) d.toNat) then
              arr := arr.setIfInBounds k (.movI d 0)
          | none => pure ()
      return arr
    let liveBits2 := computeLiveHintsBits fns fn tentNoDead
    let (finalOut, anyKept) := Id.run do
      let mut out : Array Instr := Array.mkEmpty n
      let mut keptAny := false
      for k in [:n] do
        let ins := slice.getD k .trap
        let tIns := tent.getD k ins
        if tIns == ins then
          out := out.push ins
        else
          let keep :=
            match defPc.getD k none with
            | some dpc =>
              if prot.getD dpc false then false
              else
                let defIns := slice.getD dpc .trap
                match isElimPure defIns with
                | some d =>
                  let addrDead :=
                    dpc + 1 < n && !(liveBitGet (liveBits.getD (dpc + 1) #[]) d.toNat)
                  if !addrDead then false
                  else
                    -- Avoid stranding an adjacent `shlI` that `Pack64` fuses with `addM` into
                    -- single-dispatch superops (`op 2`, `op 5`, `op 7`).
                    match defIns with
                    | .addM _ a1 a2 _ =>
                      if dpc > 0 && !(targets.getD dpc false) then
                        match slice.getD (dpc - 1) .trap with
                        | .shlI shlD _ _ _ =>
                          if shlD == a1 || shlD == a2 then
                            !(prot.getD (dpc - 1) false) &&
                              !(liveBitGet (liveBits2.getD dpc #[]) shlD.toNat)
                          else true
                        | _ => true
                      else true
                    | _ => true
                | none => false
            | none => false
          if keep then
            out := out.push tIns
            keptAny := true
          else
            out := out.push ins
      return (out, keptAny)
    (finalOut, anyKept)

/-- Stage 1: Verified 1-to-1 block-local address-mode folding across `P`. -/
def foldAmodeProg (P : Prog) (prot : Array (Array Bool)) (wholeFn : Array Bool) : Prog :=
  if !P.wf || !progClosed P || P.fns.size == 0 then P
  else
    let (code', anyF) := Id.run do
      let mut c := P.code
      let mut anyChg := false
      for i in [:P.fns.size] do
        if !(wholeFn.getD i false) then
          let fn := P.fns[i]!
          let slice := extractSlice P.code fn
          let (folded, chg) := foldAmodeSliceRaw P.fns fn slice (prot.getD i #[])
          if chg && checkFoldSlice P.fns fn slice folded then
            let e := fn.entry.toNat
            if e + folded.size ≤ c.size then
              for k in [:folded.size] do
                c := c.setIfInBounds (e + k) (folded.getD k .trap)
              anyChg := true
      return (c, anyChg)
    if !anyF then P
    else
      let P' : Prog := { P with code := code' }
      if checkFoldProg P P' && P'.wf && progClosed P' then P' else P

/-- Remap every local branch target of `slice` from `oldEntry` to `newEntry` (`FuseAmode` copy). -/
def amodeRemapFnSlice (slice : Array Instr) (oldEntry newEntry : Nat) : Array Instr :=
  if oldEntry == newEntry then slice
  else
    slice.map fun ins =>
      match instrTgt? ins with
      | none => ins
      | some tgt =>
        let tn := tgt.toNat
        if tn ≥ oldEntry && tn - oldEntry < slice.size then
          let newTgt := UInt32.ofNat (newEntry + (tn - oldEntry))
          match ins with
          | .jmp _ => .jmp newTgt
          | .jnz c _ => .jnz c newTgt
          | .jeq a b _ => .jeq a b newTgt
          | .jne a b _ => .jne a b newTgt
          | .jult a b _ => .jult a b newTgt
          | .juge a b _ => .juge a b newTgt
          | .jeqI a imm _ => .jeqI a imm newTgt
          | .jneI a imm _ => .jneI a imm newTgt
          | .jtst a imm _ => .jtst a imm newTgt
          | .jntst a imm _ => .jntst a imm newTgt
          | .jvgt b i _ => .jvgt b i newTgt
          | .jvge b i _ => .jvge b i newTgt
          | .jsgt8 a _ => .jsgt8 a newTgt
          | .jslt8 a _ => .jslt8 a newTgt
          | .incjlt i lim _ => .incjlt i lim newTgt
          | other => other
        else ins

/-- Pack `0`-based slices into a contiguous `Prog` (`FuseAmode` copy). -/
def amodePackSlices0 (fnNames : Array String) (fns : Array FnInfo)
    (slices : Array (Array Instr)) : Prog :=
  let rec go (i newEntry : Nat) (codeAcc : Array Instr) (fnsAcc : Array FnInfo) : Prog :=
    if hi : i < fns.size then
      let fn := fns[i]
      let sl := slices.getD i #[]
      let remapped := amodeRemapFnSlice sl 0 newEntry
      let fn' : FnInfo :=
        { fn with entry := UInt32.ofNat newEntry, codeLen := UInt32.ofNat remapped.size }
      go (i + 1) (newEntry + remapped.size)
        (remapped.foldl Array.push codeAcc) (fnsAcc.push fn')
    else
      { code := codeAcc, fns := fnsAcc, fnNames := fnNames }
  termination_by fns.size - i
  let tot := slices.foldl (fun acc s => acc + s.size) 0
  go 0 0 (Array.mkEmpty tot) (Array.mkEmpty fns.size)

/-- Per-function `0`-based dead-eliminated slices (`Array.ofFn` for clean proof indexing). -/
def elimDeadSlices0 (P : Prog) (prot : Array (Array Bool)) (wholeFn : Array Bool) :
    Array (Array Instr) :=
  Array.ofFn fun i : Fin P.fns.size =>
    let fn := P.fns[i.1]
    let s0 := amodeRemapFnSlice (extractSlice P.code fn) fn.entry.toNat 0
    if wholeFn.getD i.1 false then s0
    else (elimDeadSlice0Checked P.fns fn s0 (prot.getD i.1 #[])).1

/-- Per-function updated protection masks after one round of `elimDeadSlice0Checked`. -/
def elimDeadProt0 (P : Prog) (prot : Array (Array Bool)) (wholeFn : Array Bool) :
    Array (Array Bool) :=
  Array.ofFn fun i : Fin P.fns.size =>
    let fn := P.fns[i.1]
    let s0 := amodeRemapFnSlice (extractSlice P.code fn) fn.entry.toNat 0
    if wholeFn.getD i.1 false then prot.getD i.1 #[]
    else (elimDeadSlice0Checked P.fns fn s0 (prot.getD i.1 #[])).2.1

/-- Check whether any function dropped at least one instruction in `elimDeadSlices0`. -/
def elimDeadAnyDropped (P : Prog) (slices0 : Array (Array Instr)) : Bool :=
  allBelow P.fns.size (fun i =>
    match P.fns[i]?, slices0[i]? with
    | some fn, some sl => sl.size == fn.codeLen.toNat
    | _, _ => true) |> (! ·)

/-- Sum of `codeLen` across all functions in `P`. -/
def amodeTotalCodeLen (P : Prog) : Nat :=
  P.fns.foldl (fun acc fn => acc + fn.codeLen.toNat) 0

/-- Single round of verified dead pure-instruction elimination across `P`. -/
def elimDeadProg1 (P : Prog) (prot : Array (Array Bool)) (wholeFn : Array Bool) :
    Prog × Array (Array Bool) × Bool :=
  if !P.wf || !progClosed P || P.fns.size == 0 || 2 ^ 32 ≤ amodeTotalCodeLen P then (P, prot, false)
  else
    let slices0 := elimDeadSlices0 P prot wholeFn
    if !(elimDeadAnyDropped P slices0) then (P, prot, false)
    else
      let out := amodePackSlices0 P.fnNames P.fns slices0
      if out.wf && progClosed out then
        (out, elimDeadProt0 P prot wholeFn, true)
      else (P, prot, false)

/-- Top-level verified block-local CISC address-mode folding + dead-temp elimination pass
(Stage 1 `foldAmodeProg` + up to 3 rounds of Stage 2 `elimDeadProg1`). -/
def fuseAmode (P : Prog) : Prog :=
  if !P.wf || !progClosed P || P.fns.size == 0 then P
  else
    let (prot, wholeFn) := computeKernelProt P
    let P1 := foldAmodeProg P prot wholeFn
    let (P2, prot2, d1) := elimDeadProg1 P1 prot wholeFn
    if !d1 then P2
    else
      let (P3, prot3, d2) := elimDeadProg1 P2 prot2 wholeFn
      if !d2 then P3
      else (elimDeadProg1 P3 prot3 wholeFn).1

end LeanQbe.T.FastInterp
