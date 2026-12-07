/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.Instr
import LeanQbe.T.FastInterp.Descr
import LeanQbe.T.FastInterp.Compile
import LeanQbe.T.FastInterp.SlotAlloc
import LeanQbe.T.FastInterp.Fuse
import LeanQbe.T.FastInterp.IrPrepass
import LeanQbe.T.FastInterp.MemKernel
import LeanQbe.T.FastInterp.MemKernelLemmas
import LeanQbe.T.Examples.LratBytesProg
import LeanQbe.T.Examples.UnionFindProg
import LeanQbe.T.Examples.Arisca.Src.Module
import LeanQbe.T.Examples.Kissat.Src.Full
meta import LeanQbe.T.FastInterp.Instr
meta import LeanQbe.T.FastInterp.Descr
meta import LeanQbe.T.FastInterp.Compile
meta import LeanQbe.T.FastInterp.SlotAlloc
meta import LeanQbe.T.FastInterp.Fuse
meta import LeanQbe.T.FastInterp.IrPrepass
meta import LeanQbe.T.FastInterp.MemKernel
meta import LeanQbe.T.FastInterp.MemKernelLemmas
meta import LeanQbe.T.Examples.LratBytesProg
meta import LeanQbe.T.Examples.UnionFindProg
meta import LeanQbe.T.Examples.Arisca.Src.Module
meta import LeanQbe.T.Examples.Kissat.Src.Full

/-!
# FastInterp Pure-Bytecode Memory Kernel Tests (`FastInterpMemKernelTest`)

Tests and audits `LeanQbe.T.FastInterp.MemKernel` and `LeanQbe.T.FastInterp.MemKernelLemmas`:
1. Real-program recognition (`recognizeProgMemKernels` + `checkMemSideTable`) on compiled LRAT,
   Arisca, Kissat (5 memory-loop functions), and UnionFind (`0` false positives) across raw and
   `fiPrepassNoInl` + `slotAlloc` + `fuse`.
2. Full 9-kernel coverage (`memzero1/4/8`, `memset1/4/8`, `memcpy1/4/8`), rotated & unrotated,
   `inclusive`, `idx32`, dual-index `sDstIdx?`, and `constFixup?`.
3. Negative validator checks confirming `checkMemKernelAt` rejects malformed headers, bodies,
   clobbers, double stores, calls, and invalid bounds/liveness.
4. Differential parity (`AVM.step` == `execMemKernelFrame` == `execMemKernelHi`) across all 9
   synthetic kernels + real LRAT/Arisca/Kissat kernels + edge cases (`n = 0`, `n = 1`, `n > 16384`
   multi-chunk `memZeroSlice`, `dst == src`, overlapping `memcpy` guard, OOB guard, `idx32` wrap).
5. `#guard_msgs (whitespace := lax) in #print axioms` audit (`<= std3`) on all exported
   `MemKernel` and `MemKernelLemmas` theorems.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterpMemKernelTest

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.UnionFind
open LeanQbe.T.Examples.Arisca.Src.Module
open LeanQbe.T.Examples.Kissat.Src.Full

/-! ## 1. Helpers: Compilation, Frame/Memory Conversion, and `AVM.step` -/

private def compileFused (M : Module) : Option Prog :=
  match FastInterp.compile M with
  | .error _ => none
  | .ok p => some (FastInterp.fuse (FastInterp.slotAlloc p))

private def compileOptFused (M : Module) : Option Prog :=
  compileFused (fiPrepassNoInl M)

private def lratMod : Module := { fns := lratBytesFns, externs := [], exits := [] }
private def ufMod : Module := { fns := ufFns, externs := [], exits := [] }

private def kissatMemFnNames : List String :=
  [ "kissat_fill_u64"
  , "kissat_zero_tables_part1"
  , "kissat_zero_tables_part2"
  , "kissat_walk_init_values"
  , "kissat_move_redundant_pass2" ]

private def kissatMemSubsetMod : Module :=
  { kissatModule with fns := kissatModule.fns.filter fun f => f.name ∈ kissatMemFnNames }

private def isZeroConst : MemKernelOp → Bool
  | .memset (.const 0) => true
  | _ => false

private def isSetOp : MemKernelOp → Bool
  | .memset _ => true
  | _ => false

private def isCpyOp : MemKernelOp → Bool
  | .memcpy _ => true
  | _ => false

private def frameToHi (f : List UInt64) : ByteArray := Id.run do
  let mut ba := ByteArray.emptyWithCapacity (f.length * 8)
  for v in f do
    for j in [:8] do
      ba := ba.push (UInt8.ofNat ((v >>> UInt64.ofNat (8 * j)).toNat % 256))
  return ba

private def hiToFrame (hi : ByteArray) (ns : Nat) : List UInt64 :=
  (List.range ns).map fun s =>
    Id.run do
      let mut acc : UInt64 := 0
      for j in [:8] do
        let b : UInt64 := UInt64.ofNat (hi.get! (s * 8 + j)).toNat
        acc := acc ||| (b <<< UInt64.ofNat (8 * j))
      return acc

private def baToMem64 (ba : ByteArray) : Mem 64 := Id.run do
  let mut m : Mem 64 := ∅
  for addr in [:ba.size] do
    m := m.insert (BitVec.ofNat 64 addr) (ba.get! addr)
  return m

private def mem64MatchesBA (m : Mem 64) (ba : ByteArray) : Bool := Id.run do
  for addr in [:ba.size] do
    match m.get? (BitVec.ofNat 64 addr) with
    | none => return false
    | some b => if b != ba.get! addr then return false
  return true

private def mkPatternBA (sz : Nat) (seed : Nat := 37) : ByteArray := Id.run do
  let mut ba := ByteArray.emptyWithCapacity sz
  for i in [:sz] do
    ba := ba.push (UInt8.ofNat ((i * 13 + seed) % 251 + 1))
  return ba

private def stepAVMUntil (P : Prog) (stopPC : Nat) (fuel : Nat) (s : AVM.State) :
    Option AVM.State :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    if s.pc == stopPC then some s
    else
      match AVM.step P s with
      | .next s' => stepAVMUntil P stopPC fuel' s'
      | _ => none

private def liveFrameEq (ns : Nat) (exitLive : Array Bool) (fA fB : List UInt64) : Bool :=
  (List.range ns).all fun s =>
    !(exitLive.getD s false) || fA.getD s 0 == fB.getD s 0

private def execHi (d : MemKernelDesc) (hi mem : ByteArray) : Option (ByteArray × ByteArray) :=
  if h : hi.size < USize.size then execMemKernelHi d hi mem h else none

private def checkDifferential (P : Prog) (fn : FnInfo) (d : MemKernelDesc)
    (initFrame : List UInt64) (initMem : ByteArray) (fuel : Nat := 20000) : Bool :=
  let sl := extractSlice P.code fn
  let liveIn := computeLiveHints P.fns fn sl
  let exitLive := liveIn.getD d.exitOff #[]
  let hi0 := frameToHi initFrame
  match execMemKernelFrame d initFrame initMem, execHi d hi0 initMem with
  | some (fK, memK), some (hiK, memHi) =>
    let hiFrameK := hiToFrame hiK fn.numSlots.toNat
    let avm0 : AVM.State :=
      { pc := fn.entry.toNat + d.headerOff, frame := initFrame
      , retCount := 0, mem := baToMem64 initMem, stk := [] }
    match stepAVMUntil P (fn.entry.toNat + d.exitOff) fuel avm0 with
    | none => false
    | some avmEnd =>
      memK == memHi &&
      hiFrameK == fK &&
      mem64MatchesBA avmEnd.mem memK &&
      liveFrameEq fn.numSlots.toNat exitLive fK avmEnd.frame
  | _, _ => false

private def findFnKernels (P : Prog) (name : String) : Option (FnInfo × Array MemKernelDesc) :=
  match P.findFn name with
  | none => none
  | some fi =>
    match P.fns[fi]? with
    | none => none
    | some fn => some (fn, recognizeFnMemKernels P fn)

private def setSlots (ns : Nat) (kvs : List (Slot × UInt64)) : List UInt64 :=
  kvs.foldl (fun f (s, v) => f.set s.toNat v) (List.replicate ns 0)

/-! ## 2. Real-Program Pattern Recognition & Side-Table Verification -/

private def checkProgKernels (P : Prog) (minHits : Nat) : Bool :=
  let ks := recognizeProgMemKernels P
  ks.size == minHits && checkMemSideTable P ks

-- LRAT (`lrat_check_bytes`): raw+SA+fuse = 2 (`memzero1`, `memzero8`),
-- opt+SA+fuse = 2 (`memzero1` rot+incl+constFixup, `memset8` rot).
#guard
  match compileFused lratMod, compileOptFused lratMod with
  | some pRaw, some pOpt =>
    let ksRaw := recognizeProgMemKernels pRaw
    let ksOpt := recognizeProgMemKernels pOpt
    let rawOk := checkProgKernels pRaw 2 &&
      ksRaw.any (fun (_, d) => d.width == .w1 && isZeroConst d.op) &&
      ksRaw.any (fun (_, d) => d.width == .w8 && isZeroConst d.op)
    let optOk := checkProgKernels pOpt 2 &&
      ksOpt.any (fun (_, d) =>
        d.width == .w1 && isZeroConst d.op && d.isRotated && d.inclusive &&
        d.constFixup?.isSome) &&
      ksOpt.any (fun (_, d) => d.width == .w8 && isSetOp d.op && d.isRotated)
    rawOk && optOk
  | _, _ => false

-- Arisca (`ar_dzero`, `ar_compact`, `ar_sort_combine`, `ar_build_R`, `ar_dcanon`, `ar_do_gate`,
-- `arisca_check_bytes`): raw+SA+fuse = 8, opt+SA+fuse = 12.
#guard
  match compileFused ariscaModule, compileOptFused ariscaModule with
  | some pRaw, some pOpt =>
    let rawOk := checkProgKernels pRaw 8 &&
      match findFnKernels pRaw "ar_dzero", findFnKernels pRaw "ar_do_gate",
            findFnKernels pRaw "arisca_check_bytes" with
      | some (_, kd), some (_, kg), some (_, kc) =>
        kd.size == 1 && kg.size == 1 && kc.size == 1
      | _, _, _ => false
    let optOk := checkProgKernels pOpt 12 &&
      match findFnKernels pOpt "ar_dzero", findFnKernels pOpt "ar_dcanon",
            findFnKernels pOpt "ar_sort_combine" with
      | some (_, kd), some (_, kc), some (_, ks) =>
        kd.size == 1 && kc.size == 4 && ks.size == 2
      | _, _, _ => false
    rawOk && optOk
  | _, _ => false

-- Kissat 5 memory-loop functions: raw+SA+fuse = 6, opt+SA+fuse = 6
-- (`memset8`, 3x `memzero4`, `memset4`, `memcpy4`).
#guard
  match compileFused kissatMemSubsetMod, compileOptFused kissatMemSubsetMod with
  | some pRaw, some pOpt =>
    let ksOpt := recognizeProgMemKernels pOpt
    let cntZero4 := (ksOpt.filter fun (_, d) => d.width == .w4 && isZeroConst d.op).size
    checkProgKernels pRaw 6 &&
      checkProgKernels pOpt 6 &&
      cntZero4 == 3 &&
      ksOpt.any (fun (_, d) => d.width == .w8 && isSetOp d.op) &&
      ksOpt.any (fun (_, d) => d.width == .w4 && isSetOp d.op && !isZeroConst d.op) &&
      ksOpt.any (fun (_, d) => d.width == .w4 && isCpyOp d.op)
  | _, _ => false

-- UnionFind: 0 hits (0 false positives on pointer-chasing path-halving loops).
#guard
  match compileFused ufMod, compileOptFused ufMod with
  | some pRaw, some pOpt =>
    checkProgKernels pRaw 0 && checkProgKernels pOpt 0
  | _, _ => false

/-! ## 3. Synthetic Full 9-Kernel Suite (`memzero/memset/memcpy` x `1/4/8`) -/

private def mkSingleFnProg (name : String) (numSlots : UInt16) (code : Array Instr)
    (retCount : UInt16 := 0) : Prog :=
  let fn : FnInfo :=
    { entry := 0, codeLen := UInt32.ofNat code.size
    , arity := 4, retCount := retCount, numSlots := numSlots }
  { code := code, fns := #[fn], fnNames := #[name] }

-- Slots: 0 = dstBase, 1 = srcBase / fillVal, 2 = i, 3 = lim, 4 = tmpPtr/off, 5 = tmpVal/off2
private def synthMemZero1 : Prog :=
  mkSingleFnProg "s_mz1" 6 #[
    .juge 2 3 6, .addM 4 0 2 fullMask64, .movI 5 0, .st1 5 4, .addI 2 2 1 fullMask64,
    .jmp 0, .ret 0]

private def synthMemZero4 : Prog :=
  mkSingleFnProg "s_mz4" 6 #[
    .juge 2 3 7, .shlI 4 2 2 fullMask64, .addM 4 0 4 fullMask64, .movI 5 0, .st4 5 4,
    .addI 2 2 1 fullMask64, .jmp 0, .ret 0]

private def synthMemZero8 : Prog :=
  mkSingleFnProg "s_mz8" 6 #[
    .juge 2 3 7, .shlI 4 2 3 fullMask64, .addM 4 0 4 fullMask64, .movI 5 0, .st8 5 4,
    .addI 2 2 1 fullMask64, .jmp 0, .ret 0]

private def synthMemSet1 : Prog :=
  mkSingleFnProg "s_ms1" 6 #[
    .juge 2 3 4, .st1x 1 0 2 0, .addI 2 2 1 fullMask64, .jmp 0, .ret 0]

private def synthMemSet4 : Prog :=
  mkSingleFnProg "s_ms4" 6 #[
    .juge 2 3 4, .st4x 1 0 2 0, .addI 2 2 1 fullMask64, .jmp 0, .ret 0]

private def synthMemSet8 : Prog :=
  mkSingleFnProg "s_ms8" 6 #[
    .juge 2 3 6, .shlI 4 2 3 fullMask64, .addM 4 0 4 fullMask64, .st8 1 4,
    .addI 2 2 1 fullMask64, .jmp 0, .ret 0]

private def synthMemCpy1 : Prog :=
  mkSingleFnProg "s_mc1" 6 #[
    .juge 2 3 5, .ld1x 5 1 2 0 0xff, .st1x 5 0 2 0, .addI 2 2 1 fullMask64,
    .jmp 0, .ret 0]

private def synthMemCpy4 : Prog :=
  mkSingleFnProg "s_mc4" 6 #[
    .juge 2 3 5, .ld4x 5 1 2 0 0xffffffff, .st4x 5 0 2 0, .addI 2 2 1 fullMask64,
    .jmp 0, .ret 0]

private def synthMemCpy8 : Prog :=
  mkSingleFnProg "s_mc8" 7 #[
    .juge 2 3 8, .shlI 4 2 3 fullMask64, .addM 5 1 4 fullMask64, .ld8 6 5 fullMask64,
    .addM 4 0 4 fullMask64, .st8 6 4, .addI 2 2 1 fullMask64, .jmp 0, .ret 0]

-- Rotated `incjlt` + dual-index `memcpy4` (`dst[j] = src[i]`, `j = slot 4`, `i = slot 2`).
private def synthMemCpy4DualRot : Prog :=
  mkSingleFnProg "s_mc4_dual" 7 #[
    .ld4x 5 1 2 0 0xffffffff, .st4x 5 0 4 0, .addI 4 4 1 fullMask64, .incjlt 2 3 0, .ret 0]

-- Rotated `cmp` + `jnz` inclusive (`<=`) `memset1` with `constFixup` (slot 5 live at exit).
private def synthMemZero1RotInclFixup : Prog :=
  mkSingleFnProg "s_mz1_rot" 7 #[
    .movI 5 0, .st1x 5 0 2 0, .addI 2 2 1 fullMask64, .cmp 3 6 2 3 0, .jnz 6 0,
    .mov 0 5, .ret 0] 1

private def allNineSynths : List (Prog × MemWidth × (MemKernelOp → Bool)) :=
  [ (synthMemZero1, .w1, isZeroConst)
  , (synthMemZero4, .w4, isZeroConst)
  , (synthMemZero8, .w8, isZeroConst)
  , (synthMemSet1, .w1, fun op => isSetOp op && !isZeroConst op)
  , (synthMemSet4, .w4, fun op => isSetOp op && !isZeroConst op)
  , (synthMemSet8, .w8, fun op => isSetOp op && !isZeroConst op)
  , (synthMemCpy1, .w1, isCpyOp)
  , (synthMemCpy4, .w4, isCpyOp)
  , (synthMemCpy8, .w8, isCpyOp) ]

#guard
  allNineSynths.all fun (P, w, opPred) =>
    let ks := recognizeProgMemKernels P
    ks.size == 1 && checkMemSideTable P ks &&
    match ks[0]? with
    | some (0, d) => d.width == w && opPred d.op
    | _ => false

#guard
  let ks1 := recognizeProgMemKernels synthMemCpy4DualRot
  let ks2 := recognizeProgMemKernels synthMemZero1RotInclFixup
  ks1.size == 1 && checkMemSideTable synthMemCpy4DualRot ks1 &&
  ks2.size == 1 && checkMemSideTable synthMemZero1RotInclFixup ks2 &&
  match ks1[0]?, ks2[0]? with
  | some (0, d1), some (0, d2) =>
    d1.width == .w4 && isCpyOp d1.op && d1.isRotated && d1.sDstIdx? == some 4 &&
    d2.width == .w1 && isZeroConst d2.op && d2.isRotated && d2.inclusive &&
      d2.constFixup? == some (5, 0)
  | _, _ => false

/-! ## 4. Negative Validator Checks (`checkMemKernelAt`) -/

#guard
  let P := synthMemSet8
  let fn := P.fns[0]!
  let sl := extractSlice P.code fn
  let liveIn := computeLiveHints P.fns fn sl
  let badHdr := (checkMemKernelAt P.fns fn sl liveIn 1).isNone
  let badOob := (checkMemKernelAt P.fns fn sl liveIn sl.size).isNone
  let badMov := (checkMemKernelAt P.fns fn (sl.set! 0 (.mov 0 0)) liveIn 0).isNone
  let badSelf := (checkMemKernelAt P.fns fn (sl.set! 0 (.juge 2 2 6)) liveIn 0).isNone
  let badTrap := (checkMemKernelAt P.fns fn (sl.set! 1 .trap) liveIn 0).isNone
  let badClob := (checkMemKernelAt P.fns fn (sl.set! 1 (.addM 2 2 3 fullMask64)) liveIn 0).isNone
  let badZero := (checkMemKernelAt P.fns { fn with numSlots := 0 } sl liveIn 0).isNone
  let badLive := (checkMemKernelAt P.fns fn sl liveIn.pop 0).isNone
  let badLatch := (checkMemKernelAt P.fns fn (sl.set! 5 (.mov 0 0)) liveIn 0).isNone
  let bad2St := (checkMemKernelAt P.fns fn (sl.set! 4 (.st8 1 4)) liveIn 0).isNone
  let badCall := (checkMemKernelAt P.fns fn (sl.set! 1 (.call 0 0 0)) liveIn 0).isNone
  badHdr && badOob && badMov && badSelf && badTrap && badClob &&
    badZero && badLive && badLatch && bad2St && badCall

/-! ## 5. Differential Equivalence (`AVM.step` == `execMemKernelFrame` == `execMemKernelHi`) -/

-- All 9 synthetic kernels across `n = 0`, `n = 1`, `n = 17` + non-zero starting index `i0 = 3`.
#guard
  allNineSynths.all fun (P, w, _) =>
    let fn := P.fns[0]!
    match (recognizeFnMemKernels P fn)[0]? with
    | none => false
    | some d =>
      let mem := mkPatternBA 512 19
      let val : UInt64 := if isCpyOp d.op then 256 else 0x1122334455667788
      let f0 := setSlots fn.numSlots.toNat [(0, 16), (1, val), (2, 5), (3, 5)]
      let f1 := setSlots fn.numSlots.toNat [(0, 16), (1, val), (2, 0), (3, 1)]
      let f17 := setSlots fn.numSlots.toNat [(0, 16), (1, val), (2, 3), (3, 20)]
      let _ := w
      checkDifferential P fn d f0 mem &&
        checkDifferential P fn d f1 mem &&
        checkDifferential P fn d f17 mem

-- Multi-chunk `memZeroSlice` (`n = 20000 > 16384` bytes!) + rotated dual-index `memcpy4` +
-- rotated inclusive `memzero1` with `constFixup`.
#guard
  let P0 := synthMemZero1
  let fn0 := P0.fns[0]!
  let bigOk :=
    match (recognizeFnMemKernels P0 fn0)[0]? with
    | none => false
    | some d =>
      let mem := mkPatternBA 20100 7
      let f := setSlots fn0.numSlots.toNat [(0, 32), (2, 0), (3, 20000)]
      let hi0 := frameToHi f
      match execMemKernelFrame d f mem, execHi d hi0 mem with
      | some (fK, memK), some (hiK, memHi) =>
        memK == memHi && hiToFrame hiK fn0.numSlots.toNat == fK &&
        fK.getD 2 0 == 20000 &&
        memK.get! 31 == mem.get! 31 &&
        memK.get! 32 == 0 && memK.get! 16415 == 0 && memK.get! 20031 == 0 &&
        memK.get! 20032 == mem.get! 20032
      | _, _ => false
  let P1 := synthMemCpy4DualRot
  let fn1 := P1.fns[0]!
  let dualOk :=
    match (recognizeFnMemKernels P1 fn1)[0]? with
    | none => false
    | some d =>
      let mem := mkPatternBA 256 41
      let f := setSlots fn1.numSlots.toNat [(0, 16), (1, 128), (2, 2), (3, 12), (4, 5)]
      checkDifferential P1 fn1 d f mem
  let P2 := synthMemZero1RotInclFixup
  let fn2 := P2.fns[0]!
  let rotFixOk :=
    match (recognizeFnMemKernels P2 fn2)[0]? with
    | none => false
    | some d =>
      let mem := mkPatternBA 128 53
      let f := setSlots fn2.numSlots.toNat [(0, 10), (2, 2), (3, 15), (5, 99)]
      checkDifferential P2 fn2 d f mem
  bigOk && dualOk && rotFixOk

-- Guard edge cases: `dst == src` (no-op copy) & adjacent non-overlapping (`dst = src + len`)
-- succeed, partial overlap (`dst != src`) & OOB return `none`, `idx32` & `UInt64` wraparound
-- return `none`, rotated `i0 >= lim` executes exactly 1 iteration (`n = 1`).
#guard
  let P := synthMemCpy4
  let fn := P.fns[0]!
  match (recognizeFnMemKernels P fn)[0]? with
  | none => false
  | some d =>
    let mem := mkPatternBA 128 11
    -- Adjacent non-overlapping (`dst = 48`, `src = 16`, `len = 32`): guard succeeds!
    let fAdj := setSlots fn.numSlots.toNat [(0, 48), (1, 16), (2, 0), (3, 8)]
    let adjOk := checkDifferential P fn d fAdj mem
    -- Exact self-copy (`dst == src`, `len = 32`): allowed as verified no-op!
    let fSelf := setSlots fn.numSlots.toNat [(0, 16), (1, 16), (2, 0), (3, 8)]
    let selfOk := checkDifferential P fn d fSelf mem
    -- Overlapping forward copy (`dst = 20`, `src = 16`, `len = 32`): guard MUST reject (`none`).
    let fOv1 := setSlots fn.numSlots.toNat [(0, 20), (1, 16), (2, 0), (3, 8)]
    let ov1None := (execMemKernelFrame d fOv1 mem).isNone &&
      (execHi d (frameToHi fOv1) mem).isNone
    -- Overlapping backward copy (`dst = 16`, `src = 20`, `len = 32`): guard MUST reject (`none`).
    let fOv2 := setSlots fn.numSlots.toNat [(0, 16), (1, 20), (2, 0), (3, 8)]
    let ov2None := (execMemKernelFrame d fOv2 mem).isNone &&
      (execHi d (frameToHi fOv2) mem).isNone
    -- Out-of-bounds `dst` (`120 + 4*4 = 136 > 128`): guard MUST reject (`none`).
    let fOobD := setSlots fn.numSlots.toNat [(0, 120), (1, 0), (2, 0), (3, 4)]
    let oobDNone := (execMemKernelFrame d fOobD mem).isNone &&
      (execHi d (frameToHi fOobD) mem).isNone
    -- Out-of-bounds `src` (`120 + 4*4 = 136 > 128`): guard MUST reject (`none`).
    let fOobS := setSlots fn.numSlots.toNat [(0, 0), (1, 120), (2, 0), (3, 4)]
    let oobSNone := (execMemKernelFrame d fOobS mem).isNone &&
      (execHi d (frameToHi fOobS) mem).isNone
    -- `idx32` & `UInt64` wraparound guards + rotated 1-trip (`i0 >= lim` -> `n = 1`).
    let tripOk :=
      (computeTripCount? 0xfffffffc 0x100000002 false true false).isNone &&
      (computeTripCount? 0xffffffffffffffff 0xffffffffffffffff true false true).isNone &&
      (computeTripCount? 5 3 false false true == some (1, 6))
    adjOk && selfOk && ov1None && ov2None && oobDNone && oobSNone && tripOk

-- Differential parity on REAL compiled kernels from LRAT, Arisca, and Kissat!
private def mkRealInitFrame (ns : Nat) (d : MemKernelDesc) (dstBase srcBase i0 lim fillV : UInt64) :
    List UInt64 := Id.run do
  let mut f := List.replicate ns 0
  f := f.set d.dst.sBase.toNat dstBase
  match d.dst.sOff? with
  | none => pure ()
  | some sO => f := f.set sO.toNat 0
  f := f.set d.sIdx.toNat i0
  match d.sDstIdx? with
  | none => pure ()
  | some sD => f := f.set sD.toNat i0
  match d.lim with
  | .imm _ => pure ()
  | .slot sL => f := f.set sL.toNat lim
  match d.op with
  | .memset (.const _) => pure ()
  | .memset (.slot sV) => f := f.set sV.toNat fillV
  | .memcpy src =>
    f := f.set src.sBase.toNat srcBase
    match src.sOff? with
    | none => pure ()
    | some sO => f := f.set sO.toNat 0
  return f

#guard
  let lratOk :=
    match compileFused lratMod with
    | none => false
    | some P =>
      match findFnKernels P "lrat_check_bytes" with
      | none => false
      | some (fn, ks) =>
        ks.size == 2 && ks.all fun d =>
          let mem := mkPatternBA 512 23
          let f := mkRealInitFrame fn.numSlots.toNat d 32 256 0 12 0xabcdef0123456789
          checkDifferential P fn d f mem
  let ariscaOk :=
    match compileFused ariscaModule with
    | none => false
    | some P =>
      match findFnKernels P "ar_dzero" with
      | none => false
      | some (fn, ks) =>
        ks.size >= 1 && ks.all fun d =>
          let mem := mkPatternBA 512 29
          let f := mkRealInitFrame fn.numSlots.toNat d 32 256 0 10 0x12345678
          checkDifferential P fn d f mem
  let kissatOk :=
    match compileOptFused kissatMemSubsetMod with
    | none => false
    | some P =>
      ["kissat_fill_u64", "kissat_zero_tables_part1", "kissat_move_redundant_pass2"].all fun nm =>
        match findFnKernels P nm with
        | none => false
        | some (fn, ks) =>
          ks.size >= 1 && ks.all fun d =>
            let mem := mkPatternBA 512 31
            let f := mkRealInitFrame fn.numSlots.toNat d 32 256 0 10 0xdeadbeefcafebabe
            checkDifferential P fn d f mem
  lratOk && ariscaOk && kissatOk

/-! ## 6. Axiom Audit (`<= std3`, zero `sorry`, zero `ofReduceBool`) -/

/--
info: 'LeanQbe.T.FastInterp.memZeros_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms LeanQbe.T.FastInterp.memZeros_spec

/--
info: 'LeanQbe.T.FastInterp.runMemSet_eq_seq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms LeanQbe.T.FastInterp.runMemSet_eq_seq

/--
info: 'LeanQbe.T.FastInterp.runMemCpy_eq_seq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms LeanQbe.T.FastInterp.runMemCpy_eq_seq

/--
info: 'LeanQbe.T.FastInterp.checkMemKernelAt_packedStepRel_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.checkMemKernelAt_packedStepRel_sound

/--
info: 'LeanQbe.T.FastInterp.checkMemKernelAt_vmStepSafe_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.checkMemKernelAt_vmStepSafe_sound

/--
info: 'LeanQbe.T.FastInterp.checkMemSideTable_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.checkMemSideTable_sound

/--
info: 'LeanQbe.T.FastInterp.memKernel_packedStepRel_iter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.memKernel_packedStepRel_iter

/--
info: 'LeanQbe.T.FastInterp.execMemKernelHi_refines_frame' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.execMemKernelHi_refines_frame

end LeanQbeTest.T.FastInterpMemKernelTest
