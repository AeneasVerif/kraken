/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Inline
import LeanQbe.T.InlinePlan
import LeanQbe.T.FastInterp.Compile
import LeanQbe.T.FastInterp.SlotAlloc
import LeanQbe.T.FastInterp.Fuse
import LeanQbe.T.FastInterp.IrPrepass
import LeanQbe.T.FastInterp.RB64
import LeanQbe.T.FastInterp.MemKernel
import LeanQbe.T.FastInterp.MemKernelLin
import LeanQbe.T.FastInterp.MemKernelBaseLemmas
import LeanQbe.T.FastInterp.MemKernelLemmas
import LeanQbe.T.FastInterp.Leb128Kernel
import LeanQbe.T.FastInterp.Leb128KernelLemmas
import LeanQbe.T.FastInterp.Pack64
import LeanQbe.T.FastInterp.Pack64StdKernelCodec
import LeanQbe.T.Examples.Kissat.Src.Watch
import LeanQbe.T.Examples.LratBytes.Spec.Lib.Module
import LeanQbeTest.T.Common.MemFixtures
meta import LeanQbe.T.Inline
meta import LeanQbe.T.InlinePlan
meta import LeanQbe.T.FastInterp.Compile
meta import LeanQbe.T.FastInterp.SlotAlloc
meta import LeanQbe.T.FastInterp.Fuse
meta import LeanQbe.T.FastInterp.IrPrepass
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.FastInterp.MemKernel
meta import LeanQbe.T.FastInterp.MemKernelLin
meta import LeanQbe.T.FastInterp.Leb128Kernel
meta import LeanQbe.T.FastInterp.Pack64
meta import LeanQbe.T.FastInterp.Pack64StdKernelCodec
meta import LeanQbe.T.Examples.Kissat.Src.Watch
meta import LeanQbe.T.Examples.LratBytes.Spec.Lib.Module
meta import LeanQbeTest.T.Common.MemFixtures

/-!
# FastInterp `MemKernel` `.copyFill` & `Leb128Kernel` `zeroInit` Regression Tests

Covers:
1. Live `Kissat` `kissat_push_watch_slow` `.copyFill` (`dst[k] = src[k]; src[k] = 0xFFFFFFFFu`)
   recognition, `Pack64` `checkPacked` + `Pack64StdKernelCodec` round-trip, and differential
   execution parity (`AVM.step` == `execMemKernelFrame` == `execMemKernelHi` ==
   `execMemKernelHiCPS`) across both Legacy FastInterp and RB64 pipelines.
2. Synthetic `.copyFill` suite (`w1`, `w4`, `w8`; `.const` & `.slot` fill; unrotated & rotated),
   disjointness/self-aliasing/overlap runtime fallback guards, and negative recognizer checks.
3. Live `LratBytes` & synthetic `Leb128Kernel` implicit zero-init (`[movI sh, 0; movI acc, 0]`)
   recognition, `op 130` header placement, dirty `(sAcc, sSh)` overwrite parity, and negative
   branch-into-prologue (`leb128PrologueCfgOk`) CFG guards.
4. `#print axioms` (`<= std3`) audit on exported `.copyFill` and `Leb128Kernel` theorems.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterp.CopyFillLeb0Test

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.Kissat.Src
open LeanQbe.T.Examples.LratBytes
open LeanQbeTest.T.Common.MemFixtures

/-! ## 1. Shared Compilation & Differential Execution Helpers -/

private def compileLegacy (M : Module) : Option Prog :=
  match FastInterp.compile M with
  | .error _ => none
  | .ok p => some (FastInterp.fuse (FastInterp.slotAlloc p))

private def compileRB64 (M : Module) : Option Prog :=
  match QbeToRB64.compileModule M with
  | .error _ => none
  | .ok r =>
    match RB64.lower r with
    | .error _ => none
    | .ok lir => some (FastInterp.fuse (FastInterp.slotAlloc lir))

private def mkPatternBA (sz : Nat) (seed : Nat := 37) : ByteArray := Id.run do
  let mut ba := ByteArray.emptyWithCapacity sz
  for i in [:sz] do
    ba := ba.push (UInt8.ofNat ((i * 13 + seed) % 251 + 1))
  return ba

private def rdU32LE (ba : ByteArray) (off : Nat) : UInt32 :=
  (ba.get! off).toUInt32 |||
  ((ba.get! (off + 1)).toUInt32 <<< 8) |||
  ((ba.get! (off + 2)).toUInt32 <<< 16) |||
  ((ba.get! (off + 3)).toUInt32 <<< 24)

private def stepAVMUntil (P : Prog) (stopPCs : List Nat) (fuel : Nat) (s : AVM.State) :
    Option AVM.State :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    if stopPCs.contains s.pc then some s
    else
      match AVM.step P s with
      | .next s' => stepAVMUntil P stopPCs fuel' s'
      | _ => none

private def liveFrameEq (ns : Nat) (exitLive : Array Bool) (fA fB : List UInt64) : Bool :=
  (List.range ns).all fun s => !(exitLive.getD s false) || fA.getD s 0 == fB.getD s 0

private def execMemHiAndCPS (d : MemKernelDesc) (hi mem : ByteArray) :
    Option (ByteArray × ByteArray) :=
  if h : hi.size < USize.size then
    let rHi := execMemKernelHi d hi mem h
    let rCPS : Option (ByteArray × ByteArray) :=
      execMemKernelHiCPS d hi mem h (fun hi' mem' _ => some (hi', mem')) (fun _ _ _ => none)
    match rHi, rCPS with
    | .ok _ hi1 mem1, some (hi2, mem2) =>
      if hi1 == hi2 && mem1 == mem2 then some (hi1, mem1) else none
    | .fallback hi1 mem1, none =>
      if hi1 == hi && mem1 == mem then none else some (hi1, mem1)
    | _, _ => some (ByteArray.empty, ByteArray.empty)
  else none

private def checkMemDiff (P : Prog) (fn : FnInfo) (d : MemKernelDesc)
    (initFrame : List UInt64) (initMem : ByteArray) (fuel : Nat := 4096) : Bool :=
  let sl := extractSlice P.code fn
  let liveIn := computeLiveHints P.fns fn sl
  let exitLive := liveIn.getD d.exitOff #[]
  let hi0 := frameToHi initFrame
  match execMemKernelFrame d initFrame initMem, execMemHiAndCPS d hi0 initMem with
  | some (fK, memK), some (hiK, memHi) =>
    let avm0 : AVM.State :=
      { pc := fn.entry.toNat + d.headerOff, frame := initFrame
      , retCount := fn.retCount.toNat, mem := baToMem64 initMem, stk := [] }
    match stepAVMUntil P [fn.entry.toNat + d.exitOff] fuel avm0 with
    | none => false
    | some avmEnd =>
      memK == memHi &&
      hiToFrame hiK fn.numSlots.toNat == fK &&
      mem64MatchesBA avmEnd.mem memK &&
      liveFrameEq fn.numSlots.toNat exitLive fK avmEnd.frame
  | _, _ => false

private def setSlots (ns : Nat) (kvs : List (Slot × UInt64)) : List UInt64 :=
  kvs.foldl (fun f (s, v) => f.set s.toNat v)
    ((List.range ns).map fun k => UInt64.ofNat (0x7000 + k))

private def isCopyFillConst (op : MemKernelOp) (c : UInt64) : Bool :=
  match op with
  | .copyFill _ (.const v) => v == c
  | _ => false

private def isCopyFillAny (op : MemKernelOp) : Bool :=
  match op with
  | .copyFill _ _ => true
  | _ => false

private def codecRoundTripAll (entries : Array StdKernelEntry) : Bool :=
  let singleOk := entries.all fun e =>
    let ba := packStdKernelFlat e
    match decodeStdKernelEntry ba 0 with
    | some (e', oEnd) => e' == e && oEnd == ba.size
    | none => false
  let blob := entries.foldl encodeStdKernelEntry ByteArray.empty
  let batchOk := match decodeStdKernelsLoop blob entries.size 0 0 #[] with
    | some (ys, oEnd) => ys == entries && oEnd == blob.size
    | none => false
  singleOk && batchOk

/-! ## 2. Live `Kissat` `kissat_push_watch_slow` `.copyFill` Recognition & Differential Parity -/

private def kissatWatchSubMod : Module :=
  fiPrepassNoInl { fns := Watch.fns.take 4, externs := [], exits := [] }

private def mkCopyFillInitFrame (ns : Nat) (d : MemKernelDesc)
    (base dstOff srcOff i0 lim fillV : UInt64) : List UInt64 := Id.run do
  let mut f := (List.range ns).map fun k => UInt64.ofNat (0x3000 + k)
  f := f.set d.dst.sBase.toNat base
  match d.dst.sOff? with
  | none => pure ()
  | some sO => f := f.set sO.toNat dstOff
  f := f.set d.sIdx.toNat i0
  match d.sDstIdx? with
  | none => pure ()
  | some sD => f := f.set sD.toNat i0
  match d.lim with
  | .imm _ => pure ()
  | .slot sL => f := f.set sL.toNat lim
  match d.op with
  | .copyFill src fill =>
    f := f.set src.sBase.toNat base
    match src.sOff? with
    | none => pure ()
    | some sO => f := f.set sO.toNat srcOff
    match fill with
    | .const _ => pure ()
    | .slot sV => f := f.set sV.toNat fillV
  | _ => pure ()
  return f

private def checkKissatPushWatchSlow (P : Prog) : Bool :=
  let allMem := recognizeProgMemKernels P
  let pp := packProg P
  match P.findFn "kissat_push_watch_slow" with
  | none => false
  | some fi =>
    let fn := P.fns[fi]!
    let ks := recognizeFnMemKernels P fn
    let cfKernels := ks.filter fun d => d.width == .w4 && isCopyFillConst d.op 0xffffffff
    let setKernels := ks.filter fun d =>
      d.width == .w4 && d.op == .memset (.const 0xffffffff)
    checkMemSideTable P allMem &&
    checkPacked P pp &&
    codecRoundTripAll pp.stdKernels &&
    cfKernels.size == 1 &&
    setKernels.size == 1 &&
    match cfKernels[0]? with
    | none => false
    | some d =>
      let mem := mkPatternBA 256 43
      -- wstk base = 16; dstOff = 24 words (byte 112), srcOff = 4 words (byte 32), k = 0..9
      let f9 := mkCopyFillInitFrame fn.numSlots.toNat d 16 24 4 0 9 0xffffffff
      let f1 := mkCopyFillInitFrame fn.numSlots.toNat d 16 24 4 2 3 0xffffffff
      -- Overlapping dstOff = 6, srcOff = 4, k = 0..9 -> checkDisjointU64 MUST fallback!
      let fOv := mkCopyFillInitFrame fn.numSlots.toNat d 16 6 4 0 9 0xffffffff
      let ovRejected := (execMemKernelFrame d fOv mem).isNone &&
        (execMemHiAndCPS d (frameToHi fOv) mem).isNone
      let exactWordsOk :=
        match execMemKernelFrame d f9 mem with
        | none => false
        | some (_, memOut) =>
          -- Surrounding words untouched, dst[0..8] == old src[0..8], src[0..8] == 0xffffffff
          rdU32LE memOut 28 == rdU32LE mem 28 &&
          rdU32LE memOut 68 == rdU32LE mem 68 &&
          rdU32LE memOut 108 == rdU32LE mem 108 &&
          rdU32LE memOut 148 == rdU32LE mem 148 &&
          (List.range 9).all fun k =>
            rdU32LE memOut (112 + k * 4) == rdU32LE mem (32 + k * 4) &&
            rdU32LE memOut (32 + k * 4) == 0xffffffff
      checkMemDiff P fn d f9 mem &&
      checkMemDiff P fn d f1 mem &&
      ovRejected && exactWordsOk

#guard
  match compileLegacy kissatWatchSubMod, compileRB64 kissatWatchSubMod with
  | some pFi, some pRb =>
    checkKissatPushWatchSlow pFi && checkKissatPushWatchSlow pRb
  | _, _ => false

/-! ## 3. Synthetic `.copyFill` (`w1`/`w4`/`w8`, `.const`/`.slot`, Unrotated/Rotated, Guards) -/

private def mkSingleFnProg (name : String) (numSlots : UInt16) (code : Array Instr)
    (arity : UInt16 := 5) (retCount : UInt16 := 0) : Prog :=
  let fn : FnInfo :=
    { entry := 0, codeLen := UInt32.ofNat code.size
    , arity := arity, retCount := retCount, numSlots := numSlots }
  { code := code, fns := #[fn], fnNames := #[name] }

-- Slots: 0 = dstBase, 1 = srcBase, 2 = i, 3 = lim, 4 = fillSlot, 5..7 = scratch
private def synthCopyFill1Const : Prog :=
  mkSingleFnProg "cf1_const" 7 #[
    .juge 2 3 7,
    .ld1x 5 1 2 0 0xff,
    .st1x 5 0 2 0,
    .movI 6 0x7e,
    .st1x 6 1 2 0,
    .addI 2 2 1 0xffffffffffffffff,
    .jmp 0,
    .ret 0]

private def synthCopyFill4Slot : Prog :=
  mkSingleFnProg "cf4_slot" 7 #[
    .juge 2 3 6,
    .ld4x 5 1 2 0 0xffffffff,
    .st4x 5 0 2 0,
    .st4x 4 1 2 0,
    .addI 2 2 1 0xffffffffffffffff,
    .jmp 0,
    .ret 0]

private def synthCopyFill8Const : Prog :=
  mkSingleFnProg "cf8_const" 8 #[
    .juge 2 3 10,
    .shlI 5 2 3 0xffffffffffffffff,
    .addM 6 1 5 0xffffffffffffffff,
    .ld8 7 6 0xffffffffffffffff,
    .addM 5 0 5 0xffffffffffffffff,
    .st8 7 5,
    .movI 7 0xfedcba9876543210,
    .st8 7 6,
    .addI 2 2 1 0xffffffffffffffff,
    .jmp 0,
    .ret 0]

private def synthCopyFill4Rot : Prog :=
  mkSingleFnProg "cf4_rot" 7 #[
    .ld4x 5 1 2 0 0xffffffff,
    .st4x 5 0 2 0,
    .movI 6 0xffffffff,
    .st4x 6 1 2 0,
    .incjlt 2 3 0,
    .ret 0]

#guard
  let suite : List (Prog × MemWidth × Bool) :=
    [ (synthCopyFill1Const, .w1, false)
    , (synthCopyFill4Slot, .w4, false)
    , (synthCopyFill8Const, .w8, false)
    , (synthCopyFill4Rot, .w4, true) ]
  suite.all fun (P, w, isRot) =>
    let ks := recognizeProgMemKernels P
    let pp := packProg P
    ks.size == 1 && checkMemSideTable P ks && checkPacked P pp &&
    codecRoundTripAll pp.stdKernels &&
    match ks[0]? with
    | some (0, d) =>
      let fn := P.fns[0]!
      let mem := mkPatternBA 320 61
      -- Disjoint forward (dst=160, src=16) and backward (dst=16, src=160), plus adjacent!
      let byteLen10 := UInt64.ofNat (10 * w.bytes)
      let fZero := setSlots fn.numSlots.toNat
        [(0, 160), (1, 16), (2, 5), (3, 5), (4, 0x13579bdf2468ace0)]
      let fFwd := setSlots fn.numSlots.toNat
        [(0, 160), (1, 16), (2, 0), (3, 10), (4, 0x13579bdf2468ace0)]
      let fAdj := setSlots fn.numSlots.toNat
        [(0, 16 + byteLen10), (1, 16), (2, 0), (3, 10), (4, 0x13579bdf2468ace0)]
      let fBwdAdj := setSlots fn.numSlots.toNat
        [(0, 16), (1, 16 + byteLen10), (2, 0), (3, 10), (4, 0x13579bdf2468ace0)]
      -- Self-aliasing (dst == src) & partial overlap MUST reject (`none`) for `.copyFill`!
      let fSelf := setSlots fn.numSlots.toNat [(0, 32), (1, 32), (2, 0), (3, 4), (4, 7)]
      let fOv := setSlots fn.numSlots.toNat
        [(0, 32 + UInt64.ofNat w.bytes), (1, 32), (2, 0), (3, 4), (4, 7)]
      d.width == w && d.isRotated == isRot && isCopyFillAny d.op &&
      (isRot || checkMemDiff P fn d fZero mem) &&
      checkMemDiff P fn d fFwd mem &&
      checkMemDiff P fn d fAdj mem &&
      checkMemDiff P fn d fBwdAdj mem &&
      (execMemKernelFrame d fSelf mem).isNone &&
      (execMemHiAndCPS d (frameToHi fSelf) mem).isNone &&
      (execMemKernelFrame d fOv mem).isNone &&
      (execMemHiAndCPS d (frameToHi fOv) mem).isNone
    | _ => false

-- Negative `.copyFill` recognizer guards:
-- 1) 2nd store writes to `dst` instead of `src` -> rejected
-- 2) 2nd store has different width (`st1x` after `st4x`) -> rejected
-- 3) 2nd store writes `.loaded` value instead of `.const`/`.init` -> rejected
-- 4) 3rd store after `.copyFill` -> rejected
#guard
  let bad1 := mkSingleFnProg "bad_dst2" 7 #[
    .juge 2 3 6, .ld4x 5 1 2 0 0xffffffff, .st4x 5 0 2 0, .st4x 4 0 2 0,
    .addI 2 2 1 0xffffffffffffffff, .jmp 0, .ret 0]
  let bad2 := mkSingleFnProg "bad_width2" 7 #[
    .juge 2 3 6, .ld4x 5 1 2 0 0xffffffff, .st4x 5 0 2 0, .st1x 4 1 2 0,
    .addI 2 2 1 0xffffffffffffffff, .jmp 0, .ret 0]
  let bad3 := mkSingleFnProg "bad_loaded2" 7 #[
    .juge 2 3 6, .ld4x 5 1 2 0 0xffffffff, .st4x 5 0 2 0, .st4x 5 1 2 0,
    .addI 2 2 1 0xffffffffffffffff, .jmp 0, .ret 0]
  let bad4 := mkSingleFnProg "bad_3stores" 7 #[
    .juge 2 3 7, .ld4x 5 1 2 0 0xffffffff, .st4x 5 0 2 0, .st4x 4 1 2 0, .st4x 4 1 2 0,
    .addI 2 2 1 0xffffffffffffffff, .jmp 0, .ret 0]
  (recognizeProgMemKernels bad1).isEmpty &&
  (recognizeProgMemKernels bad2).isEmpty &&
  (recognizeProgMemKernels bad3).isEmpty &&
  (recognizeProgMemKernels bad4).isEmpty

/-! ## 4. `Leb128Kernel` Implicit Zero-Init (`Pack64`, Codec, Dirty Slots & CFG Guards) -/

private def checkLratPack64ZeroInit (P : Prog) (expectCount : Nat) : Bool :=
  let lebKs := recognizeProgLeb128Kernels P
  let pp := packProg P
  lebKs.size == expectCount &&
  checkLeb128SideTable P lebKs &&
  checkPacked P pp &&
  codecRoundTripAll pp.stdKernels &&
  lebKs.all fun (fi, d) =>
    let fn := P.fns[fi]!
    let hdrPc := fn.entry.toNat + d.headerOff
    d.zeroInit &&
    -- Verify `packProg` placed `stdKernelOpcode` (`130`) right at `[movI sh, 0]` (`hdrPc`)!
    pp.words.get! (hdrPc * 8) == stdKernelOpcode

#guard
  let lratOpt := fiPrepass (policyToInlPlan InlinePolicy.b5 lratBytesModule) lratBytesModule
  match compileLegacy lratBytesModule, compileLegacy lratOpt, compileRB64 lratOpt with
  | some pRaw, some pOptFi, some pOptRb =>
    checkLratPack64ZeroInit pRaw 8 &&
    checkLratPack64ZeroInit pOptFi 7 &&
    checkLratPack64ZeroInit pOptRb 7
  | _, _, _ => false

-- Both prologue orders (`[movI sSh, 0; movI sAcc, 0]` & `[movI sAcc, 0; movI sSh, 0]`)
-- + dirty initial `(sAcc, sSh)` slots + negative branch-into-middle / external-branch-to-loopHdr!
private def mkZeroInitLebProg (swapInit : Bool) (jmpMid jmpLoop : Bool) : Prog :=
  let init0 : Instr := if swapInit then .movI 2 0 else .movI 3 0
  let init1 : Instr := if swapInit then .movI 3 0 else .movI 2 0
  let entryJmp : Instr :=
    if jmpMid then .jeqI 0 999999 2
    else if jmpLoop then .jeqI 0 999999 3
    else .mov 0 0
  let code : Array Instr := #[
    entryJmp,
    init0,
    init1,
    .jeq 0 1 14,
    .ld1 4 0 0xff,
    .addI 0 0 1 0xffffffffffffffff,
    .andI 5 4 0x7f,
    .shlM 5 5 3 64 0xffffffffffffffff,
    .or 2 2 5,
    .jntst 4 0x80 14,
    .addI 3 3 7 0xffffffffffffffff,
    .cmpI 2 6 3 28 0,
    .jnz 6 3,
    .jmp 14,
    .ret 2
  ]
  mkSingleFnProg "leb_zero_cfg" 7 code (if jmpMid || jmpLoop then 4 else 2) 1

#guard
  let pA := mkZeroInitLebProg false false false
  let pB := mkZeroInitLebProg true false false
  let pMid := mkZeroInitLebProg false true false
  let pLoop := mkZeroInitLebProg false false true
  let ksA := recognizeProgLeb128Kernels pA
  let ksB := recognizeProgLeb128Kernels pB
  let ksMid := recognizeProgLeb128Kernels pMid
  let ksLoop := recognizeProgLeb128Kernels pLoop
  let okAB := [pA, pB].all fun P =>
    let ks := recognizeProgLeb128Kernels P
    let pp := packProg P
    ks.size == 1 && checkLeb128SideTable P ks && checkPacked P pp &&
    codecRoundTripAll pp.stdKernels &&
    match ks[0]? with
    | some (0, d) =>
      let mem := writeBytesBA (ByteArray.mk (Array.replicate 32 0)) 8 [0x85, 0x03]
      -- Dirty non-zero initial sAcc = 0xdeadbeef, sSh = 35 MUST be overwritten by zeroInit!
      let f0 : List UInt64 := [8, 10, 0xdeadbeef, 35, 0xaa, 0xbb, 0xcc]
      let hi0 := frameToHi f0
      if hhi : hi0.size < USize.size then
        match execLeb128KernelFrame d f0 mem,
              execLeb128KernelHi d hi0 mem hhi,
              execLeb128KernelHiLin d hi0 mem hhi,
              stepAVMUntil P [14] 128 ⟨d.headerOff, f0, 1, baToMem64 mem, []⟩ with
        | some (.done, fFr), some (.done, hiOut), .ok .done hiLin _, some sA =>
          d.zeroInit && d.headerOff == 1 &&
          hiOut == hiLin && hiToFrame hiOut 7 == fFr &&
          AVM.frameGet fFr 2 == ((0x05 : UInt64) ||| ((0x03 : UInt64) <<< 7)) &&
          AVM.frameGet sA.frame 2 == ((0x05 : UInt64) ||| ((0x03 : UInt64) <<< 7)) &&
          AVM.frameGet fFr 0 == 10 && AVM.frameGet sA.frame 0 == 10
        | _, _, _, _ => false
      else false
    | _ => false
  -- When a branch targets `hdr + 1` or `hdr + 2` (external jump to `loopHdr`),
  -- `matchLeb128ZeroInitAt` rejects `hdr = 1` and falls back to `hdr = 3` (`zeroInit = false`)!
  let okCfgGuards :=
    ksA.size == 1 && ksB.size == 1 &&
    ksMid.size == 1 && ksLoop.size == 1 &&
    match ksMid[0]?, ksLoop[0]? with
    | some (0, dM), some (0, dL) =>
      !dM.zeroInit && dM.headerOff == 3 &&
      !dL.zeroInit && dL.headerOff == 3 &&
      checkPacked pMid (packProg pMid) &&
      checkPacked pLoop (packProg pLoop)
    | _, _ => false
  okAB && okCfgGuards

/-! ## 5. Axiom Audit (`<= std3`) -/

/--
info: 'LeanQbe.T.FastInterp.runMemCopyFillU_eq_seq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.runMemCopyFillU_eq_seq

/--
info: 'LeanQbe.T.FastInterp.runMemCopyFill_eq_seq_any' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.runMemCopyFill_eq_seq_any

/--
info: 'LeanQbe.T.FastInterp.execMemKernelHiCPS_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.execMemKernelHiCPS_eq

/--
info: 'LeanQbe.T.FastInterp.checkMemKernelAt_packedStepRel_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.checkMemKernelAt_packedStepRel_sound

/--
info: 'LeanQbe.T.FastInterp.checkLeb128KernelAt_packedStepRel_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.checkLeb128KernelAt_packedStepRel_sound

end LeanQbeTest.T.FastInterp.CopyFillLeb0Test
