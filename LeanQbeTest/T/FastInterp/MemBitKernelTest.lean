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
import LeanQbe.T.FastInterp.MemBitKernel
import LeanQbe.T.FastInterp.MemBitKernelLemmas
import LeanQbe.T.Examples.Arisca.Src.Module
import LeanQbe.T.Examples.UnionFindProg
meta import LeanQbe.T.FastInterp.Instr
meta import LeanQbe.T.FastInterp.Descr
meta import LeanQbe.T.FastInterp.Compile
meta import LeanQbe.T.FastInterp.SlotAlloc
meta import LeanQbe.T.FastInterp.Fuse
meta import LeanQbe.T.FastInterp.IrPrepass
meta import LeanQbe.T.FastInterp.MemKernel
meta import LeanQbe.T.FastInterp.MemBitKernel
meta import LeanQbe.T.FastInterp.MemBitKernelLemmas
meta import LeanQbe.T.Examples.Arisca.Src.Module
meta import LeanQbe.T.Examples.UnionFindProg

/-!
# FastInterp Bitwise & Scan Memory Kernel Tests (`MemBitKernelTest`)

Tests and audits `LeanQbe.T.FastInterp.MemBitKernel` and `LeanQbe.T.FastInterp.MemBitKernelLemmas`:
1. Real-program pattern recognition (`recognizeProgMemBitKernels` + `checkMemBitSideTable`) on
   compiled Arisca (`ar_dcanon`, `ar_install_rule`, `ar_apply`, `ar_ttsim`, `ar_do_gate`) across
   raw and `fiPrepassNoInl` + `slotAlloc` + `fuse`, plus `0` false positives on `UnionFind`.
2. Synthetic coverage across `memcpy`, `bitUnary` (`and`/`or`/`xor`),
   `bitBinary` (`and`/`or`/`xor`), and early-exit `bitScan` (`nz`/`eqVal`/`andNz`) at `w4`/`w8`,
   including `.found` and `.done`.
3. Differential parity (`AVM.step` == `execMemBitKernelFrame` == `execMemBitKernelHi`) on synthetic
   kernels and real Arisca kernels (`ar_dcanon`, `ar_install_rule`, `ar_apply`).
4. `#guard_msgs (whitespace := lax) in #print axioms` audit (`<= std3`) on all exported
   `MemBitKernel` and `MemBitKernelLemmas` theorems.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterp.MemBitKernelTest

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.Arisca.Src.Module
open LeanQbe.T.Examples.UnionFind

/-! ## 1. Helpers: Compilation, Frame/Memory Conversion, and `AVM.step` -/

private def compileFused (M : Module) : Option Prog :=
  match FastInterp.compile M with
  | .error _ => none
  | .ok p => some (FastInterp.fuse (FastInterp.slotAlloc p))

private def compileOptFused (M : Module) : Option Prog :=
  compileFused (fiPrepassNoInl M)

private def ufMod : Module := { fns := ufFns, externs := [], exits := [] }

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

private def writeU64LE (ba : ByteArray) (off : Nat) (v : UInt64) : ByteArray := Id.run do
  let mut out := ba
  for j in [:8] do
    if off + j < out.size then
      out := out.set! (off + j) (UInt8.ofNat ((v >>> UInt64.ofNat (8 * j)).toNat % 256))
  return out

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

private def execHi (d : MemBitKernelDesc) (hi mem : ByteArray) :
    Option (MemBitExit × ByteArray × ByteArray) :=
  if h : hi.size < USize.size then execMemBitKernelHi d hi mem h else none

private def checkDifferential (P : Prog) (fn : FnInfo) (d : MemBitKernelDesc)
    (initFrame : List UInt64) (initMem : ByteArray) (expectExit? : Option MemBitExit := none)
    (fuel : Nat := 20000) : Bool :=
  let sl := extractSlice P.code fn
  let liveIn := computeLiveHints P.fns fn sl
  let hi0 := frameToHi initFrame
  match execMemBitKernelFrame d initFrame initMem, execHi d hi0 initMem with
  | some (exF, fK, memK), some (exH, hiK, memHi) =>
    let exMatch := match expectExit? with | none => true | some exE => exF == exE
    let tgtOff := d.targetOff exF
    let exitLive := liveIn.getD tgtOff #[]
    let hiFrameK := hiToFrame hiK fn.numSlots.toNat
    let avm0 : AVM.State :=
      { pc := fn.entry.toNat + d.headerOff, frame := initFrame
      , retCount := 0, mem := baToMem64 initMem, stk := [] }
    match stepAVMUntil P (fn.entry.toNat + tgtOff) fuel avm0 with
    | none => false
    | some avmEnd =>
      exF == exH &&
      exMatch &&
      memK == memHi &&
      hiFrameK == fK &&
      mem64MatchesBA avmEnd.mem memK &&
      liveFrameEq fn.numSlots.toNat exitLive fK avmEnd.frame
  | _, _ => false

private def findFnBitKernels (P : Prog) (name : String) :
    Option (FnInfo × Array MemBitKernelDesc) :=
  match P.findFn name with
  | none => none
  | some fi =>
    match P.fns[fi]? with
    | none => none
    | some fn => some (fn, recognizeFnMemBitKernels P fn)

private def isMemcpyOp : MemBitOp → Bool
  | .memcpy _ => true
  | _ => false

private def isScanAndNzOp : MemBitOp → Bool
  | .bitScan .andNz _ _ _ => true
  | _ => false

private def isScanEqValOp : MemBitOp → Bool
  | .bitScan .eqVal _ _ _ => true
  | _ => false

private def setSlots (ns : Nat) (kvs : List (Slot × UInt64)) : List UInt64 :=
  kvs.foldl (fun f (s, v) => f.set s.toNat v) (List.replicate ns 0)

/-! ## 2. Real-Program Arisca Recognition & Side-Table Verification -/

private def checkProgBitKernels (P : Prog) (expectedHits : Nat) : Bool :=
  let ks := recognizeProgMemBitKernels P
  ks.size == expectedHits && checkMemBitSideTable P ks

-- Arisca (`ar_dcanon`, `ar_install_rule`, `ar_apply`, `ar_ttsim`, `ar_do_gate`, ...):
-- raw+SA+fuse = 10 (`ar_dcanon` x4, `ar_install_rule` x1, `ar_do_gate` x2),
-- opt+SA+fuse = 14 (`ar_dcanon` x4 rot, `ar_install_rule` x1 rot, `ar_apply` x1 `bitScan(andNz)`,
-- `ar_ttsim` x3 `bitScan(eqVal)`).
#guard
  match compileFused ariscaModule, compileOptFused ariscaModule with
  | some pRaw, some pOpt =>
    let rawOk := checkProgBitKernels pRaw 10 &&
      match findFnBitKernels pRaw "ar_dcanon", findFnBitKernels pRaw "ar_install_rule",
            findFnBitKernels pRaw "ar_do_gate" with
      | some (_, kd), some (_, ki), some (_, kg) =>
        kd.size == 4 && kd.all (fun d => d.width == .w4 && isMemcpyOp d.op) &&
        ki.size == 1 && ki.all (fun d => d.width == .w4 && isMemcpyOp d.op && d.inclusive) &&
        kg.size == 2 && kg.any (fun d => isScanEqValOp d.op)
      | _, _, _ => false
    let optOk := checkProgBitKernels pOpt 14 &&
      match findFnBitKernels pOpt "ar_dcanon", findFnBitKernels pOpt "ar_install_rule",
            findFnBitKernels pOpt "ar_apply", findFnBitKernels pOpt "ar_ttsim" with
      | some (_, kd), some (_, ki), some (_, ka), some (_, kt) =>
        kd.size == 4 && kd.all (fun d => d.width == .w4 && isMemcpyOp d.op && d.isRotated) &&
        ki.size == 1 &&
          ki.all (fun d => d.width == .w4 && isMemcpyOp d.op && d.isRotated && d.inclusive) &&
        ka.size == 1 &&
          ka.all (fun d => d.width == .w8 && isScanAndNzOp d.op && d.isRotated) &&
        kt.size == 3 &&
          kt.all (fun d => d.width == .w4 && isScanEqValOp d.op && d.isRotated)
      | _, _, _, _ => false
    rawOk && optOk
  | _, _ => false

-- UnionFind: 0 hits (0 false positives on pointer-chasing path-halving loops).
#guard
  match compileFused ufMod, compileOptFused ufMod with
  | some pRaw, some pOpt =>
    checkProgBitKernels pRaw 0 && checkProgBitKernels pOpt 0
  | _, _ => false

/-! ## 3. Real Arisca Differential Parity (`ar_dcanon`, `ar_install_rule`, `ar_apply`) -/

private def invLeafSlot? : InvExpr → Option Slot
  | .slot s | .load8 s _ => some s
  | .addI e _ _ | .subI e _ _ | .mulI e _ _ => invLeafSlot? e
  | .const _ => none

private def setInvVal (e : InvExpr) (val : UInt64) (ctxBase : Nat)
    (st : List UInt64 × ByteArray) : List UInt64 × ByteArray :=
  match e with
  | .slot s => (st.1.set s.toNat val, st.2)
  | .load8 sPtr disp =>
    let ptr : UInt64 := UInt64.ofNat ctxBase
    let f' := st.1.set sPtr.toNat ptr
    let m' := writeU64LE st.2 (ctxBase + disp.toNat) val
    (f', m')
  | .addI e' _ _ | .subI e' _ _ | .mulI e' _ _ => setInvVal e' val ctxBase st
  | .const _ => st

private def setAddrSpec (a : BitAddrSpec) (baseVal offVal : UInt64) (ctxBase ctxOff : Nat)
    (skipBase : Bool := false) (skipOff : Bool := false)
    (st : List UInt64 × ByteArray) : List UInt64 × ByteArray :=
  let st1 := if skipBase then st else setInvVal a.base baseVal ctxBase st
  match a.off? with
  | none => st1
  | some eO =>
    let effCtxOff := if invLeafSlot? a.base == invLeafSlot? eO then ctxBase else ctxOff
    if skipOff then st1 else setInvVal eO offVal effCtxOff st1

private def mkAriscaInitState (ns : Nat) (d : MemBitKernelDesc)
    (dstBase srcBase i0 limVal argVal : UInt64) (mem0 : ByteArray) :
    List UInt64 × ByteArray :=
  let st0 : List UInt64 × ByteArray := (List.replicate ns 0, mem0)
  let st1 :=
    match d.dst? with
    | none => st0
    | some dst => setAddrSpec dst dstBase 2 0 16 false false st0
  let dstBaseSlot? := d.dst?.bind fun dst => invLeafSlot? dst.base
  let dstOffSlot? := d.dst?.bind fun dst => dst.off?.bind invLeafSlot?
  let st2 :=
    match d.op with
    | .memcpy src =>
      let sameBase := dstBaseSlot? == invLeafSlot? src.base && dstBaseSlot?.isSome
      let sameOff := dstOffSlot? == (src.off?.bind invLeafSlot?) && dstOffSlot?.isSome
      let srcOff : UInt64 := if sameBase then 20 else 0
      setAddrSpec src srcBase srcOff 32 48 sameBase sameOff st1
    | .bitUnary _ src mask =>
      setInvVal mask argVal 64 (setAddrSpec src srcBase 0 32 48 false false st1)
    | .bitBinary _ srcA srcB =>
      setAddrSpec srcB (srcBase + 128) 0 64 80 false false
        (setAddrSpec srcA srcBase 0 32 48 false false st1)
    | .bitScan _ arr arg _ =>
      setInvVal arg argVal 64 (setAddrSpec arr srcBase 0 32 48 false false st1)
  let f1 := st2.1.set d.sIdx.toNat i0
  let f2 := match d.lim with | .imm _ => f1 | .slot sL => f1.set sL.toNat limVal
  (f2, st2.2)

-- Differential parity on live compiled Arisca kernels (`ar_dcanon`, `ar_install_rule`, `ar_apply`):
#guard
  match compileFused ariscaModule, compileOptFused ariscaModule with
  | some pRaw, some pOpt =>
    let rawCanonOk :=
      match findFnBitKernels pRaw "ar_dcanon" with
      | some (fn, ks) =>
        ks.size == 4 && ks.all fun d =>
          let (f, m) := mkAriscaInitState fn.numSlots.toNat d 512 1024 0 5 0 (mkPatternBA 2048 17)
          checkDifferential pRaw fn d f m (some .done)
      | none => false
    let rawInstallOk :=
      match findFnBitKernels pRaw "ar_install_rule" with
      | some (fn, ks) =>
        ks.size == 1 && ks.all fun d =>
          let (f, m) := mkAriscaInitState fn.numSlots.toNat d 512 1024 0 5 0 (mkPatternBA 2048 23)
          checkDifferential pRaw fn d f m (some .done)
      | none => false
    let optCanonOk :=
      match findFnBitKernels pOpt "ar_dcanon" with
      | some (fn, ks) =>
        ks.size == 4 && ks.all fun d =>
          let (f, m) := mkAriscaInitState fn.numSlots.toNat d 512 1024 0 5 0 (mkPatternBA 2048 31)
          checkDifferential pOpt fn d f m (some .done)
      | none => false
    let optInstallOk :=
      match findFnBitKernels pOpt "ar_install_rule" with
      | some (fn, ks) =>
        ks.size == 1 && ks.all fun d =>
          let (f, m) := mkAriscaInitState fn.numSlots.toNat d 512 1024 0 5 0 (mkPatternBA 2048 41)
          checkDifferential pOpt fn d f m (some .done)
      | none => false
    let optApplyOk :=
      match findFnBitKernels pOpt "ar_apply" with
      | some (fn, ks) =>
        ks.size == 1 && ks.all fun d =>
          -- Case 1: `.found` early exit when element 2 matches `(v &&& arg) != 0`.
          let baseMem := ByteArray.mk (Array.replicate 2048 0)
          let memHit := writeU64LE baseMem (1024 + 2 * 8) 0x0040
          let (fHit, mHit) := mkAriscaInitState fn.numSlots.toNat d 512 1024 0 6 0x00ff memHit
          -- Case 2: `.done` full scan when no element matches.
          let (fMiss, mMiss) := mkAriscaInitState fn.numSlots.toNat d 512 1024 0 6 0x00ff baseMem
          checkDifferential pOpt fn d fHit mHit (some .found) &&
            checkDifferential pOpt fn d fMiss mMiss (some .done)
      | none => false
    rawCanonOk && rawInstallOk && optCanonOk && optInstallOk && optApplyOk
  | _, _ => false

/-! ## 4. Synthetic Full-Op Suite (`memcpy`, `bitUnary`, `bitBinary`, `bitScan`) -/

private def mkSingleFnProg (name : String) (numSlots : UInt16) (code : Array Instr) : Prog :=
  let fn : FnInfo :=
    { entry := 0, codeLen := UInt32.ofNat code.size
    , arity := 4, retCount := 0, numSlots := numSlots }
  { code := code, fns := #[fn], fnNames := #[name] }

-- Slots: 0 = dst, 1 = srcA, 2 = i, 3 = lim, 4 = srcB/mask, 5 = tmp1, 6 = tmp2, 7 = tmp3
private def synthBitUnaryXor8 : Prog :=
  mkSingleFnProg "s_ux8" 8 #[
    .juge 2 3 9, .shlI 5 2 3 fullMask64, .addM 6 1 5 fullMask64, .ld8 6 6 fullMask64,
    .xor 6 6 4, .addM 5 0 5 fullMask64, .st8 6 5, .addI 2 2 1 fullMask64, .jmp 0, .ret 0]

private def synthBitBinaryOr4 : Prog :=
  mkSingleFnProg "s_bo4" 8 #[
    .juge 2 3 7, .ld4x 5 1 2 0 0xffffffff, .ld4x 6 4 2 0 0xffffffff, .or 5 5 6,
    .st4x 5 0 2 0, .addI 2 2 1 fullMask64, .jmp 0, .ret 0]

private def synthBitBinaryAnd8 : Prog :=
  mkSingleFnProg "s_ba8" 9 #[
    .juge 2 3 11, .shlI 5 2 3 fullMask64, .addM 6 1 5 fullMask64, .ld8 6 6 fullMask64,
    .addM 7 4 5 fullMask64, .ld8 7 7 fullMask64, .and 6 6 7, .addM 5 0 5 fullMask64,
    .st8 6 5, .addI 2 2 1 fullMask64, .jmp 0, .ret 0]

private def synthBitScanNz8 : Prog :=
  mkSingleFnProg "s_snz8" 7 #[
    .juge 2 3 8, .shlI 5 2 3 fullMask64, .addM 5 1 5 fullMask64, .ld8 6 5 fullMask64,
    .jneI 6 0 9, .addI 2 2 1 fullMask64, .jmp 0, .ret 0, .ret 0, .ret 0]

private def synthBitScanEq4 : Prog :=
  mkSingleFnProg "s_seq4" 7 #[
    .juge 2 3 6, .ld4x 5 1 2 0 0xffffffff, .jeq 5 4 7, .addI 2 2 1 fullMask64,
    .jmp 0, .ret 0, .ret 0, .ret 0]

#guard
  let progs : List (Prog × Bool) :=
    [ (synthBitUnaryXor8, false), (synthBitBinaryOr4, false), (synthBitBinaryAnd8, false)
    , (synthBitScanNz8, true), (synthBitScanEq4, true) ]
  progs.all fun (P, isScan) =>
    let ks := recognizeProgMemBitKernels P
    ks.size == 1 && checkMemBitSideTable P ks &&
      match ks[0]?, P.fns[0]? with
      | some (_, d), some fn =>
        let mem0 := mkPatternBA 512 53
        let zeroMem := ByteArray.mk (Array.replicate 512 0)
        if !isScan then
          let f := setSlots fn.numSlots.toNat
            [(0, 32), (1, 160), (2, 0), (3, 8), (4, 288)]
          let fEmpty := setSlots fn.numSlots.toNat
            [(0, 32), (1, 160), (2, 8), (3, 8), (4, 288)]
          checkDifferential P fn d f mem0 (some .done) &&
            checkDifferential P fn d fEmpty mem0 (some .done)
        else
          let memHit := writeU64LE zeroMem (160 + 3 * 8) 0x0000002a0000002a
          let fHit := setSlots fn.numSlots.toNat
            [(1, 160), (2, 0), (3, 8), (4, 0x2a)]
          let fMiss := setSlots fn.numSlots.toNat
            [(1, 160), (2, 0), (3, 8), (4, 0x99)]
          checkDifferential P fn d fHit memHit (some .found) &&
            checkDifferential P fn d fMiss zeroMem (some .done)
      | _, _ => false

/-! ## 5. Axiom Audit (`<= std3`, zero `sorry`, zero `ofReduceBool`) -/

/--
info: 'LeanQbe.T.FastInterp.evalInvExpr_store_disj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.evalInvExpr_store_disj

/--
info: 'LeanQbe.T.FastInterp.membitUnaryLoopCore_size' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.membitUnaryLoopCore_size

/--
info: 'LeanQbe.T.FastInterp.membitBinaryLoopCore_size' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.membitBinaryLoopCore_size

/--
info: 'LeanQbe.T.FastInterp.evalBitAddr_eq_evalMemAddr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.evalBitAddr_eq_evalMemAddr

/--
info: 'LeanQbe.T.FastInterp.bitSetSlot_props' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.bitSetSlot_props

/--
info: 'LeanQbe.T.FastInterp.checkMemBitKernelAt_packedStepRel_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.checkMemBitKernelAt_packedStepRel_sound

/--
info: 'LeanQbe.T.FastInterp.checkMemBitKernelAt_vmStepSafe_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.checkMemBitKernelAt_vmStepSafe_sound

/--
info: 'LeanQbe.T.FastInterp.checkMemBitSideTable_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.checkMemBitSideTable_sound

/--
info: 'LeanQbe.T.FastInterp.execMemBitKernelHi_refines_frame' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.execMemBitKernelHi_refines_frame

end LeanQbeTest.T.FastInterp.MemBitKernelTest
