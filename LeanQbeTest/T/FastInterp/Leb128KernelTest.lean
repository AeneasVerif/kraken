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
import LeanQbe.T.FastInterp.Leb128Kernel
import LeanQbe.T.FastInterp.Leb128KernelLemmas
import LeanQbe.T.Examples.LratBytes.Spec.Lib.Module
meta import LeanQbe.T.Inline
meta import LeanQbe.T.InlinePlan
meta import LeanQbe.T.FastInterp.Compile
meta import LeanQbe.T.FastInterp.SlotAlloc
meta import LeanQbe.T.FastInterp.Fuse
meta import LeanQbe.T.FastInterp.IrPrepass
meta import LeanQbe.T.FastInterp.Leb128Kernel
meta import LeanQbe.T.Examples.LratBytes.Spec.Lib.Module

/-!
# FastInterp `Leb128Kernel` Unit, Live-LRAT, Parity & Axiom Tests (`Leb128KernelTest`)

Verifies the pure-Lean `Leb128Kernel` varint decoder & recognizer:
1. Live `LratBytes` (`lb_read_add_lits`, `lb_rat_exhaustive`, `lb_rat_check`, `lb_rup_check`,
   `lb_check_prf`) pattern recognition across both raw unrotated (`8` kernels) and
   `fiPrepass` rotated (`8` kernels) compiled+fused bytecode, plus `checkLeb128SideTable` and
   negative validator checks.
2. Bit-exact differential parity (`AVM.step` == `execLeb128KernelHi` == `execLeb128KernelFrame`
   == `scanLeb128U64`/`scanLeb128I64` == independent reference) across all `16` live `LratBytes`
   loops (1-byte fast path, multi-byte, overflow, EOF, nonzero `(acc0, sh0)`, and OOB traps).
3. Synthetic SLEB128 (`signExt = true`, `ptrCmpGe = true/false`, unrotated & rotated) parity,
   `decodeZigZag64_encode` round-trip checks, and `#print axioms` `<= std3` audit.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterp.Leb128KernelTest

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.LratBytes

/-! ## 1. Shared Test Harness Helpers -/

private def baToMem64 (ba : ByteArray) : Mem 64 := Id.run do
  let mut m : Mem 64 := ∅
  for addr in [:ba.size] do
    m := m.insert (BitVec.ofNat 64 addr) (ba.get! addr)
  return m

private def writeU64LEBA (ba : ByteArray) (addr : Nat) (v : UInt64) : ByteArray := Id.run do
  let mut out := ba
  for j in [:8] do
    let byte := UInt8.ofNat ((v >>> UInt64.ofNat (8 * j)).toNat % 256)
    out := out.set! (addr + j) byte
  return out

private def readU64LEBA (ba : ByteArray) (addr : Nat) : UInt64 := Id.run do
  let mut acc : UInt64 := 0
  for j in [:8] do
    let b : UInt64 := UInt64.ofNat (ba.get! (addr + j)).toNat
    acc := acc ||| (b <<< UInt64.ofNat (8 * j))
  return acc

private def writeBytesBA (ba : ByteArray) (baseOff : Nat) (bs : List UInt8) :
    ByteArray := Id.run do
  let mut out := ba
  let mut idx := 0
  for b in bs do
    out := out.set! (baseOff + idx) b
    idx := idx + 1
  return out

private def frameToHi (f : List UInt64) : ByteArray := Id.run do
  let mut hi := ByteArray.mk (Array.replicate (f.length * 8) 0)
  let mut idx := 0
  for v in f do
    hi := writeU64LEBA hi (idx * 8) v
    idx := idx + 1
  return hi

private def hiToFrame (hi : ByteArray) (ns : Nat) : List UInt64 :=
  (List.range ns).map fun k => readU64LEBA hi (k * 8)

private def frameAgreeBool (ns : Nat) (row : Array Bool) (f1 f2 : List UInt64) : Bool :=
  f1.length == ns && f2.length == ns && row.size == ns &&
    (List.range ns).all fun v => !row.getD v false || f1.getD v 0 == f2.getD v 0

private def stepAVMUntilAny (P : Prog) (stopPCs : List Nat) (fuel : Nat) (s : AVM.State) :
    Option AVM.State :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    if stopPCs.contains s.pc then
      some s
    else
      match AVM.step P s with
      | .next s' => stepAVMUntilAny P stopPCs fuel' s'
      | _ => none

private def stepAVMTrapsAny (P : Prog) (stopPCs : List Nat) (fuel : Nat) (s : AVM.State) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    if stopPCs.contains s.pc then
      false
    else
      match AVM.step P s with
      | .next s' => stepAVMTrapsAny P stopPCs fuel' s'
      | .trap => true
      | .done _ _ => false

private def compileFused (m : LeanQbe.T.Module) : Option Prog :=
  match FastInterp.compile m with
  | .error _ => none
  | .ok p => some (FastInterp.fuse (FastInterp.slotAlloc p))

private def lratPrepassMod : LeanQbe.T.Module :=
  fiPrepass (policyToInlPlan InlinePolicy.b5 lratBytesModule) lratBytesModule

/-- Independent loop-based LEB128/SLEB128 reference decoder for differential parity. -/
private def refLeb128 (mem : ByteArray) (ptr0 endPtr acc0 sh0 maxShift : UInt64)
    (ptrCmpGe isRotated signExt : Bool) : Option Leb128Result := Id.run do
  if !(maxShift ≤ 70 && sh0 ≤ 0xfffffffffffffff8) then
    return none
  let mut ptr := ptr0
  let mut acc := acc0
  let mut sh := sh0
  let mut first := true
  for _ in [:16] do
    let checkEnd := !(first && isRotated)
    first := false
    let atEnd := if ptrCmpGe then decide (endPtr ≤ ptr) else ptr == endPtr
    if checkEnd && atEnd then
      return some { exit := .fail, ptr := ptr, acc := acc, sh := sh, lastByte := 0 }
    if h : ptr.toNat < mem.size then
      let b := mem[ptr.toNat]'h
      ptr := ptr + 1
      acc := acc ||| ((b.toUInt64 &&& 0x7f) <<< sh)
      if (b &&& 0x80) == 0 then
        if signExt && (b &&& 0x40) != 0 then
          let sh1 := sh + 7
          let accS := if sh1 < 64 then acc ||| (0xffffffffffffffff <<< sh1) else acc
          return some { exit := .done, ptr := ptr, acc := accS, sh := sh1, lastByte := b }
        return some { exit := .done, ptr := ptr, acc := acc, sh := sh, lastByte := b }
      sh := sh + 7
      if !(sh < maxShift) then
        return some { exit := .fail, ptr := ptr, acc := acc, sh := sh, lastByte := b }
    else
      return none
  return none

private def mkLeb128Frame (ns : Nat) (d : Leb128KernelDesc)
    (ptr endPtr acc sh : UInt64) : List UInt64 := Id.run do
  let mut f := (List.range ns).map fun k => UInt64.ofNat (0x1000 + k)
  f := f.set d.sPtr.toNat ptr
  f := f.set d.sEnd.toNat endPtr
  f := f.set d.sAcc.toNat acc
  f := f.set d.sSh.toNat sh
  f := f.set d.sByte.toNat 0xdead
  f := f.set d.sLo.toNat 0xbeef
  f := f.set d.sTmp.toNat 0xcafe
  return f

private def checkLeb128Case (P : Prog) (fn : FnInfo) (d : Leb128KernelDesc)
    (payload : List UInt8) (endDelta : Int) (acc0 sh0 : UInt64) : Bool :=
  let sl := extractSlice P.code fn
  let liveIn := computeLiveHints P.fns fn sl
  let baseOff : Nat := 16
  let memSz := baseOff + payload.length + 16
  let mem := writeBytesBA (ByteArray.mk (Array.replicate memSz 0xaa)) baseOff payload
  let ptr0 := UInt64.ofNat baseOff
  let endNat : Nat := Int.toNat (Int.ofNat (baseOff + payload.length) + endDelta)
  let endPtr := UInt64.ofNat endNat
  let f0 := mkLeb128Frame fn.numSlots.toNat d ptr0 endPtr acc0 sh0
  let hi0 := frameToHi f0
  let s0 : AVM.State := {
    pc := fn.entry.toNat + d.headerOff
    frame := f0
    retCount := fn.retCount.toNat
    mem := baToMem64 mem
    stk := []
  }
  let donePC := fn.entry.toNat + d.doneOff
  let failPC := fn.entry.toNat + d.failOff
  let fuel := 256
  let rawOpt :=
    if d.signExt then
      scanLeb128I64 mem ptr0 endPtr acc0 sh0 d.maxShift d.ptrCmpGe d.isRotated
    else
      scanLeb128U64 mem ptr0 endPtr acc0 sh0 d.maxShift d.ptrCmpGe d.isRotated
  let refOpt :=
    refLeb128 mem ptr0 endPtr acc0 sh0 d.maxShift d.ptrCmpGe d.isRotated d.signExt
  if hhi : hi0.size < USize.size then
    match stepAVMUntilAny P [donePC, failPC] fuel s0,
          execLeb128KernelFrame d f0 mem,
          execLeb128KernelHi d hi0 mem hhi,
          rawOpt,
          refOpt with
    | some sA, some (exFr, fFr), some (exHi, hiOut), some rRaw, some rRef =>
      let expOff := d.exitOff rRef.exit
      let expPC := fn.entry.toNat + expOff
      let liveExit := liveIn.getD expOff #[]
      let fHi := hiToFrame hiOut fn.numSlots.toNat
      let presOk :=
        (List.range fn.numSlots.toNat).all fun k =>
          let isCore :=
            k == d.sPtr.toNat || k == d.sAcc.toNat || k == d.sSh.toNat ||
            k == d.sByte.toNat || k == d.sLo.toNat || k == d.sTmp.toNat
          isCore || fFr.getD k 0 == f0.getD k 0
      sA.pc == expPC &&
      exFr == rRef.exit && exHi == rRef.exit &&
      rRaw == rRef &&
      AVM.frameGet fFr d.sPtr == rRef.ptr &&
      AVM.frameGet fFr d.sAcc == rRef.acc &&
      AVM.frameGet fFr d.sSh == rRef.sh &&
      AVM.frameGet sA.frame d.sPtr == rRef.ptr &&
      AVM.frameGet sA.frame d.sAcc == rRef.acc &&
      AVM.frameGet sA.frame d.sSh == rRef.sh &&
      frameAgreeBool fn.numSlots.toNat liveExit fFr sA.frame &&
      fHi == fFr && presOk
    | _, _, _, _, _ => false
  else false

private def checkLeb128TrapCase (P : Prog) (fn : FnInfo) (d : Leb128KernelDesc)
    (mem : ByteArray) (ptr0 endPtr acc0 sh0 : UInt64) : Bool :=
  let f0 := mkLeb128Frame fn.numSlots.toNat d ptr0 endPtr acc0 sh0
  let hi0 := frameToHi f0
  let s0 : AVM.State := {
    pc := fn.entry.toNat + d.headerOff
    frame := f0
    retCount := fn.retCount.toNat
    mem := baToMem64 mem
    stk := []
  }
  let donePC := fn.entry.toNat + d.doneOff
  let failPC := fn.entry.toNat + d.failOff
  let rawOpt :=
    if d.signExt then
      scanLeb128I64 mem ptr0 endPtr acc0 sh0 d.maxShift d.ptrCmpGe d.isRotated
    else
      scanLeb128U64 mem ptr0 endPtr acc0 sh0 d.maxShift d.ptrCmpGe d.isRotated
  if hhi : hi0.size < USize.size then
    rawOpt.isNone &&
    (execLeb128KernelFrame d f0 mem).isNone &&
    (execLeb128KernelHi d hi0 mem hhi).isNone &&
    stepAVMTrapsAny P [donePC, failPC] 128 s0
  else false

/-! ## 2. Live `LratBytes` Recognition, Negative Validator & Parity Tests -/

private def checkNegLeb128 (P : Prog) (fn : FnInfo) (d : Leb128KernelDesc) : Bool :=
  let sl := extractSlice P.code fn
  let liveIn := computeLiveHints P.fns fn sl
  let slBadHdr := sl.set! d.headerOff (.mov 0 0)
  let slBadCore := sl.set! (if d.isRotated then d.headerOff + 3 else d.headerOff + 4) (.mov 0 0)
  let slBadCont := sl.set! d.contOff (.mov 0 0)
  let fnZero : FnInfo := { fn with numSlots := 0 }
  let badEntry : Array (Nat × Leb128KernelDesc) :=
    #[(0, { d with maxShift := d.maxShift + 1 })]
  (checkLeb128KernelAt P.fns fn sl liveIn (d.headerOff + 1)).isNone &&
  (checkLeb128KernelAt P.fns fn sl liveIn sl.size).isNone &&
  (checkLeb128KernelAt P.fns fn slBadHdr liveIn d.headerOff).isNone &&
  (checkLeb128KernelAt P.fns fn slBadCore liveIn d.headerOff).isNone &&
  (checkLeb128KernelAt P.fns fn slBadCont liveIn d.headerOff).isNone &&
  (checkLeb128KernelAt P.fns fnZero sl liveIn d.headerOff).isNone &&
  (checkLeb128KernelAt P.fns fn sl liveIn.pop d.headerOff).isNone &&
  !checkLeb128SideTable P badEntry

private def testLratLeb128Kernel (P : Prog) (fi : Nat) (d : Leb128KernelDesc)
    (expectRotated : Bool) : Bool :=
  let fn := P.fns[fi]!
  let sl := extractSlice P.code fn
  let liveIn := computeLiveHints P.fns fn sl
  let okMeta :=
    d.isRotated == expectRotated &&
    !d.signExt && !d.ptrCmpGe && d.maxShift == 28 &&
    checkLeb128KernelAt P.fns fn sl liveIn d.headerOff == some d &&
    leb128DescSlotsLive (liveIn.getD d.headerOff #[]) d &&
    checkNegLeb128 P fn d
  let okCases :=
    checkLeb128Case P fn d [0x00] 0 0 0 &&
    checkLeb128Case P fn d [0x01] 0 0 0 &&
    checkLeb128Case P fn d [0x7f] 0 0 0 &&
    checkLeb128Case P fn d [0x80, 0x01] 0 0 0 &&
    checkLeb128Case P fn d [0xff, 0x7f] 0 0 0 &&
    checkLeb128Case P fn d [0x80, 0x80, 0x01] 0 0 0 &&
    checkLeb128Case P fn d [0xff, 0xff, 0xff, 0x7f] 0 0 0 &&
    checkLeb128Case P fn d [0x80, 0x80, 0x80, 0x80, 0x01] 0 0 0 &&
    checkLeb128Case P fn d [0x80, 0x80] 0 0 0 &&
    checkLeb128Case P fn d [0x81, 0x02] 0 0x55 7 &&
    (if expectRotated then
      checkLeb128Case P fn d [0x2a] (-1) 0 0 &&
      checkLeb128Case P fn d [0x80] (-1) 0 0
    else
      checkLeb128Case P fn d [] 0 0 0)
  let smallMem := ByteArray.mk (Array.replicate 4 0x80)
  let okTrap :=
    (if expectRotated then
      checkLeb128TrapCase P fn d smallMem 8 8 0 0
    else
      checkLeb128TrapCase P fn d smallMem 8 16 0 0 &&
      -- Unrotated loop with ptr == end takes .fail without touching out-of-bounds memory.
      match execLeb128KernelFrame d (mkLeb128Frame fn.numSlots.toNat d 8 8 0 0) smallMem with
      | some (.fail, _) => true
      | _ => false)
  okMeta && okCases && okTrap

private def testLratProg (P : Prog) (expectRotated : Bool) : Bool :=
  let all := recognizeProgLeb128Kernels P
  let countFn (nm : String) : Nat :=
    (all.toList.filter fun (fi, _) => P.fnNames[fi]! == nm).length
  let okCounts :=
    all.size == 8 &&
    checkLeb128SideTable P all &&
    countFn "lb_read_add_lits" == 1 &&
    countFn "lb_rat_check" == 2 &&
    countFn "lb_rup_check" == 2 &&
    (if expectRotated then
      countFn "lb_check_prf" == 3
    else
      countFn "lb_rat_exhaustive" == 1 && countFn "lb_check_prf" == 2)
  okCounts && all.all fun (fi, d) => testLratLeb128Kernel P fi d expectRotated

-- Live `LratBytes` `lb_read_*` / LEB128 recognition (`8` raw + `8` prepass) & bit-exact parity
#guard
  match compileFused lratBytesModule, compileFused lratPrepassMod with
  | some pRaw, some pOpt =>
    testLratProg pRaw false && testLratProg pOpt true
  | _, _ => false

/-! ## 3. Synthetic SLEB128 (`signExt = true`, `juge`/`jeq`) & ZigZag Parity Tests -/

private def slebUnrotProg : Prog :=
  let code : Array Instr := #[
    .juge 0 1 19,
    .ld1 4 0 0xff,
    .addI 0 0 1 0xffffffffffffffff,
    .andI 5 4 0x7f,
    .shlM 5 5 3 64 0xffffffffffffffff,
    .or 2 2 5,
    .jntst 4 0x80 11,
    .addI 3 3 7 0xffffffffffffffff,
    .cmpI 2 6 3 70 0,
    .jnz 6 0,
    .jmp 19,
    .jntst 4 0x40 18,
    .addI 3 3 7 0xffffffffffffffff,
    .cmpI 2 6 3 64 0,
    .jeqI 6 0 18,
    .movI 5 0xffffffffffffffff,
    .shlM 5 5 3 64 0xffffffffffffffff,
    .or 2 2 5,
    .ret 2,
    .ret 2
  ]
  let fn : FnInfo := { entry := 0, codeLen := 20, arity := 4, retCount := 1, numSlots := 7 }
  { code := code, fns := #[fn], fnNames := #["sleb_unrot"] }

private def slebRotProg : Prog :=
  let code : Array Instr := #[
    .ld1 4 0 0xff,
    .addI 0 0 1 0xffffffffffffffff,
    .andI 5 4 0x7f,
    .shlM 5 5 3 64 0xffffffffffffffff,
    .or 2 5 2,
    .jtst 4 0x80 15,
    .jntst 4 0x40 13,
    .addI 3 3 7 0xffffffffffffffff,
    .cmpI 2 6 3 64 0,
    .jeqI 6 0 13,
    .movI 5 0xffffffffffffffff,
    .shlM 5 5 3 64 0xffffffffffffffff,
    .or 2 5 2,
    .ret 2,
    .ret 2,
    .addI 3 3 7 0xffffffffffffffff,
    .cmpI 2 6 3 64 0,
    .jeqI 6 0 14,
    .jeq 0 1 14,
    .jmp 0
  ]
  let fn : FnInfo := { entry := 0, codeLen := 20, arity := 4, retCount := 1, numSlots := 7 }
  { code := code, fns := #[fn], fnNames := #["sleb_rot"] }

private def checkSlebSuite (P : Prog) (expectRot expectGe : Bool) (expectMax : UInt64) : Bool :=
  let all := recognizeProgLeb128Kernels P
  match all[0]? with
  | some (0, d) =>
    let fn := P.fns[0]!
    let tenNeg : List UInt8 := [0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x7f]
    let tenPos : List UInt8 := [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x00]
    let elevenOvf : List UInt8 :=
      [0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x00]
    all.size == 1 && checkLeb128SideTable P all &&
    d.isRotated == expectRot && d.signExt && d.ptrCmpGe == expectGe &&
    d.maxShift == expectMax &&
    checkLeb128Case P fn d [0x00] 0 0 0 &&
    checkLeb128Case P fn d [0x3f] 0 0 0 &&
    checkLeb128Case P fn d [0x7f] 0 0 0 &&
    checkLeb128Case P fn d [0x40] 0 0 0 &&
    checkLeb128Case P fn d [0xc0, 0x00] 0 0 0 &&
    checkLeb128Case P fn d [0x80, 0x7f] 0 0 0 &&
    checkLeb128Case P fn d tenNeg 0 0 0 &&
    checkLeb128Case P fn d tenPos 0 0 0 &&
    checkLeb128Case P fn d elevenOvf 0 0 0 &&
    (if expectGe then
      checkLeb128Case P fn d [0x7f] (-4) 0 0
    else
      checkLeb128Case P fn d [0x7f] (-1) 0 0) &&
    -- Guard failure when `sh0 > 2^64 - 8` returns `none` across pure & VM wrappers.
    (scanLeb128I64 ByteArray.empty 0 8 0 0xfffffffffffffff9 d.maxShift d.ptrCmpGe
      d.isRotated).isNone
  | _ => false

-- Unrotated (`juge`, `maxShift = 70`) and rotated (`jeq`, `maxShift = 64`) SLEB128 parity
#guard checkSlebSuite slebUnrotProg false true 70 && checkSlebSuite slebRotProg true false 64

-- ZigZag 64-bit round-trip sanity on edge values
#guard
  let vals : List UInt64 :=
    [0, 1, 2, 0x7fffffffffffffff, 0x8000000000000000, 0xffffffffffffffff, 0xdeadbeefcafebabe]
  vals.all fun s => decodeZigZag64 (encodeZigZag64 s) == s

/-! ## 4. Kernel Axiom Audit (`<= std3`, `0` sorry, `0` unsafe, `0` extern) -/

/--
info: 'LeanQbe.T.FastInterp.u64_shl_mod64' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.u64_shl_mod64

/--
info: 'LeanQbe.T.FastInterp.u8_toUInt64_and_ff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.u8_toUInt64_and_ff

/--
info: 'LeanQbe.T.FastInterp.u8_and_eq_zero_iff_u64' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.u8_and_eq_zero_iff_u64

/--
info: 'LeanQbe.T.FastInterp.decodeZigZag64_encode' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.decodeZigZag64_encode

/--
info: 'LeanQbe.T.FastInterp.scanLeb128U64_oneByte_fast' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.scanLeb128U64_oneByte_fast

/--
info: 'LeanQbe.T.FastInterp.scanLeb128Cont_fuel_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.scanLeb128Cont_fuel_eq

/--
info: 'LeanQbe.T.FastInterp.scanLeb128Cont_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.scanLeb128Cont_succ

/--
info: 'LeanQbe.T.FastInterp.checkLeb128KernelAt_packedStepRel_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.checkLeb128KernelAt_packedStepRel_sound

/--
info: 'LeanQbe.T.FastInterp.checkLeb128KernelAt_vmStepSafe_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.checkLeb128KernelAt_vmStepSafe_sound

/--
info: 'LeanQbe.T.FastInterp.checkLeb128SideTable_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.checkLeb128SideTable_sound

/--
info: 'LeanQbe.T.FastInterp.execLeb128KernelHi_refines_frame' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.execLeb128KernelHi_refines_frame

end LeanQbeTest.T.FastInterp.Leb128KernelTest
