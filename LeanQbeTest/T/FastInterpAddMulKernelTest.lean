/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.Compile
import LeanQbe.T.FastInterp.SlotAlloc
import LeanQbe.T.FastInterp.Fuse
import LeanQbe.T.FastInterp.IrPrepass
import LeanQbe.T.FastInterp.AddMulKernel
import LeanQbe.T.FastInterp.AddMulKernelLemmas
import LeanQbe.T.Examples.FastInterp.BigNumFiPrepass
import LeanQbe.T.Native.Std3Guard
import LeanQbeTest.T.Common.MemFixtures
meta import LeanQbe.T.FastInterp.Compile
meta import LeanQbe.T.FastInterp.SlotAlloc
meta import LeanQbe.T.FastInterp.Fuse
meta import LeanQbe.T.FastInterp.IrPrepass
meta import LeanQbe.T.FastInterp.AddMulKernel
meta import LeanQbe.T.Examples.FastInterp.BigNumFiPrepass
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.MemFixtures

/-!
# FastInterp `AddMulKernel` Unit, Live-BigNum, Parity & Axiom Tests (`FastInterpAddMulKernelTest`)

M6 private-import leaf test verifying `LeanQbe.T.FastInterp.AddMulKernel` and
`LeanQbe.T.FastInterp.AddMulKernelLemmas`:
1. `#assert_std3` & `#guard_msgs in #print axioms` (`<= std3`, `0` sorry, `0` unsafe) across all
   public `AddMulKernel` and `AddMulKernelLemmas` theorems and pure definitions.
2. Live BigNum `bn_mul` (`bignumFiOptMod` and `fiPrepassNoInl bignumFiMod`) recognition (`10` loops:
   `mul1`/`addmul1`, `unroll4`/`unroll1`, `hasZeroInit` true/false, `checkAddMulSideTable`), plus
   negative validator & tampered side-table checks.
3. Bit-exact differential parity (`AVM.step` == `execAddMulAVM` == `execAddMulFrame` ==
   `execAddMulHiWithMem` == `execAddMulHi` == independent `Nat` BigNum reference) across all `10`
   recognized `bn_mul` loops, guard rejections (`idx >= lim`, unaligned `unroll4` count, nonzero
   `sZero` when `!hasZeroInit`), and out-of-bounds trap parity.
4. Synthetic minimal `mul_1` / `addmul_1` unit programs (`1x` and `4x` unrolled, `AVM.run` full
   completion parity against `execAddMulHi`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterpAddMulKernelTest

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.FastInterp
open LeanQbeTest.T.Common.MemFixtures

/-! ## 1. Compile-Time Axiom & Purity Audit (`<= std3`) -/

#assert_std3 LeanQbe.T.FastInterp.addMulHi64
#assert_std3 LeanQbe.T.FastInterp.execAddMulFrame
#assert_std3 LeanQbe.T.FastInterp.execAddMulAVM
#assert_std3 LeanQbe.T.FastInterp.checkAddMulBoundsU_spec
#assert_std3 LeanQbe.T.FastInterp.matchAddMulAt
#assert_std3 LeanQbe.T.FastInterp.checkAddMulAt
#assert_std3 LeanQbe.T.FastInterp.recognizeProgAddMul
#assert_std3 LeanQbe.T.FastInterp.checkAddMulSideTable
#assert_std3 LeanQbe.T.FastInterp.addMulDesc_eq_of_beq
#assert_std3 LeanQbe.T.FastInterp.checkAddMulSideTable_sound
#assert_std3 LeanQbe.T.FastInterp.checkAddMulAt_avm_sound

-- Theorems over `ByteArrayLE.lean` (`@[extern c inline]` LE polyfills) audited via `#print axioms`:
/-- info:
'LeanQbe.T.FastInterp.checkAddMulBoundsU_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.checkAddMulBoundsU_spec

/-- info:
'LeanQbe.T.FastInterp.checkAddMulAt_localSteps_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.checkAddMulAt_localSteps_sound

/-- info:
'LeanQbe.T.FastInterp.checkAddMulAt_packedStepRel_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.checkAddMulAt_packedStepRel_sound

/-- info:
'LeanQbe.T.FastInterp.checkAddMulAt_vmStepSafe_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.checkAddMulAt_vmStepSafe_sound

/-- info:
'LeanQbe.T.FastInterp.addMulDesc_eq_of_beq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.addMulDesc_eq_of_beq

/-- info:
'LeanQbe.T.FastInterp.checkAddMulSideTable_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.checkAddMulSideTable_sound

/-- info:
'LeanQbe.T.FastInterp.checkAddMulAt_avm_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.checkAddMulAt_avm_sound

/-! ## 2. Shared Test Helpers & Independent Reference Model -/

private def compileFused (M : Module) : Option Prog :=
  match FastInterp.compile M with
  | .error _ => none
  | .ok p => some (FastInterp.fuse (FastInterp.slotAlloc p))

private def frameAgreeBool (ns : Nat) (row : Array Bool) (f1 f2 : List UInt64) : Bool :=
  f1.length == ns && f2.length == ns && row.size == ns &&
    (List.range ns).all fun v => !row.getD v false || f1.getD v 0 == f2.getD v 0

private def readLimbsMem64 (m : Mem 64) (base : UInt64) (n : Nat) : Option (List UInt64) :=
  (List.range n).mapM fun k =>
    AVM.memLoad m 8 false (base + (UInt64.ofNat k <<< 3)) 0xffffffffffffffff

private def stepAVMUntil (P : Prog) (stopPC : Nat) (fuel : Nat) (s : AVM.State) :
    Option AVM.State :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    if s.pc == stopPC then
      some s
    else
      match AVM.step P s with
      | .next s' => stepAVMUntil P stopPC fuel' s'
      | _ => none

private def stepAVMTraps (P : Prog) (stopPC : Nat) (fuel : Nat) (s : AVM.State) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    if s.pc == stopPC then
      false
    else
      match AVM.step P s with
      | .next s' => stepAVMTraps P stopPC fuel' s'
      | .trap => true
      | .done _ _ => false

private def mkAddMulFrame (ns : Nat) (d : AddMulDesc)
    (idx0 lim bPtr oPtr mul carry0 zVal : UInt64) : List UInt64 := Id.run do
  let mut f := List.replicate ns 0
  f := f.set d.sIdx.toNat idx0
  f := f.set d.sLim.toNat lim
  f := f.set d.sB.toNat bPtr
  f := f.set d.sO.toNat oPtr
  f := f.set d.sMul.toNat mul
  f := f.set d.sCarry.toNat carry0
  f := f.set d.sZero.toNat zVal
  return f

/-- Independent pure-`Nat` BigNum `mul_1`/`addmul_1` reference over `[idx0 .. lim)`. -/
private def refAddMul (isAddMul : Bool) (idx0 lim : Nat) (mul carry0 : UInt64)
    (bLimbs initO : List UInt64) : List UInt64 × UInt64 := Id.run do
  let mut out := initO.toArray
  let mut c := carry0.toNat
  let base264 : Nat := 2 ^ 64
  for k in [idx0:lim] do
    let bv := (bLimbs.getD k 0).toNat
    let ov := if isAddMul then (out.getD k 0).toNat else 0
    let total := bv * mul.toNat + ov + c
    if k < out.size then
      out := out.set! k (UInt64.ofNat (total % base264))
    c := total / base264
  return (out.toList, UInt64.ofNat c)

private def checkAddMulCase (P : Prog) (fn : FnInfo) (d : AddMulDesc)
    (idx0 lim : Nat) (carry0 mul zInit : UInt64)
    (bLimbs initO : List UInt64) : Bool :=
  let sl := extractSlice P.code fn
  let liveIn := computeLiveHints P.fns fn sl
  let liveExit := liveIn.getD d.exitOff #[]
  let pB : UInt64 := 64
  let pO : UInt64 := 256
  let mem0 := ByteArray.mk (Array.replicate 512 0)
  let mem1 := writeLimbsBA mem0 pB.toNat bLimbs
  let mem2 := writeLimbsBA mem1 pO.toNat initO
  let idxU := UInt64.ofNat idx0
  let limU := UInt64.ofNat lim
  let f0 := mkAddMulFrame fn.numSlots.toNat d idxU limU pB pO mul carry0 zInit
  let hi0 := frameToHi f0
  let s0 : AVM.State := {
    pc := fn.entry.toNat + d.headerOff
    frame := f0
    retCount := fn.retCount.toNat
    mem := baToMem64 mem2
    stk := []
  }
  let exitPC := fn.entry.toNat + d.exitOff
  let fuel := 128 * (lim + 2)
  let (expO, expCarry) := refAddMul d.isAddMul idx0 lim mul carry0 bLimbs initO
  if hhi : hi0.size < USize.size then
    if hmem : mem2.size < USize.size then
      match stepAVMUntil P exitPC fuel s0,
            execAddMulAVM d fn.entry.toNat s0,
            execAddMulFrame d f0 s0.mem,
            execAddMulHiWithMem d hi0 mem2 hhi hmem,
            execAddMulHi d hi0 mem2 hhi with
      | some sA, some sK, some (fFr, memFr), some (hiW, memW), some (hiD, memD) =>
        let totalOut := initO.length
        let outA := readLimbsMem64 sA.mem pO totalOut
        let outK := readLimbsMem64 sK.mem pO totalOut
        let outW := readLimbsBA memW pO totalOut
        let outD := readLimbsBA memD pO totalOut
        let fHiW := hiToFrame hiW fn.numSlots.toNat
        let fHiD := hiToFrame hiD fn.numSlots.toNat
        sA.pc == exitPC && sK.pc == exitPC &&
        frameAgreeBool fn.numSlots.toNat liveExit sK.frame sA.frame &&
        sK.frame == fFr && fHiW == fFr && fHiD == fFr &&
        AVM.frameGet sK.frame d.sIdx == limU &&
        AVM.frameGet sK.frame d.sCarry == expCarry &&
        (!d.hasZeroInit || AVM.frameGet sK.frame d.sZero == 0) &&
        outA == some expO && outK == some expO &&
        outW == expO && outD == expO &&
        memW == memD && mem64MatchesBA memFr memW
      | _, _, _, _, _ => false
    else false
  else false

/-! ## 3. Live BigNum `bn_mul` Recognition & Negative Validator Tests -/

private def checkBnMulSideTable (P : Prog) : Bool :=
  let all := recognizeProgAddMul P
  let okAll :=
    all.size == 10 &&
    checkAddMulSideTable P all &&
    all.all fun (fi, d) =>
      match P.fns[fi]?, P.fnNames[fi]? with
      | some fn, some nm =>
        let sl := extractSlice P.code fn
        let liveIn := computeLiveHints P.fns fn sl
        nm == "bn_mul" &&
        checkAddMulAt P.fns fn sl liveIn d.headerOff == some d
      | _, _ => false
  let hasMul1 := all.any fun (_, d) => !d.isAddMul && !d.unroll4
  let hasMul4 := all.any fun (_, d) => !d.isAddMul && d.unroll4
  let hasAddMul1 := all.any fun (_, d) => d.isAddMul && !d.unroll4
  let hasAddMul4 := all.any fun (_, d) => d.isAddMul && d.unroll4
  let hasZeroT := all.any fun (_, d) => d.hasZeroInit
  let hasZeroF := all.any fun (_, d) => !d.hasZeroInit
  okAll && hasMul1 && hasMul4 && hasAddMul1 && hasAddMul4 && hasZeroT && hasZeroF

private def checkBnMulNegative (P : Prog) : Bool :=
  let all := recognizeProgAddMul P
  match all[0]? with
  | none => false
  | some (fi, d) =>
    match P.fns[fi]? with
    | none => false
    | some fn =>
      let sl := extractSlice P.code fn
      let liveIn := computeLiveHints P.fns fn sl
      let slBadHdr := sl.set! d.headerOff (.mov 0 0)
      let slBadBody := sl.set! (d.headerOff + 2) .trap
      let slClobIdx := sl.set! (d.headerOff + 1) (.addI d.sIdx d.sIdx 1 0xffffffffffffffff)
      let fnZeroSlots : FnInfo := { fn with numSlots := 0 }
      let badAt0 := (checkAddMulAt P.fns fn sl liveIn (d.headerOff + 1)).isNone
      let badAtEnd := (checkAddMulAt P.fns fn sl liveIn sl.size).isNone
      let badHdr := (checkAddMulAt P.fns fn slBadHdr liveIn d.headerOff).isNone
      let badBody := (checkAddMulAt P.fns fn slBadBody liveIn d.headerOff).isNone
      let badClob := (checkAddMulAt P.fns fn slClobIdx liveIn d.headerOff).isNone
      let badZero := (checkAddMulAt P.fns fnZeroSlots sl liveIn d.headerOff).isNone
      let badLive := (checkAddMulAt P.fns fn sl liveIn.pop d.headerOff).isNone
      let tamperIdx := !checkAddMulSideTable P (all.set! 0 (fi + 1, d))
      let tamperHdr :=
        !checkAddMulSideTable P (all.set! 0 (fi, { d with headerOff := d.headerOff + 1 }))
      let tamperSlot := !checkAddMulSideTable P (all.set! 0 (fi, { d with sIdx := d.sLim }))
      let tamperMode :=
        !checkAddMulSideTable P (all.set! 0 (fi, { d with isAddMul := !d.isAddMul }))
      badAt0 && badAtEnd && badHdr && badBody && badClob && badZero && badLive &&
        tamperIdx && tamperHdr && tamperSlot && tamperMode

#guard
  match compileFused bignumFiOptMod, compileFused (fiPrepassNoInl bignumFiMod) with
  | some pOpt, some pNoInl =>
    checkBnMulSideTable pOpt && checkBnMulNegative pOpt && checkBnMulSideTable pNoInl
  | _, _ => false

/-! ## 4. Live BigNum `bn_mul` Parity, Guard Rejections & Trap Parity -/

private def checkAllBnMulLoops (P : Prog) : Bool :=
  let all := recognizeProgAddMul P
  let maxU : UInt64 := 0xffffffffffffffff
  let b10 : List UInt64 :=
    [maxU, 1, maxU, 0x0123456789abcdef, maxU, 0xfedcba9876543210, 7, maxU, 0x1111222233334444, 9]
  let o10 : List UInt64 :=
    [0x55aa55aa55aa55aa, maxU, 1, maxU, 0x0f0f0f0f0f0f0f0f, maxU, 2, 3, maxU, 0x8000000000000001]
  all.all fun (fi, d) =>
    match P.fns[fi]? with
    | none => false
    | some fn =>
      let okMain :=
        if d.unroll4 then
          checkAddMulCase P fn d 0 4 0 maxU (if d.hasZeroInit then 77 else 0) b10 o10 &&
          checkAddMulCase P fn d 0 8 0x8000000000000003 0xfedcba9876543211
            (if d.hasZeroInit then 99 else 0) b10 o10 &&
          checkAddMulCase P fn d 1 5 0xdeadbeefcafebabe maxU
            (if d.hasZeroInit then 11 else 0) b10 o10
        else
          checkAddMulCase P fn d 0 1 0 maxU (if d.hasZeroInit then 55 else 0) b10 o10 &&
          checkAddMulCase P fn d 0 5 0x123456789abcdef0 maxU
            (if d.hasZeroInit then 66 else 0) b10 o10 &&
          checkAddMulCase P fn d 2 6 0xffffffffffffffff 0x7fffffffffffffff
            (if d.hasZeroInit then 88 else 0) b10 o10
      -- Guard rejections: empty/inverted range `idx >= lim`, unaligned `unroll4` count,
      -- non-zero `sZero` when `!hasZeroInit`, and out-of-bounds buffer trap parity.
      let pB : UInt64 := 64
      let pO : UInt64 := 256
      let memOk := writeLimbsBA (writeLimbsBA (ByteArray.mk (Array.replicate 512 0)) pB.toNat b10)
        pO.toNat o10
      let hiEqLim := frameToHi (mkAddMulFrame fn.numSlots.toNat d 4 4 pB pO 7 0 0)
      let okEmpty :=
        if h : hiEqLim.size < USize.size then
          (execAddMulHi d hiEqLim memOk h).isNone &&
          (execAddMulFrame d (mkAddMulFrame fn.numSlots.toNat d 4 4 pB pO 7 0 0)
            (baToMem64 memOk)).isNone
        else false
      let okMisalign :=
        if !d.unroll4 then true
        else
          let fMis := mkAddMulFrame fn.numSlots.toNat d 0 5 pB pO 7 0 0
          let hiMis := frameToHi fMis
          if h : hiMis.size < USize.size then
            (execAddMulHi d hiMis memOk h).isNone &&
            (execAddMulFrame d fMis (baToMem64 memOk)).isNone
          else false
      let okBadZero :=
        if d.hasZeroInit then true
        else
          let fZ := mkAddMulFrame fn.numSlots.toNat d 0 4 pB pO 7 0 1
          let hiZ := frameToHi fZ
          if h : hiZ.size < USize.size then
            (execAddMulHi d hiZ memOk h).isNone &&
            (execAddMulFrame d fZ (baToMem64 memOk)).isNone
          else false
      let smallMem := ByteArray.mk (Array.replicate 24 0)
      let fTrap := mkAddMulFrame fn.numSlots.toNat d 0 4 0 128 9 0 0
      let hiTrap := frameToHi fTrap
      let sTrap : AVM.State := {
        pc := fn.entry.toNat + d.headerOff
        frame := fTrap
        retCount := fn.retCount.toNat
        mem := baToMem64 smallMem
        stk := []
      }
      let okTrap :=
        if h : hiTrap.size < USize.size then
          if hm : smallMem.size < USize.size then
            (execAddMulHi d hiTrap smallMem h).isNone &&
            (execAddMulHiWithMem d hiTrap smallMem h hm).isNone &&
            (execAddMulFrame d fTrap sTrap.mem).isNone &&
            (execAddMulAVM d fn.entry.toNat sTrap).isNone &&
            stepAVMTraps P (fn.entry.toNat + d.exitOff) 256 sTrap
          else false
        else false
      okMain && okEmpty && okMisalign && okBadZero && okTrap

#guard
  match compileFused bignumFiOptMod with
  | none => false
  | some P => checkAllBnMulLoops P

/-! ## 5. Synthetic Minimal `mul_1` / `addmul_1` (`AVM.run` Completion) Unit Tests -/

private def mkSynAddMul1Fn (isAddMul : Bool) : Prog :=
  -- Slots: 0=idx, 1=lim, 2=bPtr, 3=oPtr, 4=mul, 5=carry, 6=sZero,
  --        7=tmp, 8=bAddr, 9=bv, 10=lo, 11=hi, 12=loA, 13=cA, 14=dstAddr,
  --        15=ov, 16=sum, 17=cB, 18=tFold, 19=deadC1, 20=deadC2
  let body : Array Instr :=
    if isAddMul then
      #[
        .movI 6 0,
        .shlI 7 0 3 0xffffffffffffffff,
        .addM 8 2 7 0xffffffffffffffff,
        .ld8 9 8 0xffffffffffffffff,
        .umulw 10 11 9 4 64 0xffffffffffffffff,
        .addc 12 13 10 5 6 64 0xffffffffffffffff,
        .addM 14 3 7 0xffffffffffffffff,
        .ld8 15 14 0xffffffffffffffff,
        .addc 16 17 12 15 6 64 0xffffffffffffffff,
        .st8 16 14,
        .addc 18 19 11 6 13 64 0xffffffffffffffff,
        .addc 5 20 18 6 17 64 0xffffffffffffffff,
        .incjlt 0 1 1,
        .ret 5
      ]
    else
      #[
        .movI 6 0,
        .shlI 7 0 3 0xffffffffffffffff,
        .addM 8 2 7 0xffffffffffffffff,
        .ld8 9 8 0xffffffffffffffff,
        .umulw 10 11 9 4 64 0xffffffffffffffff,
        .addc 12 13 10 5 6 64 0xffffffffffffffff,
        .addM 14 3 7 0xffffffffffffffff,
        .st8 12 14,
        .addc 5 19 11 6 13 64 0xffffffffffffffff,
        .incjlt 0 1 1,
        .ret 5
      ]
  let fn : FnInfo := {
    entry := 0
    codeLen := UInt32.ofNat body.size
    arity := 6
    retCount := 1
    numSlots := 21
  }
  { code := body, fns := #[fn], fnNames := #[if isAddMul then "syn_addmul1" else "syn_mul1"] }

#guard
  let maxU : UInt64 := 0xffffffffffffffff
  let b4 : List UInt64 := [maxU, maxU, 0x0123456789abcdef, maxU]
  let o4 : List UInt64 := [1, maxU, 0xfedcba9876543210, maxU]
  ([false, true] : List Bool).all fun isAM =>
    let P := mkSynAddMul1Fn isAM
    let fn := P.fns[0]!
    let all := recognizeProgAddMul P
    match all[0]? with
    | none => false
    | some (0, d) =>
      let sl := extractSlice P.code fn
      let liveIn := computeLiveHints P.fns fn sl
      let okRec :=
        all.size == 1 && d.isAddMul == isAM && !d.unroll4 && !d.hasZeroInit &&
        checkAddMulSideTable P all && checkAddMulAt P.fns fn sl liveIn 1 == some d
      let okLoop := checkAddMulCase P fn d 0 4 0x77 maxU 0 b4 o4
      -- Also verify end-to-end `AVM.run` returns the exact final carry from `execAddMulHi`.
      let pB : UInt64 := 64
      let pO : UInt64 := 256
      let mem := writeLimbsBA (writeLimbsBA (ByteArray.mk (Array.replicate 512 0)) pB.toNat b4)
        pO.toNat o4
      let f0 := mkAddMulFrame fn.numSlots.toNat d 0 4 pB pO maxU 0x77 999
      let hiLoop := frameToHi (mkAddMulFrame fn.numSlots.toNat d 0 4 pB pO maxU 0x77 0)
      let s0 : AVM.State := {
        pc := 0, frame := f0, retCount := 1, mem := baToMem64 mem, stk := []
      }
      let (_, expCarry) := refAddMul isAM 0 4 maxU 0x77 b4 o4
      let okRun :=
        match AVM.run P 500 s0 with
        | .done [retVal] mEnd =>
          if h : hiLoop.size < USize.size then
            match execAddMulHi d hiLoop mem h with
            | some (hiOut, memOut) =>
              retVal == expCarry &&
              readU64LEBA hiOut (d.sCarry.toNat * 8) == expCarry &&
              mem64MatchesBA mEnd memOut
            | none => false
          else false
        | _ => false
      okRec && okLoop && okRun
    | _ => false

end LeanQbeTest.T.FastInterpAddMulKernelTest
