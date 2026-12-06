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
import LeanQbe.T.FastInterp.Mem
import LeanQbe.T.FastInterp.MemLemmas
import LeanQbe.T.FastInterp.FuseLiveLemmas
import LeanQbe.T.FastInterp.LimbKernel
import LeanQbe.T.FastInterp.LimbKernelBodyLemmas
import LeanQbe.T.FastInterp.LimbKernelLoopLemmas
import LeanQbe.T.FastInterp.LimbKernelLemmas
import LeanQbe.T.Examples.FastInterp.BigNumFiPrepass
meta import LeanQbe.T.FastInterp.Instr
meta import LeanQbe.T.FastInterp.Descr
meta import LeanQbe.T.FastInterp.Compile
meta import LeanQbe.T.FastInterp.SlotAlloc
meta import LeanQbe.T.FastInterp.Fuse
meta import LeanQbe.T.FastInterp.Mem
meta import LeanQbe.T.FastInterp.MemLemmas
meta import LeanQbe.T.FastInterp.LimbKernel
meta import LeanQbe.T.FastInterp.LimbKernelBodyLemmas
meta import LeanQbe.T.FastInterp.LimbKernelLoopLemmas
meta import LeanQbe.T.FastInterp.LimbKernelLemmas
meta import LeanQbe.T.Examples.FastInterp.BigNumFiPrepass

/-!
# FastInterp Counted Carry-Chain Limb Kernel Tests (`FastInterpLimbKernelTest`)

Tests and audits `LeanQbe.T.FastInterp.LimbKernel*` (`<= std3`, zero unproved axioms):
1. Pattern recognition (`recognizeProgLimbKernels` / `recognizeFnLimbKernels`) on real
   compiled `BigNum` (`bignumFiOptMod` and `bignumFiMod`) across `compile`, `slotAlloc`, and
   `fuse`, finding all 5 counted carry/borrow loops (`bn_add`, `bn_add_one`, `bn_sub`,
   `bn_sub_one`, `bn_divmod`).
2. Negative validator checks confirming `checkLimbKernelAt` rejects non-headers, corrupted
   branches/bodies, and self-clobbering descriptors.
3. Differential parity (`AVM.step` == `execLimbKernelAVM` == `execLimbKernelFrame` ==
   `runLimbKernelRaw` == pure mathematical carry-chain reference) on real compiled BigNum
   kernels across `n = 0`, `na < nb`, `na > nb`, `pOut == pA` aliasing, full carry/borrow
   cascades, nonzero carry-in, and out-of-bounds traps (`checkLimbBounds`).
4. `#guard_msgs (whitespace := lax) in #print axioms` audit (`<= std3`) on all exported
   `LimbKernel*Lemmas` theorems.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterpLimbKernelTest

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.FastInterp

/-! ## 1. Helpers for `ByteArray`, `Mem 64`, `AVM.step`, and Reference Semantics -/

private def pushU64LE (ba : ByteArray) (v : UInt64) : ByteArray := Id.run do
  let mut out := ba
  for j in [:8] do
    out := out.push (UInt8.ofNat ((v >>> UInt64.ofNat (8 * j)).toNat % 256))
  return out

private def writeLimbsBA (ba : ByteArray) (baseOff : Nat) (xs : List UInt64) : ByteArray :=
  Id.run do
    let mut out := ba
    let mut idx := 0
    for v in xs do
      let addr := baseOff + idx * 8
      for j in [:8] do
        let byte := UInt8.ofNat ((v >>> UInt64.ofNat (8 * j)).toNat % 256)
        out := out.set! (addr + j) byte
      idx := idx + 1
    return out

private def readU64LEBA (ba : ByteArray) (addr : Nat) : UInt64 := Id.run do
  let mut acc : UInt64 := 0
  for j in [:8] do
    let b : UInt64 := UInt64.ofNat (ba.get! (addr + j)).toNat
    acc := acc ||| (b <<< UInt64.ofNat (8 * j))
  return acc

private def readLimbsBA (ba : ByteArray) (base : UInt64) (n : Nat) : List UInt64 :=
  (List.range n).map fun k => readU64LEBA ba (base.toNat + k * 8)

private def baToMem64 (ba : ByteArray) : Mem 64 := Id.run do
  let mut m : Mem 64 := ∅
  for addr in [:ba.size] do
    m := m.insert (BitVec.ofNat 64 addr) (ba.get! addr)
  return m

private def readLimbsMem64 (m : Mem 64) (base : UInt64) (n : Nat) : Option (List UInt64) :=
  (List.range n).mapM fun k =>
    AVM.memLoad m 8 false (limbAddr base (UInt64.ofNat k)) 0xffffffffffffffff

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

private def refCarryChain (op : CarryOp) (kA kB : LimbSrcKind) (i lim : Nat) (c : UInt64)
    (a b initOut : List UInt64) : List UInt64 × UInt64 := Id.run do
  let mut out := initOut.toArray
  let mut carry := c
  for k in [i:lim] do
    let av := match kA with
      | .zero => 0
      | _ => a.getD k 0
    let bv := match kB with
      | .zero => 0
      | _ => b.getD k 0
    let (sum, cout) := stepCarry op av bv carry
    if k < out.size then
      out := out.set! k sum
    carry := cout
  return (out.toList, carry)

private def setFrameSlot (f : List UInt64) (s : Slot) (v : UInt64) : List UInt64 :=
  f.set s.toNat v

private def mkKernelFrame (numSlots : Nat) (desc : LimbKernelDesc)
    (i lim c pA na pB nb pOut : UInt64) : List UInt64 := Id.run do
  let mut f := List.replicate numSlots 0
  f := setFrameSlot f desc.sOut pOut
  f := setFrameSlot f desc.sIdx i
  f := setFrameSlot f desc.sLim lim
  f := setFrameSlot f desc.sCarry c
  match desc.srcA with
  | .zero => pure ()
  | .uncond pa => f := setFrameSlot f pa pA
  | .cond pa la =>
    f := setFrameSlot f pa pA
    f := setFrameSlot f la na
  match desc.srcB with
  | .zero => pure ()
  | .uncond pb => f := setFrameSlot f pb pB
  | .cond pb lb =>
    f := setFrameSlot f pb pB
    f := setFrameSlot f lb nb
  return f

private def findFnKernel (P : Prog) (name : String) : Option (FnInfo × LimbKernelDesc) :=
  match P.findFn name with
  | none => none
  | some fi =>
    match P.fns[fi]? with
    | none => none
    | some fn =>
      match (recognizeFnLimbKernels P fn)[0]? with
      | none => none
      | some d => some (fn, d)

/-! ## 2. BigNum Pattern Recognition Across `compile`, `slotAlloc`, and `fuse` -/

private def expectedShapes : List (String × CarryOp × LimbSrcKind × LimbSrcKind) :=
  [ ("bn_add", .add, .cond, .cond)
  , ("bn_add_one", .add, .uncond, .zero)
  , ("bn_sub", .sub, .uncond, .cond)
  , ("bn_sub_one", .sub, .uncond, .zero)
  , ("bn_divmod", .sub, .uncond, .uncond)
  ]

private def checkAllFiveKernels (P : Prog) : Bool :=
  let all := recognizeProgLimbKernels P
  all.size == 5 &&
  expectedShapes.all fun (nm, op, kA, kB) =>
    match findFnKernel P nm with
    | none => false
    | some (fn, d) =>
      d.op == op && d.srcA.kind == kA && d.srcB.kind == kB &&
      let sl := extractSlice P.code fn
      let liveIn := computeLiveHints P.fns fn sl
      checkLimbKernelAt P.fns fn sl liveIn d.headerOff == some d

#guard
  match FastInterp.compile bignumFiOptMod with
  | .error _ => false
  | .ok pOpt =>
    let pOptSA := FastInterp.slotAlloc pOpt
    let pOptF := FastInterp.fuse pOptSA
    checkAllFiveKernels pOpt &&
      checkAllFiveKernels pOptSA &&
      checkAllFiveKernels pOptF

#guard
  match FastInterp.compile bignumFiMod with
  | .error _ => false
  | .ok pBase =>
    let pBaseSA := FastInterp.slotAlloc pBase
    let pBaseF := FastInterp.fuse pBaseSA
    checkAllFiveKernels pBase &&
      checkAllFiveKernels pBaseSA &&
      checkAllFiveKernels pBaseF

/-! ## 3. Negative Validator Checks (`checkLimbKernelAt`) -/

private def negCheckFused (P : Prog) : Bool :=
  match findFnKernel P "bn_add" with
  | none => false
  | some (fn, d) =>
    let sl := extractSlice P.code fn
    let liveIn := computeLiveHints P.fns fn sl
    let latchOff := if d.isRotated then d.exitOff - 1 else d.headerOff
    let slBadHdr := sl.set! d.headerOff (.mov 0 0)
    let slSelfCmp := sl.set! latchOff
      (.jult d.sIdx d.sIdx (UInt32.ofNat (fn.entry.toNat + d.bodyOff)))
    let slBadBody := sl.set! d.bodyOff .trap
    let slClobberIdx := sl.set! d.bodyOff (.addM d.sIdx d.sIdx d.sLim fullMask64)
    let slBadLatch := sl.set! latchOff (.mov 0 0)
    let fnZeroSlots : FnInfo := { fn with numSlots := 0 }
    let bad0 := (checkLimbKernelAt P.fns fn sl liveIn (d.headerOff + 1)).isNone
    let bad1 := (checkLimbKernelAt P.fns fn sl liveIn sl.size).isNone
    let bad2 := (checkLimbKernelAt P.fns fn slBadHdr liveIn d.headerOff).isNone
    let bad3 := (checkLimbKernelAt P.fns fn slSelfCmp liveIn d.headerOff).isNone
    let bad4 := (checkLimbKernelAt P.fns fn slBadBody liveIn d.headerOff).isNone
    let bad5 := (checkLimbKernelAt P.fns fn slClobberIdx liveIn d.headerOff).isNone
    let bad6 := (checkLimbKernelAt P.fns fnZeroSlots sl liveIn d.headerOff).isNone
    let bad7 := (checkLimbKernelAt P.fns fn sl liveIn.pop d.headerOff).isNone
    let bad8 := (checkLimbKernelAt P.fns fn slBadLatch liveIn d.headerOff).isNone
    bad0 && bad1 && bad2 && bad3 && bad4 && bad5 && bad6 && bad7 && bad8

private def negCheckUnfused (P : Prog) : Bool :=
  match findFnKernel P "bn_add" with
  | none => false
  | some (fn, d) =>
    let sl := extractSlice P.code fn
    let liveIn := computeLiveHints P.fns fn sl
    let latchJnzOff := if d.isRotated then d.exitOff - 1 else d.headerOff + 1
    let slBadJnz := sl.set! latchJnzOff (.mov 0 0)
    (checkLimbKernelAt P.fns fn slBadJnz liveIn d.headerOff).isNone

#guard
  match FastInterp.compile bignumFiOptMod, FastInterp.compile bignumFiMod with
  | .ok pOpt, .ok pBase =>
    let pOptSA := FastInterp.slotAlloc pOpt
    let pOptF := FastInterp.fuse pOptSA
    let pBaseSA := FastInterp.slotAlloc pBase
    let pBaseF := FastInterp.fuse pBaseSA
    negCheckFused pOptF && negCheckUnfused pOptSA &&
      negCheckFused pBaseF && negCheckUnfused pBaseSA
  | _, _ => false

/-! ## 4. Differential Parity Across Compiled BigNum Kernels & Edge Cases -/

private def frameAgreeBool (ns : Nat) (row : Array Bool) (f1 f2 : List UInt64) : Bool :=
  f1.length == ns && f2.length == ns && row.size == ns &&
    (List.range ns).all fun v => !row.getD v false || f1.getD v 0 == f2.getD v 0

private def runDifferentialCase (P : Prog) (fnName : String)
    (i0 lim : Nat) (c0 : UInt64)
    (aLimbs bLimbs guardOut : List UInt64) (aliasOutA : Bool) : Bool :=
  match findFnKernel P fnName with
  | none => false
  | some (fn, d) =>
    let sl := extractSlice P.code fn
    let liveIn := computeLiveHints P.fns fn sl
    let liveExit := liveIn.getD d.exitOff #[]
    let memInit := ByteArray.mk (Array.replicate 512 0)
    let pA : UInt64 := 64
    let pB : UInt64 := 192
    let pOut : UInt64 := if aliasOutA then pA else 320
    let mem1 := writeLimbsBA memInit pA.toNat aLimbs
    let mem2 := writeLimbsBA mem1 pB.toNat bLimbs
    let mem3 := if aliasOutA then mem2 else writeLimbsBA mem2 pOut.toNat guardOut
    let na := UInt64.ofNat aLimbs.length
    let nb := UInt64.ofNat bLimbs.length
    let iU := UInt64.ofNat i0
    let limU := UInt64.ofNat lim
    let f0 := mkKernelFrame fn.numSlots.toNat d iU limU c0 pA na pB nb pOut
    let s0 : AVM.State := {
      pc := fn.entry.toNat + d.headerOff
      frame := f0
      retCount := fn.retCount.toNat
      mem := baToMem64 mem3
      stk := []
    }
    let exitPC := fn.entry.toNat + d.exitOff
    let rotLim := if d.isRotated then max (i0 + 1) lim else lim
    let fuel := 64 * (rotLim + 2)
    let kA := d.srcA.kind
    let kB := d.srcB.kind
    let initOut := if aliasOutA then aLimbs else guardOut
    let (expLimbs, expCarry) :=
      refCarryChain d.op kA kB i0 rotLim c0 aLimbs bLimbs initOut
    let totalOut := initOut.length
    let rawRes :=
      if d.isRotated then
        runLimbKernelRot d.op kA kB iU limU c0 pA na pB nb pOut mem3
      else
        runLimbKernelRaw d.op kA kB iU limU c0 pA na pB nb pOut mem3
    let boundsOk :=
      if d.isRotated then
        checkLimbBoundsRot kA kB iU limU pA na pB nb pOut mem3
      else
        checkLimbBounds kA kB iU limU pA na pB nb pOut mem3
    match stepAVMUntil P exitPC fuel s0, execLimbKernelAVM d fn.entry.toNat s0,
          execLimbKernelFrame d f0 mem3, rawRes with
    | some sA, some sK, some (fRaw, memRaw), some (iRaw, cRaw, memRaw2) =>
      let expIdx :=
        if d.isRotated then (if i0 + 1 < lim then limU else UInt64.ofNat (i0 + 1))
        else (if i0 < lim then limU else iU)
      let outA := readLimbsMem64 sA.mem pOut totalOut
      let outK := readLimbsMem64 sK.mem pOut totalOut
      let outRaw := readLimbsBA memRaw pOut totalOut
      let okState :=
        sA.pc == exitPC && sK.pc == exitPC &&
        frameAgreeBool fn.numSlots.toNat liveExit sK.frame sA.frame &&
        sK.frame == fRaw &&
        sA.stk.length == sK.stk.length && sA.retCount == sK.retCount &&
        AVM.frameGet sK.frame d.sIdx == expIdx && iRaw == expIdx &&
        AVM.frameGet sK.frame d.sCarry == expCarry && cRaw == expCarry &&
        AVM.frameGet sA.frame d.sIdx == expIdx &&
        AVM.frameGet sA.frame d.sCarry == expCarry
      let okMem :=
        outA == some expLimbs && outK == some expLimbs &&
        outRaw == expLimbs && memRaw == memRaw2 && boundsOk
      okState && okMem
    | _, _, _, _ => false

private def runSuite (P : Prog) : Bool :=
  let maxU : UInt64 := 0xffffffffffffffff
  let a4 : List UInt64 := [maxU, maxU, maxU, 1]
  let b4 : List UInt64 := [1, 0, 0, 0]
  let z6 : List UInt64 := [0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff]
  let aShort : List UInt64 := [0x1111, maxU]
  let bLong : List UInt64 := [1, 0, 0x2222, 0x3333, 0x4444]
  let aZero : List UInt64 := [0, 0, 0, 1]
  -- 1. Full carry cascade across bn_add (equal length)
  let t1 := runDifferentialCase P "bn_add" 0 4 0 a4 b4 z6 false
  -- 2. Boundary i0 == lim & i0 > lim (do-while 1 iter when rotated, 0 iter when unrotated)
  let t2 := runDifferentialCase P "bn_add" 4 4 1 a4 b4 z6 false
  let t3 := runDifferentialCase P "bn_sub" 5 3 1 a4 b4 z6 false
  -- 3. na < nb & na > nb on bn_add (cond, cond) and bn_sub (uncond, cond)
  let t4 := runDifferentialCase P "bn_add" 0 5 0 aShort bLong z6 false
  let t5 := runDifferentialCase P "bn_sub" 0 5 0 bLong aShort z6 false
  -- 4. pOut == pA in-place aliasing on bn_add, bn_add_one, bn_sub_one
  let t6 := runDifferentialCase P "bn_add" 0 4 0 a4 b4 z6 true
  let t7 := runDifferentialCase P "bn_add_one" 0 4 1 a4 b4 z6 true
  let t8 := runDifferentialCase P "bn_sub_one" 0 4 1 aZero b4 z6 true
  -- 5. Non-zero starting offset i0 = 1 and bn_divmod in-place sub loop with c0 = 1
  let t9 := runDifferentialCase P "bn_divmod" 1 4 1 a4 b4 z6 true
  -- 6. Full borrow cascade across bn_sub (a = 2^192, b = 1)
  let t10 := runDifferentialCase P "bn_sub" 0 4 0 aZero b4 z6 false
  -- 7. Single-iteration case (i0 = 0, lim = 1)
  let t11 := runDifferentialCase P "bn_add" 0 1 1 a4 b4 z6 false
  t1 && t2 && t3 && t4 && t5 && t6 && t7 && t8 && t9 && t10 && t11

#guard
  match FastInterp.compile bignumFiOptMod, FastInterp.compile bignumFiMod with
  | .ok pOpt, .ok pBase =>
    let pOptF := FastInterp.fuse (FastInterp.slotAlloc pOpt)
    let pBaseF := FastInterp.fuse (FastInterp.slotAlloc pBase)
    runSuite pOptF && runSuite pBaseF
  | _, _ => false

/-! ## 5. Bounds Check & Out-of-Bounds Trap Parity -/

#guard
  match FastInterp.compile bignumFiOptMod, FastInterp.compile bignumFiMod with
  | .ok pOpt, .ok pBase =>
    let pOptF := FastInterp.fuse (FastInterp.slotAlloc pOpt)
    let pBaseF := FastInterp.fuse (FastInterp.slotAlloc pBase)
    let smallMem := ByteArray.mk (Array.replicate 24 0)
    let pA : UInt64 := 0
    let pB : UInt64 := 0
    let pOut : UInt64 := 0
    let checkRot :=
      match findFnKernel pOptF "bn_add" with
      | none => false
      | some (fn, d) =>
        let f0 := mkKernelFrame fn.numSlots.toNat d 0 4 0 pA 4 pB 4 pOut
        let s0 : AVM.State := {
          pc := fn.entry.toNat + d.headerOff, frame := f0
          retCount := fn.retCount.toNat, mem := baToMem64 smallMem, stk := []
        }
        let fEmpty := mkKernelFrame fn.numSlots.toNat d 4 4 1 pA 4 pB 4 pOut
        let sEmpty : AVM.State := {
          pc := fn.entry.toNat + d.headerOff, frame := fEmpty
          retCount := fn.retCount.toNat, mem := ∅, stk := []
        }
        let exitPC := fn.entry.toNat + d.exitOff
        let okTrap :=
          d.isRotated &&
          !checkLimbBoundsRot d.srcA.kind d.srcB.kind 0 4 pA 4 pB 4 pOut smallMem &&
          (runLimbKernelRot d.op d.srcA.kind d.srcB.kind 0 4 0 pA 4 pB 4 pOut smallMem).isNone &&
          (execLimbKernelFrame d f0 smallMem).isNone &&
          (execLimbKernelAVM d fn.entry.toNat s0).isNone &&
          stepAVMTraps pOptF exitPC 100 s0
        -- Rotated do-while executes limb 4 even when i == lim, so empty memory must trap.
        let okRotEmptyTrap :=
          !checkLimbBoundsRot d.srcA.kind d.srcB.kind 4 4 pA 4 pB 4 pOut ByteArray.empty &&
          (runLimbKernelRot d.op d.srcA.kind d.srcB.kind 4 4 1 pA 4 pB 4 pOut
            ByteArray.empty).isNone &&
          (execLimbKernelFrame d fEmpty ByteArray.empty).isNone &&
          (execLimbKernelAVM d fn.entry.toNat sEmpty).isNone &&
          stepAVMTraps pOptF exitPC 100 sEmpty
        okTrap && okRotEmptyTrap
    let checkUnrot :=
      match findFnKernel pBaseF "bn_add" with
      | none => false
      | some (fn, d) =>
        let f0 := mkKernelFrame fn.numSlots.toNat d 0 4 0 pA 4 pB 4 pOut
        let s0 : AVM.State := {
          pc := fn.entry.toNat + d.headerOff, frame := f0
          retCount := fn.retCount.toNat, mem := baToMem64 smallMem, stk := []
        }
        let exitPC := fn.entry.toNat + d.exitOff
        let okTrap :=
          !d.isRotated &&
          !checkLimbBounds d.srcA.kind d.srcB.kind 0 4 pA 4 pB 4 pOut smallMem &&
          (runLimbKernelRaw d.op d.srcA.kind d.srcB.kind 0 4 0 pA 4 pB 4 pOut smallMem).isNone &&
          (execLimbKernelFrame d f0 smallMem).isNone &&
          (execLimbKernelAVM d fn.entry.toNat s0).isNone &&
          stepAVMTraps pBaseF exitPC 100 s0
        -- Unrotated top-tested loop with i >= lim performs 0 stores and succeeds on empty mem.
        let okEmpty :=
          checkLimbBounds d.srcA.kind d.srcB.kind 4 4 pA 4 pB 4 pOut ByteArray.empty &&
          (runLimbKernelRaw d.op d.srcA.kind d.srcB.kind 4 4 1 pA 4 pB 4 pOut
            ByteArray.empty).isSome &&
          (execLimbKernelFrame d (mkKernelFrame fn.numSlots.toNat d 4 4 1 pA 4 pB 4 pOut)
            ByteArray.empty).isSome
        okTrap && okEmpty
    checkRot && checkUnrot
  | _, _ => false

/-! ## 6. Opaque Instantiation & Kernel Axiom Audit (`<= std3`) -/

private theorem k
    {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {hdr : Nat} {desc : LimbKernelDesc} {s sExec : AVM.State}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkLimbKernelAt P.fns fn slice liveIn hdr = some desc)
    (hpc : s.pc = fn.entry.toNat + desc.headerOff)
    (hlen : s.frame.length = fn.numSlots.toNat)
    (hexec : execLimbKernelAVM desc fn.entry.toNat s = some sExec) :
    ∃ k s', 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s') ∧
      s'.pc = sExec.pc ∧ s'.mem = sExec.mem ∧
      s'.stk = sExec.stk ∧ s'.retCount = sExec.retCount ∧
      FrameAgree fn.numSlots.toNat (liveIn.getD desc.exitOff #[]) sExec.frame s'.frame :=
  (checkLimbKernelAt_sound hwf hfn hslice hchk hpc hlen).2 sExec hexec

/--
info: 'LeanQbe.T.FastInterp.stepCarry_eq_evalAddc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms LeanQbe.T.FastInterp.stepCarry_eq_evalAddc
/--
info: 'LeanQbe.T.FastInterp.stepCarry_eq_evalSubb' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms LeanQbe.T.FastInterp.stepCarry_eq_evalSubb
/--
info: 'LeanQbe.T.FastInterp.checkLimbBounds_iff_safe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms LeanQbe.T.FastInterp.checkLimbBounds_iff_safe
/--
info: 'LeanQbe.T.FastInterp.carryLoopCore_refines_mem64' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms LeanQbe.T.FastInterp.carryLoopCore_refines_mem64
/--
info: 'LeanQbe.T.FastInterp.runLimbKernelRaw_refines_execAVM' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.runLimbKernelRaw_refines_execAVM
/--
info: 'LeanQbe.T.FastInterp.runLimbKernelRot_refines_execAVM' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.runLimbKernelRot_refines_execAVM
/--
info: 'LeanQbe.T.FastInterp.evalLoopBody_exec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms LeanQbe.T.FastInterp.evalLoopBody_exec
/--
info: 'LeanQbe.T.FastInterp.stepRotLatch_exec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms LeanQbe.T.FastInterp.stepRotLatch_exec
/--
info: 'LeanQbe.T.FastInterp.checkLimbKernelAt_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms LeanQbe.T.FastInterp.checkLimbKernelAt_sound
/--
info: 'LeanQbe.T.FastInterp.limbKernel_n_iter_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms LeanQbe.T.FastInterp.limbKernel_n_iter_equiv
/--
info: 'LeanQbe.T.FastInterp.limbKernel_concrete_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms LeanQbe.T.FastInterp.limbKernel_concrete_equiv
/--
info: 'LeanQbe.T.FastInterp.limbKernel_rot_concrete_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.limbKernel_rot_concrete_equiv
/--
info: 'LeanQbe.T.FastInterp.limbKernel_frame_concrete_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.limbKernel_frame_concrete_equiv
/--
info: '_private.LeanQbeTest.T.FastInterpLimbKernelTest.0.LeanQbeTest.T.FastInterpLimbKernelTest.k'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms k

end LeanQbeTest.T.FastInterpLimbKernelTest
