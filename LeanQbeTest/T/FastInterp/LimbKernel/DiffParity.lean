/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.Compile
import LeanQbe.T.FastInterp.SlotAlloc
import LeanQbe.T.FastInterp.Fuse
import LeanQbe.T.FastInterp.LimbKernel
import LeanQbe.T.Examples.FastInterp.BigNumFiPrepass
import LeanQbeTest.T.FastInterp.LimbKernel.Harness
meta import LeanQbe.T.FastInterp.Compile
meta import LeanQbe.T.FastInterp.SlotAlloc
meta import LeanQbe.T.FastInterp.Fuse
meta import LeanQbe.T.FastInterp.LimbKernel
meta import LeanQbe.T.Examples.FastInterp.BigNumFiPrepass
meta import LeanQbeTest.T.FastInterp.LimbKernel.Harness

/-!
# FastInterp LimbKernel Differential Parity Tests (`LimbKernel.DiffParity`)

Sharded from `FastInterpLimbKernelTest` (Section 4): differential parity across compiled BigNum
kernels (`AVM.step` == `execLimbKernelAVM` == `execLimbKernelFrame` == `runLimbKernelRaw` ==
reference carry chain) and edge cases.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterp.LimbKernel.DiffParity

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.FastInterp
open LeanQbeTest.T.FastInterp.LimbKernel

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

end LeanQbeTest.T.FastInterp.LimbKernel.DiffParity
