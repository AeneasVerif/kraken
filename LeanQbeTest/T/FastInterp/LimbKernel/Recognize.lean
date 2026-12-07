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
# FastInterp LimbKernel Recognition & Negative Validator Tests (`LimbKernel.Recognize`)

Sharded from `FastInterpLimbKernelTest` (Sections 2 & 3): pattern recognition across `compile`,
`slotAlloc`, and `fuse` on `bignumFiOptMod`/`bignumFiMod`, plus negative `checkLimbKernelAt` tests.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterp.LimbKernel.Recognize

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.FastInterp
open LeanQbeTest.T.FastInterp.LimbKernel

/-! ## 1. BigNum Pattern Recognition Across `compile`, `slotAlloc`, and `fuse` -/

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

/-! ## 2. Negative Validator Checks (`checkLimbKernelAt`) -/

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

end LeanQbeTest.T.FastInterp.LimbKernel.Recognize
