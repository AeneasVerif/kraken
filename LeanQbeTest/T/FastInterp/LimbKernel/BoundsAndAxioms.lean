/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.Compile
import LeanQbe.T.FastInterp.SlotAlloc
import LeanQbe.T.FastInterp.Fuse
import LeanQbe.T.FastInterp.FuseLiveLemmas
import LeanQbe.T.FastInterp.LimbKernel
import LeanQbe.T.FastInterp.LimbKernelBodyLemmas
import LeanQbe.T.FastInterp.LimbKernelLoopLemmas
import LeanQbe.T.FastInterp.LimbKernelLemmas
import LeanQbe.T.Examples.FastInterp.BigNumFiPrepass
import LeanQbeTest.T.FastInterp.LimbKernel.Harness
meta import LeanQbe.T.FastInterp.Compile
meta import LeanQbe.T.FastInterp.SlotAlloc
meta import LeanQbe.T.FastInterp.Fuse
meta import LeanQbe.T.FastInterp.LimbKernel
meta import LeanQbe.T.Examples.FastInterp.BigNumFiPrepass
meta import LeanQbeTest.T.FastInterp.LimbKernel.Harness

/-!
# FastInterp LimbKernel Bounds Trap Parity & Axiom Audit (`LimbKernel.BoundsAndAxioms`)

Sharded from `FastInterpLimbKernelTest` (Sections 5 & 6): bounds check & out-of-bounds trap
parity, opaque theorem instantiation `k`, and `#print axioms` audit (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterp.LimbKernel.BoundsAndAxioms

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.FastInterp
open LeanQbeTest.T.FastInterp.LimbKernel

/-! ## 1. Bounds Check & Out-of-Bounds Trap Parity -/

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

/-! ## 2. Opaque Instantiation & Kernel Axiom Audit (`<= std3`) -/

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

end LeanQbeTest.T.FastInterp.LimbKernel.BoundsAndAxioms

namespace Ax
open LeanQbe.T LeanQbe.T.FastInterp LeanQbeTest.T.FastInterp.LimbKernel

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
info: '_private.LeanQbeTest.T.FastInterp.LimbKernel.BoundsAndAxioms.0.Ax.k'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms k

end Ax
