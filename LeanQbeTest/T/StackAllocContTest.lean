/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.IL
import LeanQbe.T.Flat
import LeanQbe.T.FlatInterp
import LeanQbe.T.PrintC
import LeanQbe.T.PrintCpp
import LeanQbe.T.PrintQbe
import LeanQbe.T.FastInterp.Compile
import LeanQbe.T.FastInterp.SlotAlloc
import LeanQbe.T.FastInterp.Fuse
import LeanQbe.T.FastInterp.Pack64
import LeanQbe.T.FastInterp.Pack64VM
import LeanQbeTest.T.Common.StackAllocContCommon
import LeanQbeTest.T.Common.StackAllocContX64
import LeanQbeTest.T.Common.StackAllocContArm64
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.PrintCpp
meta import LeanQbe.T.PrintQbe
meta import LeanQbe.T.FastInterp.Compile
meta import LeanQbe.T.FastInterp.SlotAlloc
meta import LeanQbe.T.FastInterp.Fuse
meta import LeanQbe.T.FastInterp.Pack64
meta import LeanQbe.T.FastInterp.Pack64VM
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.StackAllocContCommon

/-!
# End-to-End SA-1 Continuation-Label `Expr.stackalloc` Verification Suite (`StackAllocContTest`)

M6 private-import leaf test (`rdeps == 0`, `<= std3`, `0` sorry/unsafe/native_decide):
1. Escaping jump from inside `stackalloc` body to an outer `.group` label rejected by
   `TFlat.wfCheck = false`, plus `checkStackAllocOk` boundary rejections (`align ∈ {0, 3, 32}`,
   `size = 2^31`) and acceptances.
2. `saLoopSumFn` (inner `.group` loop mutating two `i64` cells in a `16B @ align 16` stack buffer
   and jumping to `done` with `4 * x + 6`) and `saNestedFn` (nested + sequential `stackalloc`s
   computing `x + 30`), proved via `FrameCalc.HeadRules` (`head_wp_stackalloc`,
   `reclaim_stackalloc_of_framed`).
3. `FlatInterp` (`interpFnStack` + `interpFnStack_sound`) verified soundness and runtime vectors.
4. `FastInterp` clean rejection on `.stackalloc` (`unsupportedConstruct`) plus Pack64VM parity
   on companion pure `saRefFn`.
5. `PrintC` (ISO C99 `TQBE_ALIGNAS(16)` + `goto`), `PrintCpp`, and `PrintQbe` emission checks.
6. Dual-arch closed host-free x86-64 and AArch64 `byteSem` `CodeImage.Spec` and `Returns`
   totality theorems, guarded by `#assert_std3`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.StackAllocContTest

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbeTest.T.Common.StackAllocContCommon
open LeanQbeTest.T.Common.StackAllocContX64
open LeanQbeTest.T.Common.StackAllocContArm64

/-! ## 1. Escaping-Jump Rejection (`wfCheck`) & `checkStackAllocOk` Bounds -/

private def escapingJumpFlat : TFlat [i64] :=
  .group (sig := [[i64]])
    (.cons (ts := [i64]) (.ret (.var 0, ())) .nil)
    (.stackalloc 16 16 [i64]
      (.jump (ts := [i64]) 1 (.var 0, ()))
      (.ret (.var 0, ())))

private def localDoneJumpFlat : TFlat [i64] :=
  .group (sig := [[i64]])
    (.cons (ts := [i64]) (.ret (.var 0, ())) .nil)
    (.stackalloc 16 16 [i64]
      (.jump (ts := [i64]) 0 (.var 0, ()))
      (.ret (.var 0, ())))

theorem escaping_jump_rejected_by_wfCheck :
    escapingJumpFlat.wfCheck [i64] [] = false := rfl

theorem local_done_jump_accepted_by_wfCheck :
    localDoneJumpFlat.wfCheck [i64] [] = true := rfl

theorem stackAllocOk_checks :
    checkStackAllocOk 16 16 = true ∧
    checkStackAllocOk 0 1 = true ∧
    checkStackAllocOk 32 8 = true ∧
    checkStackAllocOk 16 0 = false ∧
    checkStackAllocOk 16 3 = false ∧
    checkStackAllocOk 16 32 = false ∧
    checkStackAllocOk (2 ^ 31) 16 = false := by
  decide

/-! ## 2. `FlatInterp` (`interpFnStack` + `interpFnStack_sound`) -/

theorem flatInterp_saLoopSum_sound (x : BitVec 64) (m : Mem 64) (fuel : Nat) :
    InterpOk (fun r m' => r = (4#64 * x + 6#64, ()) ∧ m' = m) (fun _ _ _ _ => False)
      (interpFnStack saMod fuel saLoopSumFn (x, ()) m) :=
  interpFnStack_sound saMod (Env.ofModule saMod saEnv) (saMod_moduleOk.env_sound rfl)
    saLoopSumFn (x, ()) m _ _ saLoopSum_wf
    (saLoopSum_wp (Env.ofModule saMod saEnv) x m _ _ ⟨rfl, rfl⟩) fuel

theorem flatInterp_saNested_sound (x : BitVec 64) (m : Mem 64) (fuel : Nat) :
    InterpOk (fun r m' => r = (x + 30#64, ()) ∧ m' = m) (fun _ _ _ _ => False)
      (interpFnStack saMod fuel saNestedFn (x, ()) m) :=
  interpFnStack_sound saMod (Env.ofModule saMod saEnv) (saMod_moduleOk.env_sound rfl)
    saNestedFn (x, ()) m _ _ saNested_wf
    (saNested_wp (Env.ofModule saMod saEnv) x m _ _ ⟨rfl, rfl⟩) fuel

private meta def runSaLoopSum (x : BitVec 64) : Option (BitVec 64) :=
  match interpFnStack saMod 200 saLoopSumFn (x, ()) ∅ with
  | .ok (r, ()) _ => some r
  | _ => none

private meta def runSaNested (x : BitVec 64) : Option (BitVec 64) :=
  match interpFnStack saMod 200 saNestedFn (x, ()) ∅ with
  | .ok (r, ()) _ => some r
  | _ => none

/-- info: (some 6#64, some 46#64, some 406#64, some 30#64, some 42#64) -/
#guard_msgs in
#eval (runSaLoopSum 0#64, runSaLoopSum 10#64, runSaLoopSum 100#64,
       runSaNested 0#64, runSaNested 12#64)

/-! ## 3. `FastInterp` Rejection & Pack64VM Parity on Companion Pure Reference -/

private meta def saRefFn : Fn where
  name := "sa_ref"
  as := [i64]
  rs := [i64]
  body _ _ := fun (x, ()) =>
    .let_ ⟨.mul i64, (.var x, .imm 4#64, ())⟩ fun (x4, ()) =>
    .let_ ⟨.add i64, (.var x4, .imm 6#64, ())⟩ fun (r, ()) =>
    .ret (.var r, ())

private meta def saRefMod : Module := ⟨[saRefFn], [], [], []⟩

theorem fastInterp_rejects_stackalloc :
    (match FastInterp.compile saMod with
     | .error (.unsupportedConstruct "sa_loop_sum" "unsupported stackalloc") => true
     | _ => false) = true := by
  decide

private meta def runFastInterpRef (x : BitVec 64) : Option (BitVec 64) :=
  match FastInterp.compile saRefMod with
  | .ok prog =>
    let progS := FastInterp.slotAlloc prog
    let progF := FastInterp.fuse progS
    match FastInterp.AVM.run progF 200
        (FastInterp.AVM.init progF "sa_ref" [UInt64.ofBitVec x] ∅) with
    | .done rets _ => (rets[0]?).map (·.toBitVec)
    | _ => none
  | .error _ => none

/-- info: true -/
#guard_msgs in
#eval (runFastInterpRef 0#64 == runSaLoopSum 0#64) &&
      (runFastInterpRef 10#64 == runSaLoopSum 10#64) &&
      (runFastInterpRef 100#64 == runSaLoopSum 100#64)

/-! ## 4. `PrintC` (C99), `PrintCpp`, & `PrintQbe` Emission Checks -/

private meta def hasSub (s sub : String) : Bool := (s.splitOn sub).length > 1

private meta def checkPrintersStackAlloc : Bool :=
  let cOk := match PrintC.ppTModule saMod with
    | .ok cSrc =>
      hasSub cSrc "TQBE_ALIGNED(16)" &&
      hasSub cSrc "uint8_t" &&
      hasSub cSrc "sa_loop_sum" &&
      hasSub cSrc "sa_nested" &&
      hasSub cSrc "goto "
    | .error _ => false
  let cppOk := match PrintCpp.ppTModule saMod with
    | .ok cppSrc =>
      hasSub cppSrc "alignas(16)" &&
      hasSub cppSrc "sa_loop_sum"
    | .error _ => false
  let qbeOk := match PrintQbe.module saMod with
    | .ok qbeSrc =>
      hasSub qbeSrc "alloc16 16" &&
      hasSub qbeSrc "alloc8 8"
    | .error _ => false
  cOk && cppOk && qbeOk

/-- info: true -/
#guard_msgs in
#eval checkPrintersStackAlloc

/-! ## 5. Dual-Arch x86-64 & AArch64 Closed `byteSem` Summary Theorem -/

theorem dual_arch_sa_byteSem_total :
    (∃ (img : CodeImage) (sem : NativeSem),
      img.arch = .x86_64 ∧ sem.arch = .x86_64 ∧
      (∀ x : UInt64,
        img.Spec sem (saDom x) "sa_loop_sum" (saAbi x) (saLoopSumPost x) ∧
        (∃ obs, img.Returns sem "sa_loop_sum" (saAbi x) #[] obs ∧ saLoopSumPost x #[] obs) ∧
        img.Spec sem (saDom x) "sa_nested" (saAbi x) (saNestedPost x) ∧
        (∃ obs, img.Returns sem "sa_nested" (saAbi x) #[] obs ∧ saNestedPost x #[] obs))) ∧
    (∃ (img : CodeImage) (sem : NativeSem),
      img.arch = .aarch64 ∧ sem.arch = .aarch64 ∧
      (∀ x : UInt64,
        img.Spec sem (saDom x) "sa_loop_sum" (saAbi x) (saLoopSumPost x) ∧
        (∃ obs, img.Returns sem "sa_loop_sum" (saAbi x) #[] obs ∧ saLoopSumPost x #[] obs) ∧
        img.Spec sem (saDom x) "sa_nested" (saAbi x) (saNestedPost x) ∧
        (∃ obs, img.Returns sem "sa_nested" (saAbi x) #[] obs ∧ saNestedPost x #[] obs))) :=
  ⟨saX64_byteSem_total, saArm64_byteSem_total⟩

/-! ## 6. `#assert_std3` Kernel Axiom Guards -/

#assert_std3 escaping_jump_rejected_by_wfCheck
#assert_std3 local_done_jump_accepted_by_wfCheck
#assert_std3 stackAllocOk_checks
#assert_std3 saMod_moduleOk
#assert_std3 saLoopSum_callSpec
#assert_std3 saNested_callSpec
#assert_std3 flatInterp_saLoopSum_sound
#assert_std3 flatInterp_saNested_sound
#assert_std3 fastInterp_rejects_stackalloc
#assert_std3 dual_arch_sa_byteSem_total

end LeanQbeTest.T.StackAllocContTest
