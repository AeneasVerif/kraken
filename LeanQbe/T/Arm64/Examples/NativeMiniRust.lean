/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.Native.Realize
public import LeanQbe.T.Arm64.AsmV2.ImageCheck
public import LeanQbe.T.Frontend.MiniRust.Examples
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.MainCertSegApi
import LeanQbe.T.Arm64.Native.RealizeElab
meta import Lean
meta import LeanQbe.T.Arm64.Native.RealizeElab
meta import LeanQbe.T.Frontend.MiniRust.Examples

/-!
# Closed AArch64 Realization of Verified MiniRust (`LeanQbe.T.Arm64.Examples.NativeMiniRust`)

End-to-end verified compilation from AeneasBelt-compatible MiniRust (`MrWp` / `MrWpFrame`)
through LeanQbe's typed QBE IR (`Func.wp` / `ModuleOk`) to closed host-free AArch64 machine code
(`CodeImage.Spec byteSem`), strictly `<= std3`, `0` x86-64 imports, `0` `hbuild`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeMiniRust

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Frontend.MiniRustNativeCommon
open LeanQbe.T.Frontend.MiniRust
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.ImageCheck
open LeanQbe.T.Arm64.Native

qbe_realize miniRustDemoUnit exports
  ["mr_checked_add", "mr_sum_array", "mr_mut_ref_swap", "mr_option_add"]
  (name := miniRustDemo)

public theorem mrCheckedAdd_arm64_spec (a b : UInt64)
    (hnoOv : ¬ (a.toBitVec + b.toBitVec).ult a.toBitVec = true) :
    miniRustDemoImg.image.Spec byteSem (mrCheckedAddDom a b) "mr_checked_add"
      (mrCheckedAddAbi a b) (mrCheckedAddPost a b) :=
  Realization.spec_of_proc (mrCheckedAddProc a b hnoOv) miniRustDemoReal

public theorem mrCheckedAdd_arm64_consistent (a b : UInt64)
    (hnoOv : ¬ (a.toBitVec + b.toBitVec).ult a.toBitVec = true) :
    ¬ QbeCallSpec miniRustDemoUnit "mr_checked_add" (mrCheckedAddAbi a b) (mrCheckedAddDom a b)
        (fun _ _ => False) :=
  Realization.consistent_of_proc (mrCheckedAddProc a b hnoOv) miniRustDemoReal (ins := #[]) rfl

public theorem mrCheckedAdd_arm64_exists_returns (a b : UInt64)
    (hnoOv : ¬ (a.toBitVec + b.toBitVec).ult a.toBitVec = true) :
    ∃ obs, miniRustDemoImg.image.Returns byteSem "mr_checked_add" (mrCheckedAddAbi a b) #[] obs ∧
      (mrCheckedAddProc a b hnoOv).Returns #[] obs ∧ mrCheckedAddPost a b #[] obs :=
  Realization.exists_returns_of_proc (mrCheckedAddProc a b hnoOv) miniRustDemoReal rfl

public theorem mrSumArray_arm64_spec (wordCount : UInt64) :
    miniRustDemoImg.image.Spec byteSem (mrSumArrayDom wordCount) "mr_sum_array"
      (mrSumArrayAbi wordCount) mrSumArrayPost :=
  Realization.spec_of_proc (mrSumArrayProc wordCount) miniRustDemoReal

public theorem mrSumArray_arm64_consistent (wordCount : UInt64) {ins : NativeInputs}
    (hdom : mrSumArrayDom wordCount ins = true) :
    ¬ QbeCallSpec miniRustDemoUnit "mr_sum_array" (mrSumArrayAbi wordCount)
        (mrSumArrayDom wordCount) (fun _ _ => False) :=
  Realization.consistent_of_proc (mrSumArrayProc wordCount) miniRustDemoReal hdom

public theorem mrSumArray_arm64_exists_returns (wordCount : UInt64) {ins : NativeInputs}
    (hdom : mrSumArrayDom wordCount ins = true) :
    ∃ obs, miniRustDemoImg.image.Returns byteSem "mr_sum_array" (mrSumArrayAbi wordCount) ins obs ∧
      (mrSumArrayProc wordCount).Returns ins obs ∧ mrSumArrayPost ins obs :=
  Realization.exists_returns_of_proc (mrSumArrayProc wordCount) miniRustDemoReal hdom

public theorem mrMutRefSwap_arm64_spec (a b : UInt64) :
    miniRustDemoImg.image.Spec byteSem (mrMutRefSwapDom a b) "mr_mut_ref_swap"
      (mrMutRefSwapAbi a b) (mrMutRefSwapPost a b) :=
  Realization.spec_of_proc (mrMutRefSwapProc a b) miniRustDemoReal

public theorem mrMutRefSwap_arm64_consistent (a b : UInt64) :
    ¬ QbeCallSpec miniRustDemoUnit "mr_mut_ref_swap" (mrMutRefSwapAbi a b) (mrMutRefSwapDom a b)
        (fun _ _ => False) :=
  Realization.consistent_of_proc (mrMutRefSwapProc a b) miniRustDemoReal (ins := #[]) rfl

public theorem mrMutRefSwap_arm64_exists_returns (a b : UInt64) :
    ∃ obs, miniRustDemoImg.image.Returns byteSem "mr_mut_ref_swap" (mrMutRefSwapAbi a b) #[] obs ∧
      (mrMutRefSwapProc a b).Returns #[] obs ∧ mrMutRefSwapPost a b #[] obs :=
  Realization.exists_returns_of_proc (mrMutRefSwapProc a b) miniRustDemoReal rfl

public theorem mrOptionAdd_arm64_spec (hasVal x y : UInt64) :
    miniRustDemoImg.image.Spec byteSem (mrOptionAddDom hasVal x y) "mr_option_add"
      (mrOptionAddAbi hasVal x y) (mrOptionAddPost hasVal x y) :=
  Realization.spec_of_proc (mrOptionAddProc hasVal x y) miniRustDemoReal

public theorem mrOptionAdd_arm64_consistent (hasVal x y : UInt64) :
    ¬ QbeCallSpec miniRustDemoUnit "mr_option_add" (mrOptionAddAbi hasVal x y)
        (mrOptionAddDom hasVal x y) (fun _ _ => False) :=
  Realization.consistent_of_proc (mrOptionAddProc hasVal x y) miniRustDemoReal (ins := #[]) rfl

public theorem mrOptionAdd_arm64_exists_returns (hasVal x y : UInt64) :
    ∃ obs,
      miniRustDemoImg.image.Returns byteSem "mr_option_add" (mrOptionAddAbi hasVal x y) #[] obs ∧
      (mrOptionAddProc hasVal x y).Returns #[] obs ∧ mrOptionAddPost hasVal x y #[] obs :=
  Realization.exists_returns_of_proc (mrOptionAddProc hasVal x y) miniRustDemoReal rfl

/--
info: 'LeanQbe.T.Arm64.Examples.NativeMiniRust.mrCheckedAdd_arm64_spec' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms mrCheckedAdd_arm64_spec

/--
info: 'LeanQbe.T.Arm64.Examples.NativeMiniRust.mrSumArray_arm64_spec' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms mrSumArray_arm64_spec

/--
info: 'LeanQbe.T.Arm64.Examples.NativeMiniRust.mrMutRefSwap_arm64_spec' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms mrMutRefSwap_arm64_spec

/--
info: 'LeanQbe.T.Arm64.Examples.NativeMiniRust.mrOptionAdd_arm64_spec' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms mrOptionAdd_arm64_spec

end LeanQbe.T.Arm64.Examples.NativeMiniRust
