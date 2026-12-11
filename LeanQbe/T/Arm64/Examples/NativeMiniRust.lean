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
(`CodeImage.Spec byteSem`), strictly `<= std3`, `0` x86-64 imports, `0` `hbuild` hypotheses:

- `miniRustDemoCert`: verified AArch64 compiler certificate for `miniRustDemoUnit.mod`.
- `miniRustDemoImg`: kernel-validated `Nat`-literal AArch64 code image (`arm64_image_check`).
- `miniRustDemoReal : Realization byteSem miniRustDemoUnit`: closed host-free realization for
  `["mr_checked_add", "mr_sum_array", "mr_mut_ref_swap", "mr_option_add"]`, checked for `abiClean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeMiniRust

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Frontend.MiniRust
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.ImageCheck
open LeanQbe.T.Arm64.Native

qbe_realize miniRustDemoUnit exports
  ["mr_checked_add", "mr_sum_array", "mr_mut_ref_swap", "mr_option_add"]
  (name := miniRustDemo)

/-- Closed host-free AArch64 `CodeImage.Spec` for MiniRust `mr_checked_add(a, b)`
(no-overflow inputs). -/
public theorem mrCheckedAdd_arm64_spec (a b : UInt64)
    (hnoOv : ¬ (a.toBitVec + b.toBitVec).ult a.toBitVec = true) :
    miniRustDemoImg.image.Spec byteSem (mrCheckedAddDom a b) "mr_checked_add"
      (mrCheckedAddAbi a b) (mrCheckedAddPost a b) :=
  miniRustDemoReal.lift (by decide) (mrCheckedAdd_callSpec a b hnoOv)

/-- Consistency: no contract of `mr_checked_add` is vacuous on no-overflow inputs. -/
public theorem mrCheckedAdd_arm64_consistent (a b : UInt64)
    (hnoOv : ¬ (a.toBitVec + b.toBitVec).ult a.toBitVec = true) :
    ¬ QbeCallSpec miniRustDemoUnit "mr_checked_add" (mrCheckedAddAbi a b) (mrCheckedAddDom a b)
        (fun _ _ => False) :=
  miniRustDemoReal.consistent (P := mrCheckedAddProc a b hnoOv)
    List.mem_cons_self (mrCheckedAddDom_empty a b)

/-- Totality on Kraken AArch64 `byteSem` for `mr_checked_add(a, b)` (no-overflow inputs). -/
public theorem mrCheckedAdd_arm64_exists_returns (a b : UInt64)
    (hnoOv : ¬ (a.toBitVec + b.toBitVec).ult a.toBitVec = true) :
    ∃ obs, miniRustDemoImg.image.Returns byteSem "mr_checked_add" (mrCheckedAddAbi a b) #[] obs ∧
      (mrCheckedAddProc a b hnoOv).Returns #[] obs ∧ mrCheckedAddPost a b #[] obs :=
  miniRustDemoReal.exists_returns (P := mrCheckedAddProc a b hnoOv)
    List.mem_cons_self (mrCheckedAddDom_empty a b)

/-- Closed host-free AArch64 `CodeImage.Spec` for MiniRust `mr_sum_array(ptr, wordCount)`. -/
public theorem mrSumArray_arm64_spec (wordCount : UInt64) :
    miniRustDemoImg.image.Spec byteSem (mrSumArrayDom wordCount) "mr_sum_array"
      (mrSumArrayAbi wordCount) mrSumArrayPost :=
  miniRustDemoReal.lift (by decide) (mrSumArray_callSpec wordCount)

/-- Consistency: no contract of `mr_sum_array` is vacuous on admitted inputs. -/
public theorem mrSumArray_arm64_consistent (wordCount : UInt64) {ins : NativeInputs}
    (hdom : mrSumArrayDom wordCount ins = true) :
    ¬ QbeCallSpec miniRustDemoUnit "mr_sum_array" (mrSumArrayAbi wordCount)
        (mrSumArrayDom wordCount) (fun _ _ => False) :=
  miniRustDemoReal.consistent (P := mrSumArrayProc wordCount)
    (List.mem_cons_of_mem _ List.mem_cons_self) hdom

/-- Totality on Kraken AArch64 `byteSem` for `mr_sum_array(ptr, wordCount)` on admitted inputs. -/
public theorem mrSumArray_arm64_exists_returns (wordCount : UInt64) {ins : NativeInputs}
    (hdom : mrSumArrayDom wordCount ins = true) :
    ∃ obs, miniRustDemoImg.image.Returns byteSem "mr_sum_array" (mrSumArrayAbi wordCount) ins obs ∧
      (mrSumArrayProc wordCount).Returns ins obs ∧ mrSumArrayPost ins obs :=
  miniRustDemoReal.exists_returns (P := mrSumArrayProc wordCount)
    (List.mem_cons_of_mem _ List.mem_cons_self) hdom

/-- Closed host-free AArch64 `CodeImage.Spec` for MiniRust `mr_mut_ref_swap(a, b, framePtr)`
(stack-allocated `&mut local` swap). -/
public theorem mrMutRefSwap_arm64_spec (a b : UInt64) :
    miniRustDemoImg.image.Spec byteSem (mrMutRefSwapDom a b) "mr_mut_ref_swap"
      (mrMutRefSwapAbi a b) (mrMutRefSwapPost a b) :=
  miniRustDemoReal.lift (by decide) (mrMutRefSwap_callSpec a b)

/-- Consistency: no contract of `mr_mut_ref_swap` is vacuous. -/
public theorem mrMutRefSwap_arm64_consistent (a b : UInt64) :
    ¬ QbeCallSpec miniRustDemoUnit "mr_mut_ref_swap" (mrMutRefSwapAbi a b) (mrMutRefSwapDom a b)
        (fun _ _ => False) :=
  miniRustDemoReal.consistent (P := mrMutRefSwapProc a b)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (mrMutRefSwapDom_empty a b)

/-- Totality on Kraken AArch64 `byteSem` for `mr_mut_ref_swap(a, b, framePtr)`. -/
public theorem mrMutRefSwap_arm64_exists_returns (a b : UInt64) :
    ∃ obs, miniRustDemoImg.image.Returns byteSem "mr_mut_ref_swap" (mrMutRefSwapAbi a b) #[] obs ∧
      (mrMutRefSwapProc a b).Returns #[] obs ∧ mrMutRefSwapPost a b #[] obs :=
  miniRustDemoReal.exists_returns (P := mrMutRefSwapProc a b)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (mrMutRefSwapDom_empty a b)

/-- Closed host-free AArch64 `CodeImage.Spec` for MiniRust `mr_option_add(hasVal, x, y, framePtr)`
(Rust `Option<u64>` enum with `SetDiscriminant`, `Downcast`, `readDiscriminant`, `switchInt`). -/
public theorem mrOptionAdd_arm64_spec (hasVal x y : UInt64) :
    miniRustDemoImg.image.Spec byteSem (mrOptionAddDom hasVal x y) "mr_option_add"
      (mrOptionAddAbi hasVal x y) (mrOptionAddPost hasVal x y) :=
  miniRustDemoReal.lift (by decide) (mrOptionAdd_callSpec hasVal x y)

/-- Consistency: no contract of `mr_option_add` is vacuous. -/
public theorem mrOptionAdd_arm64_consistent (hasVal x y : UInt64) :
    ¬ QbeCallSpec miniRustDemoUnit "mr_option_add" (mrOptionAddAbi hasVal x y)
        (mrOptionAddDom hasVal x y) (fun _ _ => False) :=
  miniRustDemoReal.consistent (P := mrOptionAddProc hasVal x y)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    (mrOptionAddDom_empty hasVal x y)

/-- Totality on Kraken AArch64 `byteSem` for `mr_option_add(hasVal, x, y, framePtr)`. -/
public theorem mrOptionAdd_arm64_exists_returns (hasVal x y : UInt64) :
    ∃ obs,
      miniRustDemoImg.image.Returns byteSem "mr_option_add" (mrOptionAddAbi hasVal x y) #[] obs ∧
      (mrOptionAddProc hasVal x y).Returns #[] obs ∧ mrOptionAddPost hasVal x y #[] obs :=
  miniRustDemoReal.exists_returns (P := mrOptionAddProc hasVal x y)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    (mrOptionAddDom_empty hasVal x y)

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

/--
info: 'LeanQbe.T.Arm64.Examples.NativeMiniRust.mrCheckedAdd_arm64_consistent' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms mrCheckedAdd_arm64_consistent

/--
info: 'LeanQbe.T.Arm64.Examples.NativeMiniRust.mrCheckedAdd_arm64_exists_returns' depends on
  axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms mrCheckedAdd_arm64_exists_returns

/--
info: 'LeanQbe.T.Arm64.Examples.NativeMiniRust.mrSumArray_arm64_consistent' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms mrSumArray_arm64_consistent

/--
info: 'LeanQbe.T.Arm64.Examples.NativeMiniRust.mrSumArray_arm64_exists_returns' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms mrSumArray_arm64_exists_returns

/--
info: 'LeanQbe.T.Arm64.Examples.NativeMiniRust.mrMutRefSwap_arm64_consistent' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms mrMutRefSwap_arm64_consistent

/--
info: 'LeanQbe.T.Arm64.Examples.NativeMiniRust.mrMutRefSwap_arm64_exists_returns' depends on
  axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms mrMutRefSwap_arm64_exists_returns

/--
info: 'LeanQbe.T.Arm64.Examples.NativeMiniRust.mrOptionAdd_arm64_consistent' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms mrOptionAdd_arm64_consistent

/--
info: 'LeanQbe.T.Arm64.Examples.NativeMiniRust.mrOptionAdd_arm64_exists_returns' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms mrOptionAdd_arm64_exists_returns

end LeanQbe.T.Arm64.Examples.NativeMiniRust
