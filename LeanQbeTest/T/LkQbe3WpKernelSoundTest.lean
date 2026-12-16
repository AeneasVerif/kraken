/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Exec.Abi
import LeanQbe.T.Native.Qbe3WpFloatDet
import LeanQbe.T.Examples.LeanKernel.Accel.Qbe3WpKernelSound
import LeanQbe.T.Examples.LeanKernel.Accel.Qbe3WpKernelWitness
import LeanQbe.T.Examples.LeanKernel.Accel.Qbe3WpKernelWitnessLk
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Core `evalQbe3Wp` Kernel-Reduction Soundness & `f64` `in2Scr1` (`NumOpt` ABI) Bridge Test
  (`LkQbe3WpKernelSoundTest`)

Strictly arch-free, lightweight leaf test (`0` Amd64 / Arm64 / Kraken.X64 / Kraken.AArch64 imports,
`0` `public import`, `<= std3`, `0` `sorry`, `0` custom axioms) auditing:
1. Compile-time arch-isolation guards (`checkEnvNoX64OrVll` + `checkEnvNoArmOrVll`),
2. Exact definitional ABI parity (`rfl`) between `NativeAbi.buf2Work` / `NativeAbi.buf2Out` (used
   by all 9 `NumOpt` `bwen*` procs in `NumOpt/Proc/{Convex,L0,L0Card,L0CardChecker,DualShard}`) and
   `Qbe3Layout.in2Scr1`,
3. Concrete `f64` (`opsDet = false`!) `NativeProc` witnesses exercising `moduleOk_orRunDet`,
   `qbe3WpSingleton_of_in2Scr1_detRun`, `qbe3WpSingleton_of_wpDet`,
   `qbe3WpSingleton_of_subsingleton_post`, and `nativeProc_returns_of_floatDet_{noOut,out1}`,
4. Concrete `Qbe3WpFloatDet` positive (`f64_add_qbe3WpSingleton`) & NaN sharpness counterexample
   (`f64_nan_store_qbe3Wp_true` + `f64_nan_not_qbe3WpSingleton`),
5. Full `#assert_std3` + `checkAllowedAxioms` audit across ALL headline theorems of
   `Qbe3WpKernelSound` (bounded `Sort 0..8` & unbounded `OmegaInaccessible` soundness, syntactic &
   semantic conservativity, `False` unprovability preservation, `LkQbe3WhnfTopSpec`, and all 6
   mutation refutations) and `Qbe3WpFloatDet`!
-/

set_option autoImplicit false

namespace LeanQbeTest.T.LkQbe3WpKernelSoundTest

open LeanQbe.T
open LeanQbe.T.Exec
open LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Accel.Qbe3WpKernelSound
open LeanQbe.T.Examples.LeanKernel.Accel.Qbe3WpKernelWitness
open LeanQbe.T.Examples.LeanKernel.Accel.Qbe3WpKernelWitnessLk

/-! ## 1. Compile-Time Arch-Isolation Guard (`0` X64 / Arm64 / Vll Imports) -/

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from do
  checkEnvNoX64OrVll "LkQbe3WpKernelSoundTest"
  checkEnvNoArmOrVll "LkQbe3WpKernelSoundTest"
end

/-! ## 2. Exact `NumOpt` (`bwen*`) `NativeAbi.buf2{Work,Out}` ↔ `Qbe3Layout.in2Scr1` Parity -/

/-- Exact definitional ABI equality (`rfl`) between `NativeAbi.buf2Work` / `NativeAbi.buf2Out`
(shared by all `NumOpt` `bwen*` procs: `bwenChecker{,Out}Proc`, `bwenVerifiedSolverProc`,
`bwenL0VerifiedSolverProc`, `bwenL0Card{Solver,Path,Checker}Proc`,
`bwenDualShard{Worker,Reduce,Single}Proc`) and `Qbe3Layout.in2Scr1`! -/
private theorem test_numopt_buf2_abi_in2Scr1 (w outLen : Nat) :
    NativeAbi.buf2Work w = (Qbe3Layout.in2Scr1 w #[]).abi ∧
    NativeAbi.buf2Out w outLen = (Qbe3Layout.in2Scr1 w #[(0, outLen)]).abi :=
  ⟨rfl, rfl⟩

/-- Generic zero-`opsDet` `Qbe3WpSingleton` + zero-axiom `NativeProc.Returns` instantiations for
ANY `NativeAbi.buf2Work` or `NativeAbi.buf2Out` `f64` `NativeProc` (covering all 9 `bwen*` procs
with `0` edits to `NumOpt/**`)! -/
private theorem test_buf2Work_f64_proc_returns {P : NativeProc} {w : Nat}
    {sb0 sb1 : SizedBytes} {rc : UInt64}
    (hext : P.unit.mod.externs = []) (hno : P.unit.mod.noStackAlloc = true)
    (habi : P.abi = NativeAbi.buf2Work w)
    (hdom : P.dom (sizedInputs #[sb0, sb1]) = true)
    (hfit : sb0.len + sb1.len + w ≤ qbe3MaxBytes)
    (hdet : Qbe3DetRun P.unit.mod P.fn sb0.toByteArray sb1.toByteArray (zeroByteArray w))
    (hrc : (evalQbe3Wp P.unit.mod P.fn sb0.toByteArray sb1.toByteArray (zeroByteArray w)
      (qbe3WpSingleton_of_in2Scr1_detRun hext hno sb0.toByteArray sb1.toByteArray
        (by simpa [sizedBytes_toByteArray_size] using hfit) hdet)).1 = rc) :
    P.Returns (sizedInputs #[sb0, sb1]) ⟨rc.toBitVec, sizedOutputs #[]⟩ :=
  nativeProc_returns_of_floatDet_noOut hext hno habi hdom hfit hdet hrc

private theorem test_buf2Out_f64_proc_returns {P : NativeProc} {w outLen : Nat}
    {sb0 sb1 : SizedBytes} {rc : UInt64} {pfxLen pfxNat outNat : Nat}
    (hext : P.unit.mod.externs = []) (hno : P.unit.mod.noStackAlloc = true)
    (habi : P.abi = NativeAbi.buf2Out w outLen)
    (hdom : P.dom (sizedInputs #[sb0, sb1]) = true)
    (hfit : sb0.len + sb1.len + w ≤ qbe3MaxBytes)
    (hle : outLen ≤ w)
    (hdet : Qbe3DetRun P.unit.mod P.fn sb0.toByteArray sb1.toByteArray (zeroByteArray w))
    (hrc : (evalQbe3Wp P.unit.mod P.fn sb0.toByteArray sb1.toByteArray (zeroByteArray w)
      (qbe3WpSingleton_of_in2Scr1_detRun hext hno sb0.toByteArray sb1.toByteArray
        (by simpa [sizedBytes_toByteArray_size] using hfit) hdet)).1 = rc)
    (hb2 : (evalQbe3Wp P.unit.mod P.fn sb0.toByteArray sb1.toByteArray (zeroByteArray w)
      (qbe3WpSingleton_of_in2Scr1_detRun hext hno sb0.toByteArray sb1.toByteArray
        (by simpa [sizedBytes_toByteArray_size] using hfit) hdet)).2.2.2 =
      paddedByteArray pfxLen pfxNat w)
    (hmod : pfxNat % (Nat.shiftLeft 1 (8 * min outLen pfxLen)) =
      outNat % (Nat.shiftLeft 1 (8 * outLen))) :
    P.Returns (sizedInputs #[sb0, sb1]) ⟨rc.toBitVec, sizedOutputs #[⟨outLen, outNat⟩]⟩ :=
  nativeProc_returns_of_floatDet_out1 hext hno habi hdom hfit hle hdet hrc hb2 hmod

/-! ## 3. Concrete Positive, Negative, & Sharpness Witnesses Audit -/

private theorem test_positive_and_sharpness_witnesses :
    (∃ hwp : Qbe3WpSingleton qbe3Ret42Mod "qbe3_ret42"
        ByteArray.empty ByteArray.empty ByteArray.empty,
      evalQbe3Wp qbe3Ret42Mod "qbe3_ret42"
        ByteArray.empty ByteArray.empty ByteArray.empty hwp =
      (42, ByteArray.empty, ByteArray.empty, ByteArray.empty)) ∧
    (f64AddMod.opsDet = false) ∧
    (ModuleOk (envOrRunDet (fun _ _ _ _ _ _ _ => False) f64AddMod) f64AddMod) ∧
    (∃ hwp : Qbe3WpSingleton f64AddMod "f64_add_demo"
        ByteArray.empty ByteArray.empty (zeroByteArray 8),
      evalQbe3Wp f64AddMod "f64_add_demo"
        ByteArray.empty ByteArray.empty (zeroByteArray 8) hwp =
      (1, ByteArray.empty, ByteArray.empty,
        ⟨(Int.toBytes 8 f64BitsFour.toInt).toArray⟩)) ∧
    (Qbe3Wp f64NanStoreMod "f64_nan_store"
      ByteArray.empty ByteArray.empty (zeroByteArray 8) (fun _ => True)) ∧
    (¬ Qbe3WpSingleton f64NanStoreMod "f64_nan_store"
      ByteArray.empty ByteArray.empty (zeroByteArray 8)) ∧
    (¬ Qbe3WpSingleton qbe3BadOobMod "qbe3_bad_oob"
      ByteArray.empty ByteArray.empty ByteArray.empty) ∧
    (¬ Qbe3WpSingleton qbe3WithExternMod "qbe3_ret42"
      ByteArray.empty ByteArray.empty ByteArray.empty) :=
  ⟨qbe3Ret42_qbe3WpSingleton,
   f64AddMod_not_opsDet,
   moduleOk_orRunDet f64AddMod_moduleOk,
   f64_add_qbe3WpSingleton,
   f64_nan_store_qbe3Wp_true,
   f64_nan_not_qbe3WpSingleton,
   qbe3BadOob_not_singleton _ _ _,
   qbe3WithExtern_not_singleton _ _ _⟩

/-! ## 4. `#assert_std3` & `checkAllowedAxioms` Audit -/

#assert_std3 test_numopt_buf2_abi_in2Scr1
#assert_std3 test_buf2Work_f64_proc_returns
#assert_std3 test_buf2Out_f64_proc_returns
#assert_std3 test_positive_and_sharpness_witnesses

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show MetaM Unit from checkAllowedAxioms
  [ ``opCode_wp_of_detAt
  , ``moduleOk_orRunDet
  , ``interpFnDet_terminates_of_wpDet
  , ``qbe3WpSingleton_of_detRun
  , ``qbe3WpSingleton_of_in2Scr1_detRun
  , ``qbe3WpSingleton_of_wpDet
  , ``qbe3WpSingleton_of_subsingleton_post
  , ``nativeProc_returns_of_floatDet_noOut
  , ``nativeProc_returns_of_floatDet_out1
  , ``f64_add_qbe3WpSingleton
  , ``f64_nan_not_qbe3WpSingleton
  , ``qbe3_proofGate_adequate_bounded8
  , ``qbe3_proofGate_adequate_unbounded
  , ``evalQbe3Wp_kernel_sound_bounded8
  , ``evalQbe3Wp_kernel_sound_unbounded
  , ``isDefEqB_withQbe3WhnfRules_conservative
  , ``isDefEq_withQbe3WhnfRules_conservative_unbounded
  , ``evalQbe3Wp_whnf_preserves_consistency_bounded8
  , ``evalQbe3Wp_whnf_preserves_consistency_unbounded
  , ``lkVerifiedQbe3Kernel_topSpec_bounded8
  , ``lkVerifiedQbe3Kernel_topSpec_unbounded
  , ``qbe3_mutation1_open_lctx_refuted
  , ``qbe3_mutation2_sorryAx_refuted
  , ``qbe3_mutation3_no_envPin_refuted
  , ``qbe3_mutation4_no_singleton_det_refuted
  , ``qbe3_mutation5_hooks_reentrant_refuted
  , ``qbe3_mutation6_mod_extern_refuted
  , ``qbe3_mutation6_extern_impl_refuted
  , ``qbe3ConcreteSyntaxCodec
  , ``qbe3ConcreteSyntaxCodec_nonempty
  , ``exists_validQbe3WhnfRule_unbounded
  , ``nv_envQbe3Witness_wfStd3B8
  , ``nv_envQbe3Witness_wfStd3StdHooks
  , ``nv_envQbe3Witness_faithful_bounded8
  , ``nv_envQbe3Witness_faithful_unbounded
  , ``nv_lkenvQbe3Witness_pinned_bounded8
  , ``nv_lkenvQbe3Witness_pinned_unbounded
  , ``nv_qbe3Ret42_proofGate_accept
  , ``nv_qbe3BadOob_and_f64Nan_rejected
  , ``nv_qbe3_mutation6_extern_impl_refuted
  , ``test_numopt_buf2_abi_in2Scr1
  , ``test_buf2Work_f64_proc_returns
  , ``test_buf2Out_f64_proc_returns
  , ``test_positive_and_sharpness_witnesses ]
end

end LeanQbeTest.T.LkQbe3WpKernelSoundTest
