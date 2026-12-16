/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp
import LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWitness
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp
meta import LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWitness
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Wave 4e Live `lk_tc_accel_dispatch` WP & Concrete `hooks ≠ 0` Witness Test (`Lk4eLiveAccelWpTest`)

Strict arch-free (`0` X64/Arm64 imports, `<= std3`, `0` `sorry`, `0` custom axioms) verification
test for `TypeChecker/LiveAccelWp` and `TypeChecker/LiveAccelWitness`:
1. Compile-time arch-isolation guards (`checkEnvNoArm` + `checkEnvNoX64`), proving zero ISA imports
   leak into `LeanKernel/TypeChecker/LiveAccelWp.lean` or `LiveAccelWitness.lean`.
2. `#assert_std3` on every exported theorem, `336`-fn `ModuleOkRoInd`, Mode-V `JitWpBackend` /
   `LkWhnfAccelTopSpec` bridge, and concrete finite-`Mem 64` non-vacuity witness.
3. Explicit type-level and runtime checks confirming:
   - `lkTcStateLiveCertMod.fns.length = 336`, `checkAcyclicTrie = true`, and membership of live
     `lk_cpp0_try_reduce_accel`, `lk_cpp0_try_reduce_accel_gated`, and `lk_tc_accel_dispatch`,
   - concrete `hooks = 0x1100 ≠ 0` `progCopyXor` hit (`hits: 0 -> 1`, returns `nvLiveRes`),
   - concrete `hooks ≠ 0` fail-closed error (`wctx->last_err = 1 -> diag.err = 15`, returns `0`),
   - concrete `hooks ≠ 0` live `EngineWpCore2.lk_tc_whnf_sound_isDefEq` instantiation.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4eLiveAccelWpTest

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.Cert
open LeanQbe.T.Examples.LeanKernel.Accel.JitWp
open LeanQbe.T.Examples.LeanKernel.TypeChecker.AccelHook
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.MutationTest
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Whnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWitness

/-! ## 1. Compile-Time Arch-Isolation Gate (`0` X64 / Arm64 Imports) -/

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from do
  checkEnvNoArm "Lk4eLiveAccelWpTest"
  checkEnvNoX64 "Lk4eLiveAccelWpTest"
end

/-! ## 2. `#assert_std3` Audit on All Exported Live-Accel Theorems & Witnesses -/

#assert_std3 lkTcAccelDispatchSpec_xfree
#assert_std3 lk_tc_accel_dispatch_wpRoInd
#assert_std3 lkTcStateLiveCertMod_checkAcyclicTrie
#assert_std3 lkTcStateLiveCertMod_fn_count
#assert_std3 lkTcStateLiveCertMod_allFns_wf
#assert_std3 lkTcStateLiveCertMod_wpRoInd_ok
#assert_std3 lkTcStateLiveCertMod_moduleOkRoInd
#assert_std3 lk_tc_accel_dispatch_cert
#assert_std3 lk_tc_accel_dispatch_sound_with_jitWpBackend
#assert_std3 lk_tc_accel_dispatch_sound_closed
#assert_std3 lk_tc_accel_dispatch_topSpec_of_jitWpBackend
#assert_std3 lkLiveAccelWpCert

#assert_std3 nv_lk_tc_accel_dispatch_live_hit
#assert_std3 nv_lk_tc_accel_dispatch_error_failclosed
#assert_std3 nvLiveDenV_functional
#assert_std3 nv_tc_whnf_sound_live_accel

/-! ## 3. Structural Module Checks, Mode-V Bridge, & Concrete Witness Exercises -/

theorem test_live_mod_structure :
    lkTcStateLiveCertMod.checkAcyclicTrie = true ∧
    lkTcStateLiveCertMod.fns.length = 336 ∧
    lk_cpp0_try_reduce_accel ∈ lkTcStateLiveCertMod.fns ∧
    lk_cpp0_try_reduce_accel_gated ∈ lkTcStateLiveCertMod.fns ∧
    lk_tc_accel_dispatch ∈ lkTcStateLiveCertMod.fns := by
  refine ⟨lkLiveAccelWpCert.acyclic_check, lkLiveAccelWpCert.fn_count, ?_, ?_,
    lkLiveAccelWpCert.dispatch_in_mod⟩
  · simp [lkTcStateLiveCertMod, lkTcStateLiveExtra_fns]
  · simp [lkTcStateLiveCertMod, lkTcStateLiveExtra_fns]

theorem test_live_moduleOkRoInd (Ψ : RoState → CodeSpecEnv) :
    ModuleOkRoInd (fun ro => lkTcStateLiveCertEnv (Ψ ro)) Ψ lkTcStateLiveCertMod :=
  lkLiveAccelWpCert.module_ok_ro_ind Ψ

theorem test_live_topSpec_bridge (ns : LkAccelNames)
    (emptyLctxCheck : LkEnv → LkExpr → LkExpr → Prop)
    (hCheck : ∀ env, LkEmptyLctxCheckContract ns env (emptyLctxCheck env))
    (B : JitWpBackend) :
    LkWhnfAccelTopSpec (lkVerifiedAccelKernel ns emptyLctxCheck B.toSoundInterp) :=
  lk_tc_accel_dispatch_topSpec_of_jitWpBackend ns emptyLctxCheck hCheck B

theorem test_progCopyXor_live_hit_witness :
    nvLiveHooks ≠ 0#64 ∧
    nvLiveRes ≠ 0#64 ∧
    runSafeLqb0 (encodeMod0 progCopyXor) sampleInBuf 8 64 = .ok (4, sampleOutBuf) ∧
    (∃ (m0 m1 : Mem 64) (R0 R1 : Mem 64 → Prop),
      (cell64 (nvLiveTc + 104#64) nvLiveHooks ⋆
       lkAccelHooksMem nvLiveHooks nvLiveCb 0#64 0#32 1#32 0#64 0#64 0#64 ⋆ R0) m0 ∧
      (cell64 (nvLiveTc + 104#64) nvLiveHooks ⋆
       lkAccelHooksMem nvLiveHooks nvLiveCb 0#64 0#32 1#32 1#64 0#64 0#64 ⋆ R1) m1 ∧
      Func.wpRoInd RoState.empty (lkTcStateLiveCertEnv nvLivePsiHit) nvLivePsiHit
        c0_mheap_init.body (nvLiveRt, ()) m0
        (fun () mInit =>
          Func.wpRoInd RoState.empty (lkTcStateLiveCertEnv nvLivePsiHit) nvLivePsiHit
            c0_mheap_add_region.body (nvLiveRt, nvLiveReg, 33500#64, ()) mInit
            (fun (ok1, ()) m2 =>
              ok1 = 1#64 ∧
              Func.wpRoInd RoState.empty (lkTcStateLiveCertEnv nvLivePsiHit) nvLivePsiHit
                lk_tc_accel_dispatch.body (nvLiveTc, nvLiveApp, ()) m2
                (fun (r, ()) mEnd =>
                  r = nvLiveRes ∧
                  (∃ regsF Rfin,
                    SameRegionsGeom nvLiveInitRegs regsF ∧
                    (MultiHeapInv nvLiveRt regsF AllocMap.empty ⋆
                     lkAccelHooksMem nvLiveHooks nvLiveCb 0#64 0#32 1#32 1#64 0#64 0#64 ⋆
                     lkKernelDiagMem (nvLiveTc + 72#64) 0#32 0#32 0#64 0#64 0#64 ⋆ Rfin) mEnd) ∧
                  LkWhnfRel (envPinnedConcrete {}) nvCopyXorTrigE nvCopyXorResE ∧
                  LkDefEqRel (envPinnedConcrete {}) nvCopyXorTrigE nvCopyXorResE ∧
                  runSafeLqb0 (encodeMod0 progCopyXor) sampleInBuf 8 64 = .ok (4, sampleOutBuf))
                (fun _ _ _ _ => False))
            (fun _ _ _ _ => False))
        (fun _ _ _ _ => False)) :=
  ⟨by decide, by decide, nv_progCopyXor_runSafe, nv_lk_tc_accel_dispatch_live_hit⟩

theorem test_failclosed_error_witness :
    ∃ (m0 : Mem 64) (R0 : Mem 64 → Prop),
      (cell64 (nvLiveTc + 104#64) nvLiveHooks ⋆
       lkAccelHooksMem nvLiveHooks nvLiveCb 0#64 0#32 1#32 0#64 0#64 0#64 ⋆ R0) m0 ∧
      Func.wpRoInd RoState.empty (lkTcStateLiveCertEnv nvLivePsiErr) nvLivePsiErr
        c0_mheap_init.body (nvLiveRt, ()) m0
        (fun () mInit =>
          Func.wpRoInd RoState.empty (lkTcStateLiveCertEnv nvLivePsiErr) nvLivePsiErr
            c0_mheap_add_region.body (nvLiveRt, nvLiveReg, 33500#64, ()) mInit
            (fun (ok1, ()) m2 =>
              ok1 = 1#64 ∧
              Func.wpRoInd RoState.empty (lkTcStateLiveCertEnv nvLivePsiErr) nvLivePsiErr
                lk_tc_accel_dispatch.body (nvLiveTc, nvLiveApp, ()) m2
                (fun (r, ()) mEnd =>
                  r = 0#64 ∧
                  ∃ regsF Rfin,
                    SameRegionsGeom nvLiveInitRegs regsF ∧
                    (MultiHeapInv nvLiveRt regsF AllocMap.empty ⋆
                     lkAccelHooksMem nvLiveHooks nvLiveCb 0#64 0#32 1#32 1#64 0#64 0#64 ⋆
                     lkKernelDiagMem (nvLiveTc + 72#64) 15#32 0#32 0#64 0#64 0#64 ⋆ Rfin) mEnd)
                (fun _ _ _ _ => False))
            (fun _ _ _ _ => False))
        (fun _ _ _ _ => False) :=
  nv_lk_tc_accel_dispatch_error_failclosed

theorem test_whnf_live_accel_witness :
    (∀ p v1 v2, nvLiveDenV p v1 → nvLiveDenV p v2 → v1 = v2) ∧
    (∃ (m0 : Mem 64) (R0 : Mem 64 → Prop),
      (cell64 (nvLiveTc + 104#64) nvLiveHooks ⋆
       lkAccelHooksMem nvLiveHooks nvLiveCb 0#64 0#32 1#32 0#64 0#64 0#64 ⋆ R0) m0 ∧
      TrExpr envEq {} [] .empty nvLiveBetaE nvLiveIdLamV ∧
      Func.wpRoInd RoState.empty (lkTcStateLiveCertEnv nvLivePsiHit) nvLivePsiHit
        c0_mheap_init.body (nvLiveRt, ()) m0
        (fun () mInit =>
          Func.wpRoInd RoState.empty (lkTcStateLiveCertEnv nvLivePsiHit) nvLivePsiHit
            c0_mheap_add_region.body (nvLiveRt, nvLiveReg, 33500#64, ()) mInit
            (fun (ok1, ()) m2 =>
              ok1 = 1#64 ∧
              Func.wp (envWithImpl nvLiveWhnfΓ lean__tc_whnf) lk_tc_whnf.body
                (nvLiveTc, nvLiveApp, ()) m2
                (fun (r, ()) mEnd =>
                  r = nvLiveRes ∧
                  nvLiveTcInv 5 mEnd ∧
                  (∃ regsF Rfin,
                    SameRegionsGeom nvLiveInitRegs regsF ∧
                    (MultiHeapInv nvLiveRt regsF AllocMap.empty ⋆
                     lkAccelHooksMem nvLiveHooks nvLiveCb 0#64 0#32 1#32 1#64 0#64 0#64 ⋆
                     lkKernelDiagMem (nvLiveTc + 72#64) 0#32 0#32 0#64 0#64 0#64 ⋆ Rfin) mEnd) ∧
                  nvLiveDenV r nvLiveIdLamV ∧
                  nvLiveBetaV ≠ nvLiveIdLamV ∧
                  envEq.IsDefEq 0 [] nvLiveBetaV nvLiveIdLamV nvLivePropArrV)
                (fun _ _ _ _ => False))
            (fun _ _ _ _ => False))
        (fun _ _ _ _ => False)) :=
  ⟨nvLiveDenV_functional, nv_tc_whnf_sound_live_accel (fun _ _ _ _ => False)⟩

#assert_std3 test_live_mod_structure
#assert_std3 test_live_moduleOkRoInd
#assert_std3 test_live_topSpec_bridge
#assert_std3 test_progCopyXor_live_hit_witness
#assert_std3 test_failclosed_error_witness
#assert_std3 test_whnf_live_accel_witness

meta section
#eval show IO Unit from do
  IO.println (s!"Lk4eLiveAccelWpTest: fns={lkTcStateLiveCertMod.fns.length}, " ++
    s!"acyclic={lkTcStateLiveCertMod.checkAcyclicTrie}, " ++
    s!"hooks={nvLiveHooks}, res={nvLiveRes} [ALL OK]")
end

end LeanQbeTest.T.Lk4eLiveAccelWpTest
