/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2
import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic3
import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullSound
import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullWitness
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
meta import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic3
meta import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullSound
meta import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullWitness
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Wave 4f Track 4f-A Unified `102`-Fn Cyclic TypeChecker & `438`-Fn Live-Accel Test

Strict arch-free (`0` X64/Arm64 imports, `<= std3`, `0` `sorry`, `0` custom axioms) verification
test for `EngineWpFullRec`, `EngineWpFullCic`, `EngineWpFullCic2`, `EngineWpFullCic3`,
`EngineWpFullSound`, and `EngineWpFullWitness`:

### Candid Scope Summary
- **Part 1 (`EngineWpFullRec`)** closes 100% (`102/102`) of the cyclic TypeChecker engine at the
  C0/FrameCalc `ModuleRecOk` level (plus `336`-fn LIVE `LiveAccelWp` = `438` total certified
  functions, `0` internal externs).
- **Part 2 (`EngineWpFullCic{,2,3}`, `EngineWpFullSound`)** eliminates Wave 4c's cyclic
  `EngineWpCore2.TcCicCalleeSound` hypothesis by well-founded mutual induction on `(fuel, rank)`
  (`lkTcFullCic_ind`), parameterized explicitly over `TcEnvMeta`, `TcLowerCicInv` (pruned to ONLY
  used fields, disjoint cache addresses, linked `den.{expr,level,lit,lps,name,nat}`), and
  per-function non-recursive loop-body relational contracts in `TcLowerDeepInv` and
  `TcLowerDefEqInv` for the enumerated inner loop helpers (with ALL cyclic callees discharged!).
- **Part 3 (`EngineWpFullWitness`)** provides concrete finite-`Mem 64` non-vacuity witnesses for
  BOTH Part 1 (`438`-fn LIVE accel + cyclic `infer_lambda` + 12-fn cyclic `check_app_defeq`) AND
  Part 2 (zero-hypothesis constructive inhabitants of `TcEnvMeta`, `TcLowerCicInv`,
  `TcLowerDeepInv`, `TcLowerDefEqInv`, and `nvP2Inv .empty [] 5 m0` on `Spec.Cert.envEq`, directly
  instantiating `lkTcFull_whnf_sound_isDefEq`, `lkTcFull_isDefEq_sound`, and
  `lkTcFull_check_sound`!).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fTcFullRecTest

open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Native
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
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Recursor
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Whnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Infer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.DefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWitness
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic3
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullWitness
open scoped LeanQbe.T.FC

/-! ## 1. Compile-Time Arch-Isolation Gate (`0` X64 / Arm64 Imports) -/

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from do
  checkEnvNoArm "Lk4fTcFullRecTest"
  checkEnvNoX64 "Lk4fTcFullRecTest"
end

/-! ## 2. `#assert_std3` Audit on All Exported Theorems, Certificates, & Witnesses -/

-- Part 1 (`EngineWpFullRec`)
#assert_std3 lkTcFullRecFns_length
#assert_std3 lkTcFullRecExterns_length
#assert_std3 lkTcFullRecMod_checkCyclic
#assert_std3 lkTcFullRecExterns_no_internal
#assert_std3 lkTcFullRecMod_fns_wf
#assert_std3 lkTcFullRecMod_moduleRecOk
#assert_std3 lkTcFullRecMod_sound_rec
#assert_std3 lkTcFullRecMod_sound_rec_unfold
#assert_std3 lkTcFullWithLive_wpRoInd_ok
#assert_std3 lkTcFullWithLive_accel_dispatch_cert
#assert_std3 lkTcFullRecCert

-- Part 2 (`EngineWpFullCic3` & `EngineWpFullSound`)
#assert_std3 lkTcFullCic_ind
#assert_std3 lkTcFull_whnf_sound_isDefEq
#assert_std3 lkTcFull_infer_sound_hasType
#assert_std3 lkTcFull_isDefEq_sound
#assert_std3 lkTcFull_check_sound
#assert_std3 lkTcFull_ensureSort_sound_hasType
#assert_std3 lkTcFull_ensureType_sound_hasType
#assert_std3 lkTcFull_isProp_sound_prop
#assert_std3 lkTcFull_isDefEqProofIrrel_sound
#assert_std3 lkTcFull_isDefEqUnitLike_sound
#assert_std3 lkTcFull_reduceRecursor_sound_isDefEq
#assert_std3 lkTcFull_inferTypeCore_mvar_rejected
#assert_std3 lkTcFull_calleeSound_discharge
#assert_std3 lkTcFull_legacy_inferCore_P_obstruction
#assert_std3 lkTcFullWithLive_whnf_sound_isDefEq
#assert_std3 lkTcFullWithLive_infer_sound_hasType
#assert_std3 lkTcFullWithLive_isDefEq_sound
#assert_std3 lkTcFullWithLive_check_sound
#assert_std3 lkTcFull_liveAccel_topSpec_of_jitWpBackend
#assert_std3 lkTcFullCicCert

-- Part 3 (`EngineWpFullWitness` — Part 1 & Part 2 Concrete Non-Vacuity Witnesses)
#assert_std3 nv_full_defeq_whnf_live_accel
#assert_std3 nv_full_infer_lambda_cyclic
#assert_std3 nv_full_check_app_defeq_cyclic
#assert_std3 nvP2_mem_init
#assert_std3 nvP2_envMeta
#assert_std3 nvP2_lowerCicInv
#assert_std3 nvP2_lowerDeepInv
#assert_std3 nvP2_lowerDefEqInv
#assert_std3 nv_part2_whnf_sound_envEq
#assert_std3 nv_part2_isDefEq_sound_envEq
#assert_std3 nv_part2_check_sound_envEq

/-! ## 3. Structural Module Checks, Mutual-Induction Bridges, & Concrete Witnesses -/

theorem test_fullRec_mod_structure :
    checkCyclic lkTcFullRecMod = true ∧
    lkTcFullRecMod.fns.length = 102 ∧
    lkTcFullRecMod.externs.length = 115 ∧
    lkTcStateLiveCertMod.fns.length = 336 ∧
    (lkTcFullRecMod.fns.length + lkTcStateLiveCertMod.fns.length = 438) ∧
    (∀ ex ∈ lkTcFullRecMod.externs, ex.name ∉ lkTcFullRecMod.fns.map Fn.name) ∧
    ((lkTcRecursor_fns ++ lkTcWhnf_fns ++ lkTcInfer_fns ++ lkTcDefEq_fns).all
      (fun f => (lkTcFullRecFns.map Fn.name).contains f.name)) = true :=
  ⟨lkTcFullRecCert.cyclic_check, lkTcFullRecCert.fn_count, lkTcFullRecCert.extern_count,
   lkTcStateLiveCertMod_fn_count, by rw [lkTcFullRecCert.fn_count, lkTcStateLiveCertMod_fn_count],
   lkTcFullRecCert.no_internal_externs, lkTcFullRecCert.covers_engine⟩

theorem test_fullRec_live438_composition (ro : RoState) (Ψ : CodeSpecEnv) (Γrem : Env) :
    (∀ fn ∈ lkTcFullRecMod.fns, ∀ xs m Q X,
      Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv (lkTcFullLiveExtEnv Ψ Γrem))
        (lkTcFullLiveExtEnv Ψ Γrem) fn.name fn.as fn.rs xs m Q X →
      Func.wpRoInd ro (lkTcFullWithLiveEnv Ψ Γrem) Ψ fn.body xs m Q X) ∧
    (∀ fn ∈ lkTcStateLiveCertMod.fns, ∀ xs m Q X,
      lkTcStateLiveCertEnv Ψ fn.name fn.as fn.rs xs m Q X →
      Func.wpRoInd ro (lkTcFullWithLiveEnv Ψ Γrem) Ψ fn.body xs m Q X) :=
  lkTcFullRecCert.unified_438_wp_ro_ind ro Ψ Γrem

theorem test_fullCic_topSpec_bridge (ns : LkAccelNames)
    (emptyLctxCheck : LkEnv → LkExpr → LkExpr → Prop)
    (hCheck : ∀ env, LkEmptyLctxCheckContract ns env (emptyLctxCheck env))
    (B : JitWpBackend) :
    LkWhnfAccelTopSpec (lkVerifiedAccelKernel ns emptyLctxCheck B.toSoundInterp) :=
  lkTcFullCicCert.live_top_spec ns emptyLctxCheck hCheck B

theorem test_witness1_defeq_whnf_live_accel (X : XPost) :
    Func.wpRoInd RoState.empty (lkTcFullWithLiveEnv nvLivePsiHit nvFullDefEqRemΓ) nvLivePsiHit
      c0_mheap_init.body (nvLiveRt, ()) (w1MemBytes.At 0#64)
      (fun () mInit =>
        Func.wpRoInd RoState.empty (lkTcFullWithLiveEnv nvLivePsiHit nvFullDefEqRemΓ) nvLivePsiHit
          c0_mheap_add_region.body (nvLiveRt, nvLiveReg, 33500#64, ()) mInit
          (fun (ok1, ()) m2 =>
            ok1 = 1#64 ∧
            Func.wpRoInd RoState.empty (lkTcFullWithLiveEnv nvLivePsiHit nvFullDefEqRemΓ)
              nvLivePsiHit lk_tc_is_def_eq.body (nvLiveTc, nvLiveApp, nvLiveRes, ()) m2
              (fun (res, ()) mEnd =>
                res = 1#32 ∧
                ∃ regsF Rfin,
                  SameRegionsGeom nvLiveInitRegs regsF ∧
                  (MultiHeapInv nvLiveRt regsF AllocMap.empty ⋆
                   lkAccelHooksMem nvLiveHooks nvLiveCb 0#64 0#32 1#32 1#64 0#64 0#64 ⋆
                   cell64 (nvLiveTc + 48#64) 0#64 ⋆ cell64 (nvLiveTc + 64#64) 4#64 ⋆
                   lkKernelDiagMem (nvLiveTc + 72#64) 0#32 0#32 0#64 0#64 0#64 ⋆ Rfin) mEnd) X)
          (fun _ _ _ _ => False))
      (fun _ _ _ _ => False) :=
  nv_full_defeq_whnf_live_accel X

theorem test_witness2_infer_lambda_cyclic (X : XPost) :
    Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv nvFullInfΓ) nvFullInfΓ)
      lk_tc_infer.body (nvFullTc, nvFullLam2, ())
      ((nvFullMemBytes 0#32 0#64 0#64 5#64 0#64 0#64).At nvFullTc)
      (fun (r, ()) m' =>
        r = nvFullResPi ∧ nvFullMemInv 0#32 0#64 0#64 3#64 nvFullFv0 nvFullFv1 m') X :=
  nv_full_infer_lambda_cyclic X

theorem test_witness3_check_app_defeq_cyclic (X : XPost) :
    Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv nvFullChkΓ) nvFullChkΓ)
      lk_tc_check.body (nvFullTc, nvFullAppE, nvFullLpNew, ())
      ((nvFullMemBytes 0#32 nvFullLpOld 0#64 5#64 0#64 0#64).At nvFullTc)
      (fun (r, ()) m' =>
        r = nvFullResApp ∧ nvFullMemInv 0#32 nvFullLpOld 0#64 1#64 0#64 0#64 m') X :=
  nv_full_check_app_defeq_cyclic X

theorem test_witness4_part2_nonvacuity_envEq (X : XPost) :
    nvP2Inv .empty [] 5 ((nvFullMemBytes 0#32 nvFullLpOld 0#64 5#64 0#64 0#64).At nvFullTc) ∧
    Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv nvP2Γ) nvP2Γ)
      lk_tc_whnf.body (nvFullTc, nvP2Sort0, ())
      ((nvFullMemBytes 0#32 nvFullLpOld 0#64 5#64 0#64 0#64).At nvFullTc)
      (fun (r, ()) m' => nvP2Inv .empty [] 5 m' ∧
        (r ≠ 0#64 → ∃ r', denVOf envEq nvP2LkEnv [] nvP2Den.expr .empty r r' ∧
          envEq.IsDefEq 0 [] (.sort .zero) r' (.sort (.succ .zero)))) X ∧
    Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv nvP2Γ) nvP2Γ)
      lk_tc_is_def_eq.body (nvFullTc, nvP2Sort0, nvP2Sort0, ())
      ((nvFullMemBytes 0#32 nvFullLpOld 0#64 5#64 0#64 0#64).At nvFullTc)
      (fun (res, ()) m' => nvP2Inv .empty [] 5 m' ∧
        (res = 1#32 → envEq.IsDefEq 0 [] (.sort .zero) (.sort .zero) (.sort (.succ .zero)))) X ∧
    Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv nvP2Γ) nvP2Γ)
      lk_tc_check.body (nvFullTc, nvP2Sort0, nvFullLpNew, ())
      ((nvFullMemBytes 0#32 nvFullLpOld 0#64 5#64 0#64 0#64).At nvFullTc)
      (fun (r, ()) m' => nvP2Inv .empty [] 5 m' ∧
        (r ≠ 0#64 → TcInferPost envEq nvP2LkEnv [] nvP2Den.expr .empty (.sort .zero) r)) X :=
  ⟨nvP2_mem_init, nv_part2_whnf_sound_envEq X, nv_part2_isDefEq_sound_envEq X,
   nv_part2_check_sound_envEq X⟩

#assert_std3 test_fullRec_mod_structure
#assert_std3 test_fullRec_live438_composition
#assert_std3 test_fullCic_topSpec_bridge
#assert_std3 test_witness1_defeq_whnf_live_accel
#assert_std3 test_witness2_infer_lambda_cyclic
#assert_std3 test_witness3_check_app_defeq_cyclic
#assert_std3 test_witness4_part2_nonvacuity_envEq

meta section
#eval show IO Unit from do
  IO.println (s!"Lk4fTcFullRecTest: cyclic_fns={lkTcFullRecMod.fns.length}, " ++
    s!"externs={lkTcFullRecMod.externs.length}, " ++
    s!"live_fns={lkTcStateLiveCertMod.fns.length}, " ++
    s!"total_fns={lkTcFullRecMod.fns.length + lkTcStateLiveCertMod.fns.length}, " ++
    s!"checkCyclic={checkCyclic lkTcFullRecMod} [ALL OK]")
end

end LeanQbeTest.T.Lk4fTcFullRecTest
