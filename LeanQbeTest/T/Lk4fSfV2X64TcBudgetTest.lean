/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepMemSafeWitness
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import LeanQbeTest.T.Lk4fSfV2X64TcBudgetApi
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# X64 SingleFile V2 8 MiB Layer-2 TC `0`-Hyp Live Witnesses (`MR 118` + `MR 123` + `MR 128`)
(`Lk4fSfV2X64TcBudgetTest`)

Strictly X64-isolated (`checkEnvNoArm`), leaf test (`0` `public import`s per `[M6]`), `<= std3`,
`100%` direct `#assert_std3` + `checkAllowedAxioms`, `0` `sorry`, `0` `maxHeartbeats`, ZERO new
open hypothesis `structure`s or `abbrev .*Hyp` wrappers. Exercises the public API in
`LeanQbeTest.T.Lk4fSfV2X64TcBudgetApi` via TWO compile-time `#eval`-verified `0`-hypothesis
(`isForall = false`) concrete `Mem 64` witnesses:

1. **`lkSfV2TcX64_budget8M_zero_hyp_witness` (`M = 2^64`, `mGe := Or.inr (Nat.le_refl _)`):**
   proves code sharing (`lkSfV2TcX64PlainSccCert.code = lkSfV2TcX64SccCert.code`),
   `noBareRelLabelProg lkSfV2TcX64AllCode = true`, exact 8 MiB budget ceilings
   (`3_438_592 ≤ 3_670_016` Plain, `7_628_800 ≤ 7_864_320` Mode-V for `M = 0, fl = 128`), and
   live execution of Layer-2 compiled `lk_tc_sync_env` and `lk_tc_unfold_definition` on concrete
   `Mem 64` inside BOTH `lkSfV2TcX64PlainSccCert.sem` and `lkSfV2TcX64SccCert.sem`.
2. **`lkSfV2TcX64_m0_rawExt_8M_zero_hyp_witness` (`M = 0, fl = 128`, non-empty heap-allocated
   `rawBase` + non-trivial `extInv`):**
   verifies `MR 123`'s `sfTcSoundBudgetC 0 = 26` budget bounds on both 8 MiB certs, genuinely
   heap-allocates `tcRaw` in `MultiHeapInv` (`rawBase tcRaw = some 128`) alongside framed monotone
   `extInv`, and fires ALL `7` real compiled 8 MiB x86-64 TC entry points (`lk_tc_check`,
   `lk_tc_ensure_sort`, `lk_tc_is_prop`, `lk_tc_is_def_eq`, `lk_tc_whnf`, `lk_tc_infer`,
   `lk_tc_ensure_sort_core`) LIVE in BOTH `lkSfV2TcX64PlainSccCert.sem` and
   `lkSfV2TcX64SccCert.sem` over `sfMpzBoundLeCompiledEnv sfMissCodeSpecEnv`!
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV2X64TcBudgetTest

open _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Amd64
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt (LkExtFramed)
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore (t1 t2 t3)
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL2Api
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv (sfMissCodeSpecEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp (lkEnvEmpty)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase (rcUnit)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpWitness
  (sfuWitRt sfuWitSt sfuWitTc sfuWitEnvP)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpWitness (sfAsmPropPiExpr)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeReach
  (SfTcMemSafeInvAtMemReachClean SfTcMemSafeInvAtMemReachCleanEx)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepMemSafeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepMemSafeWitness
  (sfTcBudgetStepMemSafe_zero_hyp_witness sfTcBudgetStepMemSafe_m0_8MiB_rawExt_zero_hyp_witness)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open LeanQbeTest.T.Lk4fSfV2X64TcPlan
open LeanQbeTest.T.Lk4fSfV2X64TcFlat
open LeanQbeTest.T.Lk4fSfV2X64TcCert
open LeanQbeTest.T.Lk4fSfV2X64TcBudgetApi

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV2X64TcBudgetTest"

/-! ## 1. Compile-Time Verified `0`-Hyp (`isForall = false`) `M = 2^64` 8 MiB X64 Witness -/

/-- **Compile-time `#eval`-verified `0`-hypothesis (`isForall = false`) 8 MiB X64 TC Witness:**
1. Proves code sharing (`lkSfV2TcX64PlainSccCert.code = lkSfV2TcX64SccCert.code`),
   `noBareRelLabelProg lkSfV2TcX64AllCode = true`, and exact 8 MiB budget ceilings
   (`3_438_592 ≤ 3_670_016` Plain, `7_628_800 ≤ 7_864_320` Mode-V for `M = 0, fl = 128`).
2. Fires compiled Layer-2 `lk_tc_sync_env` and `lk_tc_unfold_definition` LIVE on real mapped finite
   `Mem 64` `mPlain` directly inside BOTH real compiled x86-64
   `lkSfV2TcX64PlainSccCert.sem (sfMpzBoundLeCompiledEnv sfMissCodeSpecEnv)` AND
   `lkSfV2TcX64SccCert.sem (sfMpzBoundLeCompiledEnv sfMissCodeSpecEnv)` with ZERO `Env.ofModuleRec`,
   ZERO MPZ boundary hypotheses, ZERO `hAcc`, and ZERO open structures! -/
theorem lkSfV2TcX64_budget8M_zero_hyp_witness :
    let Γ₀ := sfMpzBoundLeCompiledEnv sfMissCodeSpecEnv
    let ΓPlain := lkSfV2TcX64PlainSccCert.sem Γ₀
    let ΓModeV := lkSfV2TcX64SccCert.sem Γ₀
    lkSfV2TcX64PlainSccCert.code = lkSfV2TcX64SccCert.code ∧
    Amd64.Native.noBareRelLabelProg lkSfV2TcX64AllCode = true ∧
    4096 + tcMemSafeDagConst 0 * (128 + 1) * 1024 ≤ 3670016 ∧
    4194304 + tcMemSafeDagConst 0 * (128 + 1) * 1024 ≤ 7864320 ∧
    (∀ nm, lkSfV2TcX64PlainSccCert.bound nm ≤ 3932160) ∧
    (∀ nm, lkSfV2TcX64SccCert.bound nm ≤ 8126464) ∧
    ∃ (pLp pSort pPropPi : BitVec 64) (H : LkHeapMap) (mPlain : Mem 64),
      let cfgPlain : SfTcMemSafeCfg :=
        { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP
          envVer := 0#64, hooks := 0#64, defSafety := 0#32, natMax := 1024#64, M := 2 ^ 64
          R_env := rcUnit pLp, lkenv := lkEnvEmpty
          tc8Ne := by decide, rtNe := by decide, envPNe := by decide, natMaxLt := by decide
          mGe := Or.inr (Nat.le_refl _)
          recArityLt := fun _ _ h => by simp [LkEnv.find?, lkEnvEmpty] at h }
      let R0 := rcAdd1 (rcUnit pPropPi) pSort
      let invP := SfTcMemSafeInvAtMemReachClean cfgPlain sfMissCodeSpecEnv
      LiveLpsIn H pLp [.str .anonymous [117]] ∧
      LiveExprIn H pSort (.sort .zero) ∧
      LiveExprIn H pPropPi sfAsmPropPiExpr ∧
      invP H R0 AllocMap.empty emp 0 100 mPlain ∧
      ΓPlain "lk_tc_sync_env" t1 [] (sfuWitTc, ()) mPlain
        (fun () m' => invP H R0 AllocMap.empty emp 0 100 m') (fun _ _ _ _ => False) ∧
      ΓPlain "lk_tc_unfold_definition" t2 t1 (sfuWitTc, pPropPi, ()) mPlain
        (fun (r, ()) m' => ∃ H', MsStep cfgPlain.R_env R0 H H' ∧
          invP H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 100 m' ∧
          (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE)) (fun _ _ _ _ => False) ∧
      ΓModeV "lk_tc_sync_env" t1 [] (sfuWitTc, ()) mPlain
        (fun () m' => invP H R0 AllocMap.empty emp 0 100 m') (fun _ _ _ _ => False) ∧
      ΓModeV "lk_tc_unfold_definition" t2 t1 (sfuWitTc, pPropPi, ()) mPlain
        (fun (r, ()) m' => ∃ H', MsStep cfgPlain.R_env R0 H H' ∧
          invP H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 100 m' ∧
          (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE)) (fun _ _ _ _ => False) := by
  refine ⟨lkSfV2TcX64PlainSccCert_code_eq_tc, lkSfV2TcX64AllCode_noBareRel,
    lkSfV2TcX64Plain_budget_fl128_ok (Nat.le_refl 128),
    lkSfV2TcX64_budget_fl128_ok (Nat.le_refl 128),
    lkSfV2TcX64Plain_bound_le, lkSfV2TcX64_bound_le, ?_⟩
  obtain ⟨_, _, _, pLp, pSort, pPropPi, H, mPlain, _, hLiveLp, hLiveSort, hLivePi, hInvPlain, _⟩ :=
    sfTcBudgetStepMemSafe_zero_hyp_witness
  let cfgPlain : SfTcMemSafeCfg :=
    { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP
      envVer := 0#64, hooks := 0#64, defSafety := 0#32, natMax := 1024#64, M := 2 ^ 64
      R_env := rcUnit pLp, lkenv := lkEnvEmpty
      tc8Ne := by decide, rtNe := by decide, envPNe := by decide, natMaxLt := by decide
      mGe := Or.inr (Nat.le_refl _)
      recArityLt := fun _ _ h => by simp [LkEnv.find?, lkEnvEmpty] at h }
  let R0 := rcAdd1 (rcUnit pPropPi) pSort
  have hReachPi : RcReachMs cfgPlain.R_env R0 H pPropPi :=
    TwoZoneReach.root (by dsimp only [rcSupp, rcFull, R0, rcAdd1, rcUnit]; simp; omega)
  have hLoP := lkSfV2TcX64Plain_mpzBoundLe_lowerOps cfgPlain sfMissCodeSpecEnv
    (Env.le_refl _) (fun h => absurd rfl h)
  have hLoV := lkSfV2TcX64_mpzBoundLe_lowerOps cfgPlain sfMissCodeSpecEnv
    (Env.le_refl _) (fun h => absurd rfl h)
  have hLiftP : ∀ {nm as bs xs m Q X},
      semChunksTablesAt 3670016 (lkSfTcEngineSccMod.externs.map Extern.sig)
        (sfMpzBoundLeCompiledEnv sfMissCodeSpecEnv) (4096 + tcMemSafeL2ExtDepth * 1024)
        lkSfV2TcX64PlainSccCert.chunks nm as bs xs m Q X →
      lkSfV2TcX64PlainSccCert.sem (sfMpzBoundLeCompiledEnv sfMissCodeSpecEnv)
        nm as bs xs m Q X := fun h =>
    lkSfV2TcX64PlainBudgetApi.hsem _ _ _ _ _ _ _ _
      (lkSfV2TcX64PlainBudgetApi.hbmono _ _ 3670016 (by decide) _ _ _ _ _ _ _ h)
  have hLiftV : ∀ {nm as bs xs m Q X},
      semChunksTablesAt 7864320 (lkSfTcEngineSccMod.externs.map Extern.sig)
        (sfMpzBoundLeCompiledEnv sfMissCodeSpecEnv) (4194304 + tcMemSafeL2ExtDepth * 1024)
        lkSfV2TcX64SccCert.chunks nm as bs xs m Q X →
      lkSfV2TcX64SccCert.sem (sfMpzBoundLeCompiledEnv sfMissCodeSpecEnv)
        nm as bs xs m Q X := fun h =>
    lkSfV2TcX64BudgetApi.hsem _ _ _ _ _ _ _ _
      (lkSfV2TcX64BudgetApi.hbmono _ _ 7864320 (by decide) _ _ _ _ _ _ _ h)
  exact ⟨pLp, pSort, pPropPi, H, mPlain, hLiveLp, hLiveSort, hLivePi, hInvPlain,
    hLiftP (hLoP.inv.syncEnv_ok hInvPlain (fun _ hm' => hm')),
    hLiftP (hLoP.expr.unfoldDef_ok hInvPlain hLivePi hReachPi
      (fun _ H' _ hst hm' hr => ⟨H', hst, hm', hr⟩)),
    hLiftV (hLoV.inv.syncEnv_ok hInvPlain (fun _ hm' => hm')),
    hLiftV (hLoV.expr.unfoldDef_ok hInvPlain hLivePi hReachPi
      (fun _ H' _ hst hm' hr => ⟨H', hst, hm', hr⟩))⟩

/-! ## 2. Compile-Time Verified `0`-Hyp (`isForall = false`) `M = 0, fl = 128` `_rawExt` Witness -/

/-- **Compile-time `#eval`-verified `0`-hypothesis (`isForall = false`) `M = 0, fl = 128` `_rawExt`
Real Compiled 8 MiB X64 TC Witness:**
1. Verifies `MR 123`'s `sfTcSoundBudgetC 0 = 26` budget bounds on BOTH 8 MiB certs
   (`3_438_592 ≤ 3_670_016` Plain, `7_628_800 ≤ 7_864_320` Mode-V).
2. Uses a genuinely heap-allocated `tcRaw` recorded in non-empty `rawBase := AllocMap.empty.insert
   tcRaw 128` plus non-trivial framed monotone `extInv` owning extra heap root `rcUnit pSort`,
   raw buffer `AllocMap.empty.insert extBuf 32`, `LiveExprIn H0 pSort (.sort .zero)`, and
   `region extBuf 32 ⋆ region (tcRaw + 120#64) 8`.
3. Fires ALL `7` real compiled 8 MiB x86-64 TC entry points (`lk_tc_check`, `lk_tc_ensure_sort`,
   `lk_tc_is_prop`, `lk_tc_is_def_eq`, `lk_tc_whnf`, `lk_tc_infer`, `lk_tc_ensure_sort_core`) LIVE
   at `M = 0, fl = 128` directly inside BOTH `lkSfV2TcX64PlainSccCert.sem` AND
   `lkSfV2TcX64SccCert.sem` over `sfMpzBoundLeCompiledEnv sfMissCodeSpecEnv`! -/
theorem lkSfV2TcX64_m0_rawExt_8M_zero_hyp_witness :
    let Γ₀ := sfMpzBoundLeCompiledEnv sfMissCodeSpecEnv
    let ΓPlain := lkSfV2TcX64PlainSccCert.sem Γ₀
    let ΓModeV := lkSfV2TcX64SccCert.sem Γ₀
    4096 + sfTcSoundBudgetC 0 * (128 + 1) * 1024 ≤ 3670016 ∧
    4194304 + sfTcSoundBudgetC 0 * (128 + 1) * 1024 ≤ 7864320 ∧
    ∃ (tcRaw pSort extBuf : BitVec 64) (H : LkHeapMap) (mRawExt : Mem 64)
      (htc8Ne : tcRaw + 8#64 ≠ 0#64),
      let cfg : SfTcMemSafeCfg :=
        { tc := tcRaw, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP
          envVer := 0#64, hooks := 0#64, defSafety := 0#32, natMax := 1024#64, M := 0
          R_env := rcUnit 1#64, lkenv := lkEnvEmpty
          tc8Ne := htc8Ne, rtNe := by decide, envPNe := by decide, natMaxLt := by decide
          mGe := Or.inl rfl
          recArityLt := fun _ _ h => by simp [LkEnv.find?, lkEnvEmpty] at h }
      let rawBase : AllocMap := AllocMap.empty.insert tcRaw 128
      let extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop :=
        fun H0 R_ext A_ext mExt =>
          R_ext = rcUnit pSort ∧ A_ext = AllocMap.empty.insert extBuf 32 ∧
          LiveExprIn H0 pSort (.sort .zero) ∧
          (region extBuf 32 ⋆ region (tcRaw + 120#64) 8) mExt
      let R0 := rcUnit pSort
      let invR := SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv
      tcRaw ≠ 0#64 ∧ rawBase tcRaw = some 128 ∧
      LiveExprIn H pSort (.sort .zero) ∧
      invR H R0 AllocMap.empty emp 0 128 mRawExt ∧
      (ΓPlain "lk_tc_check" t3 t1 (tcRaw, pSort, 1#64, ()) mRawExt
        (fun (r, ()) m' => ∃ H', MsStep cfg.R_env R0 H H' ∧
          invR H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 128 m' ∧
          (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE)) (fun _ _ _ _ => False) ∧
       ΓPlain "lk_tc_ensure_sort" t3 t1 (tcRaw, pSort, 0#64, ()) mRawExt
        (fun (r, ()) m' => ∃ H', MsStep cfg.R_env R0 H H' ∧
          invR H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 128 m' ∧
          (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE))) (fun _ _ _ _ => False) ∧
       ΓPlain "lk_tc_is_prop" t2 [i32] (tcRaw, pSort, ()) mRawExt
        (fun (_, ()) m' => ∃ H', MsStep cfg.R_env R0 H H' ∧
          invR H' R0 AllocMap.empty emp 0 128 m') (fun _ _ _ _ => False) ∧
       ΓPlain "lk_tc_is_def_eq" t3 [i32] (tcRaw, pSort, pSort, ()) mRawExt
        (fun (_, ()) m' => ∃ H', MsStep cfg.R_env R0 H H' ∧
          invR H' R0 AllocMap.empty emp 0 128 m') (fun _ _ _ _ => False) ∧
       ΓPlain "lk_tc_whnf" t2 t1 (tcRaw, pSort, ()) mRawExt
        (fun (r, ()) m' => ∃ H', MsStep cfg.R_env R0 H H' ∧
          invR H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 128 m' ∧
          (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE)) (fun _ _ _ _ => False) ∧
       ΓPlain "lk_tc_infer" t2 t1 (tcRaw, pSort, ()) mRawExt
        (fun (r, ()) m' => ∃ H', MsStep cfg.R_env R0 H H' ∧
          invR H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 128 m' ∧
          (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE)) (fun _ _ _ _ => False) ∧
       ΓPlain "lk_tc_ensure_sort_core" t3 t1 (tcRaw, pSort, 0#64, ()) mRawExt
        (fun (r, ()) m' => ∃ H', MsStep cfg.R_env R0 H H' ∧
          invR H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 128 m' ∧
          (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE))) (fun _ _ _ _ => False)) ∧
      (ΓModeV "lk_tc_check" t3 t1 (tcRaw, pSort, 1#64, ()) mRawExt
        (fun (r, ()) m' => ∃ H', MsStep cfg.R_env R0 H H' ∧
          invR H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 128 m' ∧
          (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE)) (fun _ _ _ _ => False) ∧
       ΓModeV "lk_tc_ensure_sort" t3 t1 (tcRaw, pSort, 0#64, ()) mRawExt
        (fun (r, ()) m' => ∃ H', MsStep cfg.R_env R0 H H' ∧
          invR H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 128 m' ∧
          (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE))) (fun _ _ _ _ => False) ∧
       ΓModeV "lk_tc_is_prop" t2 [i32] (tcRaw, pSort, ()) mRawExt
        (fun (_, ()) m' => ∃ H', MsStep cfg.R_env R0 H H' ∧
          invR H' R0 AllocMap.empty emp 0 128 m') (fun _ _ _ _ => False) ∧
       ΓModeV "lk_tc_is_def_eq" t3 [i32] (tcRaw, pSort, pSort, ()) mRawExt
        (fun (_, ()) m' => ∃ H', MsStep cfg.R_env R0 H H' ∧
          invR H' R0 AllocMap.empty emp 0 128 m') (fun _ _ _ _ => False) ∧
       ΓModeV "lk_tc_whnf" t2 t1 (tcRaw, pSort, ()) mRawExt
        (fun (r, ()) m' => ∃ H', MsStep cfg.R_env R0 H H' ∧
          invR H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 128 m' ∧
          (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE)) (fun _ _ _ _ => False) ∧
       ΓModeV "lk_tc_infer" t2 t1 (tcRaw, pSort, ()) mRawExt
        (fun (r, ()) m' => ∃ H', MsStep cfg.R_env R0 H H' ∧
          invR H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 128 m' ∧
          (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE)) (fun _ _ _ _ => False) ∧
       ΓModeV "lk_tc_ensure_sort_core" t3 t1 (tcRaw, pSort, 0#64, ()) mRawExt
        (fun (r, ()) m' => ∃ H', MsStep cfg.R_env R0 H H' ∧
          invR H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 128 m' ∧
          (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE))) (fun _ _ _ _ => False)) := by
  refine ⟨lkSfV2TcX64Plain_budget_sound_fl128_ok (Nat.le_refl 128),
    lkSfV2TcX64_budget_sound_fl128_ok (Nat.le_refl 128), ?_⟩
  obtain ⟨_, _, tcRaw, pSort, extBuf, H, mRawExt, htc8Ne, htc0, hRawSome, hLiveSort, hInvClean,
      _⟩ := sfTcBudgetStepMemSafe_m0_8MiB_rawExt_zero_hyp_witness
  let cfg : SfTcMemSafeCfg :=
    { tc := tcRaw, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP
      envVer := 0#64, hooks := 0#64, defSafety := 0#32, natMax := 1024#64, M := 0
      R_env := rcUnit 1#64, lkenv := lkEnvEmpty
      tc8Ne := htc8Ne, rtNe := by decide, envPNe := by decide, natMaxLt := by decide
      mGe := Or.inl rfl
      recArityLt := fun _ _ h => by simp [LkEnv.find?, lkEnvEmpty] at h }
  let rawBase : AllocMap := AllocMap.empty.insert tcRaw 128
  let extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop :=
    fun H0 R_ext A_ext mExt =>
      R_ext = rcUnit pSort ∧ A_ext = AllocMap.empty.insert extBuf 32 ∧
      LiveExprIn H0 pSort (.sort .zero) ∧
      (region extBuf 32 ⋆ region (tcRaw + 120#64) 8) mExt
  let R0 := rcUnit pSort
  have hLiveLp : LiveLpsIn H 1#64 [] := rfl
  have hReachSort : RcReachMs cfg.R_env R0 H pSort :=
    TwoZoneReach.root (by dsimp only [rcSupp, rcFull, R0, rcUnit]; simp)
  have hReachLp : HeapReach H (rcSupp cfg.R_env) 1#64 :=
    TwoZoneReach.root (by dsimp only [rcSupp, cfg, rcUnit]; simp)
  have hExtMono : ∀ {Ha Hb Ra Aa ma}, LkHeapLeOn (HeapReach Ha (rcSupp Ra)) Ha Hb →
      extInv Ha Ra Aa ma → extInv Hb Ra Aa ma := by
    rintro Ha Hb Ra Aa ma hle ⟨rfl, rfl, hlive, hmext⟩
    exact ⟨rfl, rfl, liveExprIn_mono_on hle (heapClosed_reach Ha _)
      (TwoZoneReach.root (by simp [rcSupp, rcUnit])) hlive, hmext⟩
  have hExtFramed : ∀ {Ha Ra Aa ma}, extInv Ha Ra Aa ma → LkExtFramed Aa (Eq ma) := by
    rintro Ha Ra Aa ma ⟨_, rfl, _, hmext⟩ q c hqc m' hm'
    subst hm'
    by_cases hqe : q = extBuf
    · subst hqe
      obtain ⟨m1, m2, rfl, _, ⟨bs, hlen, rfl⟩, _⟩ := sep_iff.mp hmext
      rw [union_eq, mem_union_iff]
      exact Or.inl ((mem_At_iff bs _ _).mpr ⟨0, by omega, by simp⟩)
    · simp [AllocMap.insert, AllocMap.empty, hqe] at hqc
  have hP := lkSfV2TcX64Plain_memSafe_7entries_fl128_rawExt cfg rawBase extInv
    hExtMono hExtFramed sfMissCodeSpecEnv rfl rfl (Env.le_refl _) (Nat.le_refl 128)
  have hV := lkSfV2TcX64_memSafe_7entries_fl128_rawExt cfg rawBase extInv
    hExtMono hExtFramed sfMissCodeSpecEnv rfl (Env.le_refl _) (fun h => absurd rfl h)
    (Nat.le_refl 128)
  refine ⟨tcRaw, pSort, extBuf, H, mRawExt, htc8Ne, htc0, hRawSome, hLiveSort, hInvClean,
    ⟨hP.1 (Nat.le_refl 128) hInvClean hLiveSort hReachSort hLiveLp hReachLp
      (fun _ H' _ hst hm' hr => ⟨H', hst, hm', hr⟩),
     hP.2.1 (Nat.le_refl 128) hInvClean hLiveSort hReachSort (Or.inl rfl) (Or.inl rfl)
      (fun _ H' _ hst hm' hr => ⟨H', hst, hm', hr⟩),
     hP.2.2.1 (Nat.le_refl 128) hInvClean hLiveSort hReachSort
      (fun _ H' _ hst hm' _ => ⟨H', hst, hm'⟩),
     hP.2.2.2.1 (Nat.le_refl 128) hInvClean hLiveSort hReachSort hLiveSort hReachSort
      (fun _ H' _ hst hm' => ⟨H', hst, hm'⟩),
     hP.2.2.2.2.1 (Nat.le_refl 128) hInvClean hLiveSort hReachSort
      (fun _ H' _ hst hm' hr => ⟨H', hst, hm', hr⟩),
     hP.2.2.2.2.2.1 (Nat.le_refl 128) hInvClean hLiveSort hReachSort
      (fun _ H' _ hst hm' hr => ⟨H', hst, hm', fun hne => let ⟨_, _, _, hrE⟩ := hr hne; hrE⟩),
     hP.2.2.2.2.2.2 (Nat.le_refl 128) hInvClean hLiveSort hReachSort (Or.inl rfl) (Or.inl rfl)
      (fun _ H' _ hst hm' hr => ⟨H', hst, hm', hr⟩)⟩,
    ⟨hV.1 (Nat.le_refl 128) hInvClean hLiveSort hReachSort hLiveLp hReachLp
      (fun _ H' _ hst hm' hr => ⟨H', hst, hm', hr⟩),
     hV.2.1 (Nat.le_refl 128) hInvClean hLiveSort hReachSort (Or.inl rfl) (Or.inl rfl)
      (fun _ H' _ hst hm' hr => ⟨H', hst, hm', hr⟩),
     hV.2.2.1 (Nat.le_refl 128) hInvClean hLiveSort hReachSort
      (fun _ H' _ hst hm' _ => ⟨H', hst, hm'⟩),
     hV.2.2.2.1 (Nat.le_refl 128) hInvClean hLiveSort hReachSort hLiveSort hReachSort
      (fun _ H' _ hst hm' => ⟨H', hst, hm'⟩),
     hV.2.2.2.2.1 (Nat.le_refl 128) hInvClean hLiveSort hReachSort
      (fun _ H' _ hst hm' hr => ⟨H', hst, hm', hr⟩),
     hV.2.2.2.2.2.1 (Nat.le_refl 128) hInvClean hLiveSort hReachSort
      (fun _ H' _ hst hm' hr => ⟨H', hst, hm', fun hne => let ⟨_, _, _, hrE⟩ := hr hne; hrE⟩),
     hV.2.2.2.2.2.2 (Nat.le_refl 128) hInvClean hLiveSort hReachSort (Or.inl rfl) (Or.inl rfl)
      (fun _ H' _ hst hm' hr => ⟨H', hst, hm', hr⟩)⟩⟩

/-! ## 3. Compile-Time `0`-Hyp (`isForall = false`) & `<= std3` Axiom Hygiene Guards -/

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  for nm in [``lkSfV2TcX64_budget8M_zero_hyp_witness,
      ``lkSfV2TcX64_m0_rawExt_8M_zero_hyp_witness] do
    let some info := env.find? nm | throwError "missing {nm}"
    if info.type.isForall then
      throwError "{nm} must be 0-hypothesis (`isForall = false`), got: {info.type}"

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms
  [``lkSfV2TcX64_budget8M_zero_hyp_witness,
   ``lkSfV2TcX64_m0_rawExt_8M_zero_hyp_witness]

#assert_std3 lkSfV2TcX64_budget8M_zero_hyp_witness
#assert_std3 lkSfV2TcX64_m0_rawExt_8M_zero_hyp_witness

end LeanQbeTest.T.Lk4fSfV2X64TcBudgetTest
