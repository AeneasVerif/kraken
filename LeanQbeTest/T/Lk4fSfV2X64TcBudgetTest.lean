/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL2Api
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepMemSafeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepMemSafeTop
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepMemSafeWitness
import LeanQbe.T.Native.Std3Guard
import LeanQbeTest.T.Lk4fSingleFileSoundCommon
import LeanQbeTest.T.Lk4fSfV2X64TcPlan
import LeanQbeTest.T.Lk4fSfV2X64TcFlat
import LeanQbeTest.T.Lk4fSfV2X64TcCert
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# X64 SingleFile V2 8 MiB Layer-2 TC `SfL2BudgetApi` & `MR 118` Instantiation at `M = 0, fl ≤ 128`
(`Lk4fSfV2X64TcBudgetTest`)

Strictly X64-isolated (`checkEnvNoArm`), leaf test (`0` `public import`s per `[M6]`), `<= std3`,
`100%` direct `#assert_std3` + `checkAllowedAxioms`, `0` `sorry`, `0` `maxHeartbeats`, ZERO new
open hypothesis `structure`s or `abbrev .*Hyp` wrappers:

1. **`SfL2BudgetApi` on BOTH 8 MiB Compiled x86-64 Layer-2 TC Certs (`t_kernel_rfl`):**
   - `lkSfV2TcX64PlainBudgetApi` (`stepCost = 1024`, `minFloor = 4096`, `maxB = 3_670_016`)
     directly on `lkSfV2TcX64PlainSccCert.sem` (`bound ≤ 3_932_160`, ext `1280`/`1536`).
   - `lkSfV2TcX64BudgetApi` (`stepCost = 1024`, `minFloor = 4_194_304`, `maxB = 7_864_320`)
     directly on `lkSfV2TcX64SccCert.sem` (`bound ≤ 8_126_464`, ext `1280`/`4_063_232`).
   - Both share the EXACT SAME x86-64 machine code (`lkSfV2TcX64PlainSccCert_code_eq_tc`) and
     satisfy `noBareRelLabelProg lkSfV2TcX64AllCode = true`.
2. **Direct `MR 118` (`lkTcFullMemSafe_budgetApi`) All-7 TC Entry Proofs at `M = 0, fl ≤ 128`:**
   - Pass-1 Plain: `4096 + 26 * (128 + 1) * 1024 = 3_438_592 ≤ 3_670_016`
     (`lkSfV2TcX64Plain_memSafe_7entries_fl128`).
   - Pass-2 Mode-V: `4_194_304 + 26 * (128 + 1) * 1024 = 7_628_800 ≤ 7_864_320`
     (`lkSfV2TcX64_memSafe_7entries_fl128`).
   - Proves ALL `7` top-level TC entry points (`check`, `ensure_sort`, `is_prop`, `is_def_eq`,
     `whnf`, `infer`, `ensure_sort_core`) directly in real compiled x86-64
     `lkSfV2TcX64{Plain,}SccCert.sem` with ZERO `Env.ofModuleRec` and ZERO open structures.
3. **Closed `MR 115` + `MR 118` `153/153` Lower-Op Lifting & `0`-Hyp Concrete `Mem 64` Witness:**
   - `lkSfV2TcX64Plain_mpzBoundLe_lowerOps` (`9_216 ≤ 3_670_016`) and
     `lkSfV2TcX64_mpzBoundLe_lowerOps` (`4_199_424 ≤ 7_864_320`) lift ALL `153/153` zero-mock
     compiled ops of `sfMpzBoundLe_lowerOps_compiled` directly onto BOTH real compiled x86-64
     certs via `sfMpzBoundLe_lowerOps_semAt`.
   - `lkSfV2TcX64_budget8M_zero_hyp_witness` (compile-time `#eval` verified `isForall = false`)
     unites both `SfL2BudgetApi`s, exact `fl = 128` arithmetic, and live execution of Layer-2
     compiled `lk_tc_sync_env` and `lk_tc_unfold_definition` on concrete `Mem 64` inside BOTH
     `lkSfV2TcX64PlainSccCert.sem` and `lkSfV2TcX64SccCert.sem` over
     `sfMpzBoundLeCompiledEnv sfMissCodeSpecEnv`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV2X64TcBudgetTest

open _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Amd64
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore (t1 t2 t3)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec (lkTcFullRecMod)
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL2Api
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv (sfMissCodeSpecEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp (lkEnvEmpty)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase (rcUnit)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpWitness
  (sfuWitRt sfuWitSt sfuWitTc sfuWitEnvP)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase (LkLiveObjAtH)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpWitness (sfAsmPropPiExpr)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3a
  (SfMemSafeAccelReachErrZeroOk)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeReach
  (SfTcMemSafeInvAtMemReachClean)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepMemSafeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepMemSafeTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepMemSafeWitness
  (sfTcBudgetStepMemSafe_zero_hyp_witness)
open LeanQbeTest.T.Lk4fSingleFileCommon
open LeanQbeTest.T.Lk4fSingleFileSoundCommon
open LeanQbeTest.T.Lk4fSfV2X64TcPlan
open LeanQbeTest.T.Lk4fSfV2X64TcFlat
open LeanQbeTest.T.Lk4fSfV2X64TcCert

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV2X64TcBudgetTest"

/-! ## 1. 8 MiB Layer-2 x86-64 `SfL2BudgetApi` Proofs (`Plain` & `Mode-V`) -/

private theorem lkSfV2TcX64_tcSccNames_eq :
    (sccOrder lkSfTcEngine_fns).flatten.map Fn.name = lkSfTcSccFnNamesLit := by
  rw [← lkSfV2TcX64BudgetMod_fns_scc_eq, lkSfV2TcX64BudgetMod_fns_flat_eq, List.map_map]
  t_kernel_rfl

/-- Kernel-verified per-chunk budget check for Pass-1 Plain 8 MiB Layer-2 x86-64 TC cert
(`stepCost = 1024`, `minFloor = 4096`, `maxB = 3_670_016`). -/
theorem lkSfV2TcX64PlainSccCert_chunks_budgetOk :
    lkSfV2TcX64PlainSccCert.chunks.all (chunkTablesBudgetOk 1024 4096 3670016) = true := by
  t_kernel_rfl

/-- Kernel-verified per-chunk budget check for Pass-2 Mode-V 8 MiB Layer-2 x86-64 TC cert
(`stepCost = 1024`, `minFloor = 4_194_304`, `maxB = 7_864_320`). -/
theorem lkSfV2TcX64SccCert_chunks_budgetOk :
    lkSfV2TcX64SccCert.chunks.all (chunkTablesBudgetOk 1024 4194304 7864320) = true := by
  t_kernel_rfl

/-- Pass-1 Plain 8 MiB `SfL2BudgetApi` (`stepCost = 1024`, `minFloor = 4096`, `maxB = 3_670_016`)
directly on the real compiled x86-64 `lkSfV2TcX64PlainSccCert.sem`. -/
theorem lkSfV2TcX64PlainBudgetApi :
    SfL2BudgetApi (fun Γ₀ => lkSfV2TcX64PlainSccCert.sem Γ₀) lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) 1024 4096 3670016
      (fun Γ₀ k => semChunksTablesAt 3670016 (lkSfTcEngineSccMod.externs.map Extern.sig) Γ₀ k
        lkSfV2TcX64PlainSccCert.chunks) :=
  sfL2BudgetApi_of_sccPerm lkSfV2TcX64PlainBudgetMod_fns_scc_eq lkSfV2TcX64_tcSccNames_eq
    (sfL2BudgetApi_of_linkedCertSccTables lkSfV2TcX64PlainSccCert
      lkSfV2TcX64PlainSccCert_chunks_budgetOk
      (lkSfV2TcX64PlainBudgetMod_fns_scc_eq ▸
        lkSfTcEngine_scc_names_nodup_of lkSfV2TcX64_tcSccNames_eq)
      (lkSfV2TcX64PlainBudgetMod_fns_scc_eq ▸
        lkSfTcEngine_scc_disj_ext_of lkSfV2TcX64_tcSccNames_eq)
      (fun f hf => lkSfTcEngine_fns_wf f
        (mem_of_mem_flatten_sccOrder_sf (lkSfV2TcX64PlainBudgetMod_fns_scc_eq ▸ hf))))

/-- Pass-2 Mode-V 8 MiB `SfL2BudgetApi` (`stepCost = 1024`, `minFloor = 4_194_304`,
`maxB = 7_864_320`) directly on the real compiled x86-64 `lkSfV2TcX64SccCert.sem`. -/
theorem lkSfV2TcX64BudgetApi :
    SfL2BudgetApi (fun Γ₀ => lkSfV2TcX64SccCert.sem Γ₀) lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) 1024 4194304 7864320
      (fun Γ₀ k => semChunksTablesAt 7864320 (lkSfTcEngineSccMod.externs.map Extern.sig) Γ₀ k
        lkSfV2TcX64SccCert.chunks) :=
  sfL2BudgetApi_of_sccPerm lkSfV2TcX64BudgetMod_fns_scc_eq lkSfV2TcX64_tcSccNames_eq
    (sfL2BudgetApi_of_linkedCertSccTables lkSfV2TcX64SccCert lkSfV2TcX64SccCert_chunks_budgetOk
      (lkSfV2TcX64BudgetMod_fns_scc_eq ▸
        lkSfTcEngine_scc_names_nodup_of lkSfV2TcX64_tcSccNames_eq)
      (lkSfV2TcX64BudgetMod_fns_scc_eq ▸
        lkSfTcEngine_scc_disj_ext_of lkSfV2TcX64_tcSccNames_eq)
      (fun f hf => lkSfTcEngine_fns_wf f
        (mem_of_mem_flatten_sccOrder_sf (lkSfV2TcX64BudgetMod_fns_scc_eq ▸ hf))))

/-! ## 2. Direct `MR 118` (`lkTcFullMemSafe_budgetApi`) at `M = 0, fl ≤ 128` on 8 MiB X64 Certs -/

/-- Exact Pass-1 Plain 8 MiB budget check for ALL `fl ≤ 128` at `M = 0`
(`tcMemSafeDagConst 0 = 26`): `4096 + 26 * 129 * 1024 = 3_438_592 ≤ 3_670_016`. -/
theorem lkSfV2TcX64Plain_budget_fl128_ok {fl : Nat} (hfl : fl ≤ 128) :
    4096 + tcMemSafeDagConst 0 * (fl + 1) * 1024 ≤ 3670016 := by
  unfold tcMemSafeDagConst; omega

/-- Exact Pass-2 Mode-V 8 MiB budget check for ALL `fl ≤ 128` at `M = 0`
(`tcMemSafeDagConst 0 = 26`): `4_194_304 + 26 * 129 * 1024 = 7_628_800 ≤ 7_864_320`. -/
theorem lkSfV2TcX64_budget_fl128_ok {fl : Nat} (hfl : fl ≤ 128) :
    4194304 + tcMemSafeDagConst 0 * (fl + 1) * 1024 ≤ 7864320 := by
  unfold tcMemSafeDagConst; omega

/-- **Pass-1 Plain Real Compiled x86-64 All-7 TC Entry Total Memory Safety at `M = 0, fl ≤ 128`:**
directly instantiates `MR 118`'s `lkTcFullMemSafe_budgetApi` on `lkSfV2TcX64PlainSccCert.sem`
(`stepCost = 1024`, `minFloor = 4096`, `maxB = 3_670_016`), proving ALL `7` top-level TC entry
points (`check`, `ensure_sort`, `is_prop`, `is_def_eq`, `whnf`, `infer`, `ensure_sort_core`) hold
DIRECTLY in compiled x86-64 `lkSfV2TcX64PlainSccCert.sem Γ₀` with ZERO `Env.ofModuleRec` and ZERO
open structures! -/
theorem lkSfV2TcX64Plain_memSafe_7entries_fl128
    {R_env rt pool st tc invMs Γext Γ₀}
    (hs : TcMemSafeLower R_env rt pool st tc 0 invMs Γext)
    {dExt : Nat} (hdExt : dExt ≤ tcMemSafeL2ExtDepth)
    (hExtLift : ∀ (k : Nat), 4096 + dExt * 1024 ≤ k → k ≤ 3670016 →
      ∀ ex ∈ lkTcFullRecMod.externs, ∀ xs m Q X,
        Γext ex.name ex.as ex.rs xs m Q X →
        semChunksTablesAt 3670016 (lkSfTcEngineSccMod.externs.map Extern.sig) Γ₀ k
          lkSfV2TcX64PlainSccCert.chunks ex.name ex.as ex.rs xs m Q X)
    {fl : Nat} (hfl : fl ≤ 128) :
    (∀ {H R A F d k e lp eE lps m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs R_env R H e →
      LiveLpsIn H lp lps → HeapReach H (rcSupp R_env) lp →
      (∀ r H' m', MsStep R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
      lkSfV2TcX64PlainSccCert.sem Γ₀ "lk_tc_check" t3 t1 (tc, e, lp, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e s eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs R_env R H e →
      LkLiveObjAtH H s → (s = 0#64 ∨ RcReachMs R_env R H s) →
      (∀ r H' m', MsStep R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) → Q (r, ()) m') →
      lkSfV2TcX64PlainSccCert.sem Γ₀ "lk_tc_ensure_sort" t3 t1 (tc, e, s, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs R_env R H e →
      (∀ res H' m', MsStep R_env R H H' → invMs H' R A F d k m' →
        (res ≠ 2#32 → ∃ k' < k, invMs H' R A F d k' m') → Q (res, ()) m') →
      lkSfV2TcX64PlainSccCert.sem Γ₀ "lk_tc_is_prop" t2 [i32] (tc, e, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k t s tE sE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H t tE → RcReachMs R_env R H t →
      LiveExprIn H s sE → RcReachMs R_env R H s →
      (∀ res H' m', MsStep R_env R H H' → invMs H' R A F d k m' → Q (res, ()) m') →
      lkSfV2TcX64PlainSccCert.sem Γ₀ "lk_tc_is_def_eq" t3 [i32] (tc, t, s, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs R_env R H e →
      (∀ r H' m', MsStep R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
      lkSfV2TcX64PlainSccCert.sem Γ₀ "lk_tc_whnf" t2 t1 (tc, e, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs R_env R H e →
      (∀ r H' m', MsStep R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ k' < k, invMs H' (rcAdd1 R r) A F d k' m' ∧
          ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
      lkSfV2TcX64PlainSccCert.sem Γ₀ "lk_tc_infer" t2 t1 (tc, e, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e s eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs R_env R H e →
      LkLiveObjAtH H s → (s = 0#64 ∨ RcReachMs R_env R H s) →
      (∀ r H' m', MsStep R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) → Q (r, ()) m') →
      lkSfV2TcX64PlainSccCert.sem Γ₀ "lk_tc_ensure_sort_core" t3 t1 (tc, e, s, ()) m Q
        (fun _ _ _ _ => False)) :=
  lkTcFullMemSafe_budgetApi lkSfV2TcX64PlainBudgetApi lkTcFullRecMod_fns_sub_lkSfTcEngineSccMod
    hs hdExt hExtLift (lkSfV2TcX64Plain_budget_fl128_ok hfl)

/-- **Pass-2 Mode-V Real Compiled x86-64 All-7 TC Entry Total Memory Safety at `M = 0, fl ≤ 128`:**
directly instantiates `MR 118`'s `lkTcFullMemSafe_budgetApi` on `lkSfV2TcX64SccCert.sem`
(`stepCost = 1024`, `minFloor = 4_194_304`, `maxB = 7_864_320`), proving ALL `7` top-level TC entry
points hold DIRECTLY in compiled x86-64 `lkSfV2TcX64SccCert.sem Γ₀` with ZERO `Env.ofModuleRec`
and ZERO open structures! -/
theorem lkSfV2TcX64_memSafe_7entries_fl128
    {R_env rt pool st tc invMs Γext Γ₀}
    (hs : TcMemSafeLower R_env rt pool st tc 0 invMs Γext)
    {dExt : Nat} (hdExt : dExt ≤ tcMemSafeL2ExtDepth)
    (hExtLift : ∀ (k : Nat), 4194304 + dExt * 1024 ≤ k → k ≤ 7864320 →
      ∀ ex ∈ lkTcFullRecMod.externs, ∀ xs m Q X,
        Γext ex.name ex.as ex.rs xs m Q X →
        semChunksTablesAt 7864320 (lkSfTcEngineSccMod.externs.map Extern.sig) Γ₀ k
          lkSfV2TcX64SccCert.chunks ex.name ex.as ex.rs xs m Q X)
    {fl : Nat} (hfl : fl ≤ 128) :
    (∀ {H R A F d k e lp eE lps m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs R_env R H e →
      LiveLpsIn H lp lps → HeapReach H (rcSupp R_env) lp →
      (∀ r H' m', MsStep R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
      lkSfV2TcX64SccCert.sem Γ₀ "lk_tc_check" t3 t1 (tc, e, lp, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e s eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs R_env R H e →
      LkLiveObjAtH H s → (s = 0#64 ∨ RcReachMs R_env R H s) →
      (∀ r H' m', MsStep R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) → Q (r, ()) m') →
      lkSfV2TcX64SccCert.sem Γ₀ "lk_tc_ensure_sort" t3 t1 (tc, e, s, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs R_env R H e →
      (∀ res H' m', MsStep R_env R H H' → invMs H' R A F d k m' →
        (res ≠ 2#32 → ∃ k' < k, invMs H' R A F d k' m') → Q (res, ()) m') →
      lkSfV2TcX64SccCert.sem Γ₀ "lk_tc_is_prop" t2 [i32] (tc, e, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k t s tE sE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H t tE → RcReachMs R_env R H t →
      LiveExprIn H s sE → RcReachMs R_env R H s →
      (∀ res H' m', MsStep R_env R H H' → invMs H' R A F d k m' → Q (res, ()) m') →
      lkSfV2TcX64SccCert.sem Γ₀ "lk_tc_is_def_eq" t3 [i32] (tc, t, s, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs R_env R H e →
      (∀ r H' m', MsStep R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
      lkSfV2TcX64SccCert.sem Γ₀ "lk_tc_whnf" t2 t1 (tc, e, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs R_env R H e →
      (∀ r H' m', MsStep R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ k' < k, invMs H' (rcAdd1 R r) A F d k' m' ∧
          ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
      lkSfV2TcX64SccCert.sem Γ₀ "lk_tc_infer" t2 t1 (tc, e, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e s eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs R_env R H e →
      LkLiveObjAtH H s → (s = 0#64 ∨ RcReachMs R_env R H s) →
      (∀ r H' m', MsStep R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) → Q (r, ()) m') →
      lkSfV2TcX64SccCert.sem Γ₀ "lk_tc_ensure_sort_core" t3 t1 (tc, e, s, ()) m Q
        (fun _ _ _ _ => False)) :=
  lkTcFullMemSafe_budgetApi lkSfV2TcX64BudgetApi lkTcFullRecMod_fns_sub_lkSfTcEngineSccMod
    hs hdExt hExtLift (lkSfV2TcX64_budget_fl128_ok hfl)

/-! ## 3. Closed `MR 115` + `MR 118` `153/153` Lower-Op Lifting onto 8 MiB X64 Certs -/

/-- All `153/153` zero-mock compiled `MR 115` lower ops lifted onto real compiled x86-64 Pass-1
Plain `lkSfV2TcX64PlainSccCert.chunks` at `4096 + 5 * 1024 = 9_216 ≤ 3_670_016`. -/
theorem lkSfV2TcX64Plain_mpzBoundLe_lowerOps
    (cfg : SfTcMemSafeCfg) (Ψ : CodeSpecEnv) {Γ₀ : Env}
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    (hAcc : cfg.hooks ≠ 0#64 → SfMemSafeAccelReachErrZeroOk cfg Ψ) :
    TcMemSafeLower cfg.R_env cfg.rt cfg.pool cfg.st cfg.tc cfg.M
      (SfTcMemSafeInvAtMemReachClean cfg Ψ)
      (semChunksTablesAt 3670016 (lkSfTcEngineSccMod.externs.map Extern.sig) Γ₀
        (4096 + tcMemSafeL2ExtDepth * 1024) lkSfV2TcX64PlainSccCert.chunks) :=
  sfMpzBoundLe_lowerOps_semAt lkSfV2TcX64PlainBudgetApi cfg Ψ hΓ₀ hAcc (by decide)

/-- All `153/153` zero-mock compiled `MR 115` lower ops lifted onto real compiled x86-64 Pass-2
Mode-V `lkSfV2TcX64SccCert.chunks` at `4_194_304 + 5 * 1024 = 4_199_424 ≤ 7_864_320`. -/
theorem lkSfV2TcX64_mpzBoundLe_lowerOps
    (cfg : SfTcMemSafeCfg) (Ψ : CodeSpecEnv) {Γ₀ : Env}
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    (hAcc : cfg.hooks ≠ 0#64 → SfMemSafeAccelReachErrZeroOk cfg Ψ) :
    TcMemSafeLower cfg.R_env cfg.rt cfg.pool cfg.st cfg.tc cfg.M
      (SfTcMemSafeInvAtMemReachClean cfg Ψ)
      (semChunksTablesAt 7864320 (lkSfTcEngineSccMod.externs.map Extern.sig) Γ₀
        (4194304 + tcMemSafeL2ExtDepth * 1024) lkSfV2TcX64SccCert.chunks) :=
  sfMpzBoundLe_lowerOps_semAt lkSfV2TcX64BudgetApi cfg Ψ hΓ₀ hAcc (by decide)

/-! ## 4. Compile-Time Verified `0`-Hyp (`isForall = false`) Concrete `Mem 64` Witness -/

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
          mGe := Nat.le_refl _, recArityLt := fun _ _ h => by simp [LkEnv.find?, lkEnvEmpty] at h }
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
      mGe := Nat.le_refl _, recArityLt := fun _ _ h => by simp [LkEnv.find?, lkEnvEmpty] at h }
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

/-! ## 5. Compile-Time `0`-Hyp (`isForall = false`) & `<= std3` Axiom Hygiene Guards -/

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let nm := ``lkSfV2TcX64_budget8M_zero_hyp_witness
  let some info := env.find? nm | throwError "missing {nm}"
  if info.type.isForall then
    throwError "{nm} must be 0-hypothesis (`isForall = false`), got: {info.type}"

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms
  [``lkSfV2TcX64PlainSccCert_chunks_budgetOk,
   ``lkSfV2TcX64SccCert_chunks_budgetOk,
   ``lkSfV2TcX64PlainBudgetApi,
   ``lkSfV2TcX64BudgetApi,
   ``lkSfV2TcX64Plain_budget_fl128_ok,
   ``lkSfV2TcX64_budget_fl128_ok,
   ``lkSfV2TcX64Plain_memSafe_7entries_fl128,
   ``lkSfV2TcX64_memSafe_7entries_fl128,
   ``lkSfV2TcX64Plain_mpzBoundLe_lowerOps,
   ``lkSfV2TcX64_mpzBoundLe_lowerOps,
   ``lkSfV2TcX64_budget8M_zero_hyp_witness]

#assert_std3 lkSfV2TcX64PlainSccCert_chunks_budgetOk
#assert_std3 lkSfV2TcX64SccCert_chunks_budgetOk
#assert_std3 lkSfV2TcX64PlainBudgetApi
#assert_std3 lkSfV2TcX64BudgetApi
#assert_std3 lkSfV2TcX64Plain_budget_fl128_ok
#assert_std3 lkSfV2TcX64_budget_fl128_ok
#assert_std3 lkSfV2TcX64Plain_memSafe_7entries_fl128
#assert_std3 lkSfV2TcX64_memSafe_7entries_fl128
#assert_std3 lkSfV2TcX64Plain_mpzBoundLe_lowerOps
#assert_std3 lkSfV2TcX64_mpzBoundLe_lowerOps
#assert_std3 lkSfV2TcX64_budget8M_zero_hyp_witness

end LeanQbeTest.T.Lk4fSfV2X64TcBudgetTest
