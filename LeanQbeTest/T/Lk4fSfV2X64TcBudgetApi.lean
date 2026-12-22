/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepMemSafeTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundBase
public import LeanQbeTest.T.Lk4fSfV2X64TcCert
import LeanQbe.T.Native.Std3Guard
import LeanQbeTest.T.Lk4fSingleFileSoundCommon
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# X64 SingleFile V2 8 MiB Layer-2 TC `SfL2BudgetApi`, `MR 123`, & `MR 128` Public API
(`Lk4fSfV2X64TcBudgetApi`)

Strictly X64-isolated (`checkEnvNoArm`), `<= std3`, `100%` direct `#assert_std3` +
`checkAllowedAxioms`, `0` `sorry`, `0` `maxHeartbeats`, ZERO new open hypothesis `structure`s
or `abbrev .*Hyp` wrappers. Reusable public API for Phase 4 and leaf tests:

1. **8 MiB Compiled x86-64 Layer-2 TC `SfL2BudgetApi` (`t_kernel_rfl`):**
   - `lkSfV2TcX64PlainBudgetApi` (`stepCost = 1024`, `minFloor = 4096`, `maxB = 3_670_016`)
     directly on `lkSfV2TcX64PlainSccCert.sem` (`bound ≤ 3_932_160`, ext `1280`/`1536`).
   - `lkSfV2TcX64BudgetApi` (`stepCost = 1024`, `minFloor = 4_194_304`, `maxB = 7_864_320`)
     directly on `lkSfV2TcX64SccCert.sem` (`bound ≤ 8_126_464`, ext `1280`/`4_063_232`).
2. **Exact `M = 0, fl ≤ 128` 8 MiB Budget Checks (`MR 118` Memory Safety & `MR 123` Soundness):**
   - `lkSfV2TcX64Plain_budget_fl128_ok` & `lkSfV2TcX64Plain_budget_sound_fl128_ok`:
     `4096 + 26 * (fl + 1) * 1024 ≤ 3_438_592 ≤ 3_670_016` (`tcMemSafeDagConst 0 =
     sfTcSoundBudgetC 0 = 26`).
   - `lkSfV2TcX64_budget_fl128_ok` & `lkSfV2TcX64_budget_sound_fl128_ok`:
     `4_194_304 + 26 * (fl + 1) * 1024 ≤ 7_628_800 ≤ 7_864_320`.
3. **Closed `MR 118` + `MR 128` (`_rawExt`) All-7 TC Entry Proofs at `M = 0, fl ≤ 128`:**
   - `lkSfV2TcX64Plain_memSafe_7entries_fl128` / `lkSfV2TcX64_memSafe_7entries_fl128` (generic
     `TcMemSafeLower` lifting directly onto both compiled 8 MiB x86-64 certs).
   - `lkSfV2TcX64Plain_mpzBoundLe_lowerOps{,_rawExt}` &
     `lkSfV2TcX64_mpzBoundLe_lowerOps{,_rawExt}` (`153/153` lower-op lifting at depth `5`).
   - `lkSfV2TcX64Plain_memSafe_7entries_fl128_rawExt` (Plain `cfg.hooks = 0#64`, `0` `hAcc`) &
     `lkSfV2TcX64_memSafe_7entries_fl128_rawExt` (Unified Plain + Mode-V): direct `MR 128`
     (`rawBase`, monotone framed `extInv`) all-7 TC entry proofs on BOTH real compiled 8 MiB
     x86-64 TC certs!
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV2X64TcBudgetApi

open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Amd64
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt (LkExtFramed)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore (t1 t2 t3)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec (lkTcFullRecMod)
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL2Api
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase (rcAdd1 rcSupp)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase (LkLiveObjAtH)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3a
  (SfMemSafeAccelReachErrZeroOk SfMemSafeAccelReachExtOk)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeReach
  (SfTcMemSafeInvAtMemReachClean SfTcMemSafeInvAtMemReachCleanEx)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepMemSafeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepMemSafeTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open LeanQbeTest.T.Lk4fSingleFileCommon
open LeanQbeTest.T.Lk4fSingleFileSoundCommon
open LeanQbeTest.T.Lk4fSfV2X64TcPlan
open LeanQbeTest.T.Lk4fSfV2X64TcFlat
open LeanQbeTest.T.Lk4fSfV2X64TcCert

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV2X64TcBudgetApi"

private theorem lkSfV2TcX64_tcSccNames_eq :
    (sccOrder lkSfTcEngine_fns).flatten.map Fn.name = lkSfTcSccFnNamesLit := by
  rw [← lkSfV2TcX64BudgetMod_fns_scc_eq, lkSfV2TcX64BudgetMod_fns_flat_eq, List.map_map]
  t_kernel_rfl

public section

/-! ## 1. 8 MiB Layer-2 x86-64 `SfL2BudgetApi` Proofs (`Plain` & `Mode-V`) -/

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

/-! ## 2. Exact `M = 0, fl ≤ 128` 8 MiB Budget Bounds (`MR 118` & `MR 123`) -/

/-- Exact Pass-1 Plain 8 MiB memory-safety budget check for ALL `fl ≤ 128` at `M = 0`
(`tcMemSafeDagConst 0 = 26`): `4096 + 26 * 129 * 1024 = 3_438_592 ≤ 3_670_016`. -/
theorem lkSfV2TcX64Plain_budget_fl128_ok {fl : Nat} (hfl : fl ≤ 128) :
    4096 + tcMemSafeDagConst 0 * (fl + 1) * 1024 ≤ 3670016 := by
  unfold tcMemSafeDagConst; omega

/-- Exact Pass-2 Mode-V 8 MiB memory-safety budget check for ALL `fl ≤ 128` at `M = 0`
(`tcMemSafeDagConst 0 = 26`): `4_194_304 + 26 * 129 * 1024 = 7_628_800 ≤ 7_864_320`. -/
theorem lkSfV2TcX64_budget_fl128_ok {fl : Nat} (hfl : fl ≤ 128) :
    4194304 + tcMemSafeDagConst 0 * (fl + 1) * 1024 ≤ 7864320 := by
  unfold tcMemSafeDagConst; omega

/-- Exact Pass-1 Plain 8 MiB CIC-soundness budget check (`MR 123`, `sfTcSoundBudgetC 0 = 26`)
for ALL `fl ≤ 128` at `M = 0`: `4096 + 26 * 129 * 1024 = 3_438_592 ≤ 3_670_016`. -/
theorem lkSfV2TcX64Plain_budget_sound_fl128_ok {fl : Nat} (hfl : fl ≤ 128) :
    4096 + sfTcSoundBudgetC 0 * (fl + 1) * 1024 ≤ 3670016 := by
  unfold sfTcSoundBudgetC; omega

/-- Exact Pass-2 Mode-V 8 MiB CIC-soundness budget check (`MR 123`, `sfTcSoundBudgetC 0 = 26`)
for ALL `fl ≤ 128` at `M = 0`: `4_194_304 + 26 * 129 * 1024 = 7_628_800 ≤ 7_864_320`. -/
theorem lkSfV2TcX64_budget_sound_fl128_ok {fl : Nat} (hfl : fl ≤ 128) :
    4194304 + sfTcSoundBudgetC 0 * (fl + 1) * 1024 ≤ 7864320 := by
  unfold sfTcSoundBudgetC; omega

/-! ## 3. Direct `MR 118` (`lkTcFullMemSafe_budgetApi`) at `M = 0, fl ≤ 128` on 8 MiB X64 Certs -/

/-- **Pass-1 Plain Real Compiled x86-64 All-7 TC Entry Total Memory Safety at `M = 0, fl ≤ 128`:**
directly instantiates `MR 118`'s `lkTcFullMemSafe_budgetApi` on `lkSfV2TcX64PlainSccCert.sem`
(`stepCost = 1024`, `minFloor = 4096`, `maxB = 3_670_016`). -/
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
(`stepCost = 1024`, `minFloor = 4_194_304`, `maxB = 7_864_320`). -/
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

/-! ## 4. Closed `MR 115` + `MR 128` (`_rawExt`) Lower-Op & All-7 Lifting on 8 MiB X64 Certs -/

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

/-- Parametric `MR 128` (`rawBase`, monotone framed `extInv`) `153/153` lower-op lifting onto
real compiled x86-64 Pass-1 Plain `lkSfV2TcX64PlainSccCert.chunks`. -/
theorem lkSfV2TcX64Plain_mpzBoundLe_lowerOps_rawExt
    (cfg : SfTcMemSafeCfg) (rawBase : AllocMap)
    (extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (Ψ : CodeSpecEnv) {Γ₀ : Env}
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    (hAcc : cfg.hooks ≠ 0#64 → SfMemSafeAccelReachExtOk cfg Ψ rawBase extInv) :
    TcMemSafeLower cfg.R_env cfg.rt cfg.pool cfg.st cfg.tc cfg.M
      (SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv)
      (semChunksTablesAt 3670016 (lkSfTcEngineSccMod.externs.map Extern.sig) Γ₀
        (4096 + tcMemSafeL2ExtDepth * 1024) lkSfV2TcX64PlainSccCert.chunks) :=
  sfMpzBoundLe_lowerOps_semAt_rawExt lkSfV2TcX64PlainBudgetApi cfg rawBase extInv
    (fun hle h => extMono hle h) (fun h => extFramed h) Ψ hΓ₀ hAcc (by decide)

/-- Parametric `MR 128` (`rawBase`, monotone framed `extInv`) `153/153` lower-op lifting onto
real compiled x86-64 Pass-2 Mode-V `lkSfV2TcX64SccCert.chunks`. -/
theorem lkSfV2TcX64_mpzBoundLe_lowerOps_rawExt
    (cfg : SfTcMemSafeCfg) (rawBase : AllocMap)
    (extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (Ψ : CodeSpecEnv) {Γ₀ : Env}
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    (hAcc : cfg.hooks ≠ 0#64 → SfMemSafeAccelReachExtOk cfg Ψ rawBase extInv) :
    TcMemSafeLower cfg.R_env cfg.rt cfg.pool cfg.st cfg.tc cfg.M
      (SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv)
      (semChunksTablesAt 7864320 (lkSfTcEngineSccMod.externs.map Extern.sig) Γ₀
        (4194304 + tcMemSafeL2ExtDepth * 1024) lkSfV2TcX64SccCert.chunks) :=
  sfMpzBoundLe_lowerOps_semAt_rawExt lkSfV2TcX64BudgetApi cfg rawBase extInv
    (fun hle h => extMono hle h) (fun h => extFramed h) Ψ hΓ₀ hAcc (by decide)

/-- **Pass-1 Plain `MR 128` (`_rawExt`) Real Compiled 8 MiB x86-64 All-7 TC Entry Theorem
(`M = 0, fl ≤ 128`, `cfg.hooks = 0#64`, `0` `hAcc`):**
directly instantiates `sfMpzBoundLe_budgetApi_plain_7entries_rawExt` onto
`lkSfV2TcX64PlainSccCert.sem` (`3_438_592 ≤ 3_670_016`) over arbitrary `(rawBase, extInv)`! -/
theorem lkSfV2TcX64Plain_memSafe_7entries_fl128_rawExt
    (cfg : SfTcMemSafeCfg) (rawBase : AllocMap)
    (extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (Ψ : CodeSpecEnv) {Γ₀ : Env}
    (hM0 : cfg.M = 0) (hPlain : cfg.hooks = 0#64)
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    {fl : Nat} (hfl : fl ≤ 128) :
    let invMs := SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv
    (∀ {H R A F d k e lp eE lps m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      LiveLpsIn H lp lps → HeapReach H (rcSupp cfg.R_env) lp →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
      lkSfV2TcX64PlainSccCert.sem Γ₀ "lk_tc_check" t3 t1 (cfg.tc, e, lp, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e s eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      LkLiveObjAtH H s → (s = 0#64 ∨ RcReachMs cfg.R_env R H s) →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) → Q (r, ()) m') →
      lkSfV2TcX64PlainSccCert.sem Γ₀ "lk_tc_ensure_sort" t3 t1 (cfg.tc, e, s, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      (∀ res H' m', MsStep cfg.R_env R H H' → invMs H' R A F d k m' →
        (res ≠ 2#32 → ∃ k' < k, invMs H' R A F d k' m') → Q (res, ()) m') →
      lkSfV2TcX64PlainSccCert.sem Γ₀ "lk_tc_is_prop" t2 [i32] (cfg.tc, e, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k t s tE sE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H t tE → RcReachMs cfg.R_env R H t →
      LiveExprIn H s sE → RcReachMs cfg.R_env R H s →
      (∀ res H' m', MsStep cfg.R_env R H H' → invMs H' R A F d k m' → Q (res, ()) m') →
      lkSfV2TcX64PlainSccCert.sem Γ₀ "lk_tc_is_def_eq" t3 [i32] (cfg.tc, t, s, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
      lkSfV2TcX64PlainSccCert.sem Γ₀ "lk_tc_whnf" t2 t1 (cfg.tc, e, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ k' < k, invMs H' (rcAdd1 R r) A F d k' m' ∧
          ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
      lkSfV2TcX64PlainSccCert.sem Γ₀ "lk_tc_infer" t2 t1 (cfg.tc, e, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e s eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      LkLiveObjAtH H s → (s = 0#64 ∨ RcReachMs cfg.R_env R H s) →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) → Q (r, ()) m') →
      lkSfV2TcX64PlainSccCert.sem Γ₀ "lk_tc_ensure_sort_core" t3 t1 (cfg.tc, e, s, ()) m Q
        (fun _ _ _ _ => False)) :=
  sfMpzBoundLe_budgetApi_plain_7entries_rawExt lkSfV2TcX64PlainBudgetApi cfg rawBase extInv
    (fun hle h => extMono hle h) (fun h => extFramed h) Ψ hPlain hΓ₀
    (hM0.symm ▸ lkSfV2TcX64Plain_budget_fl128_ok hfl)

/-- **Pass-2 Mode-V `MR 128` (`_rawExt`) Real Compiled 8 MiB x86-64 All-7 TC Entry Theorem
(`M = 0, fl ≤ 128`, Unified Plain + Mode-V):**
directly instantiates `sfMpzBoundLe_budgetApi_7entries_rawExt` onto
`lkSfV2TcX64SccCert.sem` (`7_628_800 ≤ 7_864_320`) over arbitrary `(rawBase, extInv)`! -/
theorem lkSfV2TcX64_memSafe_7entries_fl128_rawExt
    (cfg : SfTcMemSafeCfg) (rawBase : AllocMap)
    (extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (Ψ : CodeSpecEnv) {Γ₀ : Env}
    (hM0 : cfg.M = 0)
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    (hAcc : cfg.hooks ≠ 0#64 → SfMemSafeAccelReachExtOk cfg Ψ rawBase extInv)
    {fl : Nat} (hfl : fl ≤ 128) :
    let invMs := SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv
    (∀ {H R A F d k e lp eE lps m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      LiveLpsIn H lp lps → HeapReach H (rcSupp cfg.R_env) lp →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
      lkSfV2TcX64SccCert.sem Γ₀ "lk_tc_check" t3 t1 (cfg.tc, e, lp, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e s eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      LkLiveObjAtH H s → (s = 0#64 ∨ RcReachMs cfg.R_env R H s) →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) → Q (r, ()) m') →
      lkSfV2TcX64SccCert.sem Γ₀ "lk_tc_ensure_sort" t3 t1 (cfg.tc, e, s, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      (∀ res H' m', MsStep cfg.R_env R H H' → invMs H' R A F d k m' →
        (res ≠ 2#32 → ∃ k' < k, invMs H' R A F d k' m') → Q (res, ()) m') →
      lkSfV2TcX64SccCert.sem Γ₀ "lk_tc_is_prop" t2 [i32] (cfg.tc, e, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k t s tE sE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H t tE → RcReachMs cfg.R_env R H t →
      LiveExprIn H s sE → RcReachMs cfg.R_env R H s →
      (∀ res H' m', MsStep cfg.R_env R H H' → invMs H' R A F d k m' → Q (res, ()) m') →
      lkSfV2TcX64SccCert.sem Γ₀ "lk_tc_is_def_eq" t3 [i32] (cfg.tc, t, s, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
      lkSfV2TcX64SccCert.sem Γ₀ "lk_tc_whnf" t2 t1 (cfg.tc, e, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ k' < k, invMs H' (rcAdd1 R r) A F d k' m' ∧
          ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
      lkSfV2TcX64SccCert.sem Γ₀ "lk_tc_infer" t2 t1 (cfg.tc, e, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e s eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      LkLiveObjAtH H s → (s = 0#64 ∨ RcReachMs cfg.R_env R H s) →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) → Q (r, ()) m') →
      lkSfV2TcX64SccCert.sem Γ₀ "lk_tc_ensure_sort_core" t3 t1 (cfg.tc, e, s, ()) m Q
        (fun _ _ _ _ => False)) :=
  sfMpzBoundLe_budgetApi_7entries_rawExt lkSfV2TcX64BudgetApi cfg rawBase extInv
    (fun hle h => extMono hle h) (fun h => extFramed h) Ψ hΓ₀ hAcc
    (hM0.symm ▸ lkSfV2TcX64_budget_fl128_ok hfl)

end

/-! ## 5. `<= std3` Axiom Hygiene Guards (`100%` Direct `#assert_std3`) -/

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms
  [``lkSfV2TcX64PlainSccCert_chunks_budgetOk,
   ``lkSfV2TcX64SccCert_chunks_budgetOk,
   ``lkSfV2TcX64PlainBudgetApi,
   ``lkSfV2TcX64BudgetApi,
   ``lkSfV2TcX64Plain_budget_fl128_ok,
   ``lkSfV2TcX64_budget_fl128_ok,
   ``lkSfV2TcX64Plain_budget_sound_fl128_ok,
   ``lkSfV2TcX64_budget_sound_fl128_ok,
   ``lkSfV2TcX64Plain_memSafe_7entries_fl128,
   ``lkSfV2TcX64_memSafe_7entries_fl128,
   ``lkSfV2TcX64Plain_mpzBoundLe_lowerOps,
   ``lkSfV2TcX64_mpzBoundLe_lowerOps,
   ``lkSfV2TcX64Plain_mpzBoundLe_lowerOps_rawExt,
   ``lkSfV2TcX64_mpzBoundLe_lowerOps_rawExt,
   ``lkSfV2TcX64Plain_memSafe_7entries_fl128_rawExt,
   ``lkSfV2TcX64_memSafe_7entries_fl128_rawExt]

#assert_std3 lkSfV2TcX64PlainSccCert_chunks_budgetOk
#assert_std3 lkSfV2TcX64SccCert_chunks_budgetOk
#assert_std3 lkSfV2TcX64PlainBudgetApi
#assert_std3 lkSfV2TcX64BudgetApi
#assert_std3 lkSfV2TcX64Plain_budget_fl128_ok
#assert_std3 lkSfV2TcX64_budget_fl128_ok
#assert_std3 lkSfV2TcX64Plain_budget_sound_fl128_ok
#assert_std3 lkSfV2TcX64_budget_sound_fl128_ok
#assert_std3 lkSfV2TcX64Plain_memSafe_7entries_fl128
#assert_std3 lkSfV2TcX64_memSafe_7entries_fl128
#assert_std3 lkSfV2TcX64Plain_mpzBoundLe_lowerOps
#assert_std3 lkSfV2TcX64_mpzBoundLe_lowerOps
#assert_std3 lkSfV2TcX64Plain_mpzBoundLe_lowerOps_rawExt
#assert_std3 lkSfV2TcX64_mpzBoundLe_lowerOps_rawExt
#assert_std3 lkSfV2TcX64Plain_memSafe_7entries_fl128_rawExt
#assert_std3 lkSfV2TcX64_memSafe_7entries_fl128_rawExt

end LeanQbeTest.T.Lk4fSfV2X64TcBudgetApi
