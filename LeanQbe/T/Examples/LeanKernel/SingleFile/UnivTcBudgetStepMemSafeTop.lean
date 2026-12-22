/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepMemSafeBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeTop
import LeanQbe.T.RodataLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed `MR 80` + `MR 115` Total Memory Safety Directly on `SfL2BudgetApi`
(`SingleFile/UnivTcBudgetStepMemSafeTop`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`, ZERO new open hypothesis
`structure`s) instantiation of `UnivTcBudgetStepMemSafeBase.lkTcFullMemSafe_budgetApi` with
`MR 115`'s closed zero-mock `sfMpzBoundLe_lowerOps_compiled` (ALL `153/153` fields, ZERO MPZ
boundary hypotheses!) over compiled Layer-2 `lkSfTcEngineSccMod`:

1. **Tier 0–3 Acyclic Layer-2 Helper Lifting (`sfMpzBoundLe_lift_nonUnfold_externs`):**
   - `92` Tier-0 externs (`∉ lkSfTcEngineSccMod.fns`, `∈ lkSfTcEngineSccMod.externs`) lifted in
     `0` steps via `api.hext` + `hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀`;
   - `22` Tier-1 depth-1 Layer-2 helpers (`21` externs + `lk_tc_state_clear_caches`) stepped in
     `1` step via `sfMpzBoundLeCompiledEnv_sound` (`RoState.empty`, `Ψ₀ := False`),
     `wp_iff_wpRoInd_empty`, `wp_env_agree_of_callsOk`, and `api.hstep`;
   - `lk_tc_sync_env` stepped in `2` steps; `lk_tc_unfold_definition_core` stepped in `3` steps.
2. **Tier 4–5 SingleFile Unfold Lifting (`sfMpzBoundLe_semAt_unfoldDef_ok`):**
   steps `lk_sf_tc_unfold_app_spine` (depth `4`) and Layer-2's renamed
   `{ lk_sf_tc_unfold_definition with name := "lk_tc_unfold_definition" }` (depth `5`) directly
   in `semAt Γ₀ (minFloor + 5 * stepCost)` for BOTH Plain mode (`cfg.hooks = 0#64`) AND Mode-V
   (`cfg.hooks ≠ 0#64` + `hAcc`).
3. **Closed `TcMemSafeLower` on `semAt` (`sfMpzBoundLe_lowerOps_semAt`) & All-7 `semL2 Γ₀` Master
   Theorems (`sfMpzBoundLe_budgetApi_7entries`, `sfMpzBoundLe_budgetApi_plain_7entries`):**
   for ANY `api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map
   Extern.sig) stepCost minFloor maxB semAt`, `Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀`, and `fl`
   with `minFloor + tcMemSafeDagConst cfg.M * (fl + 1) * stepCost ≤ maxB`, ALL `7` top-level TC
   entry points (`lk_tc_check`, `lk_tc_ensure_sort`, `lk_tc_is_prop`, `lk_tc_is_def_eq`,
   `lk_tc_whnf`, `lk_tc_infer`, `lk_tc_ensure_sort_core`) hold **DIRECTLY IN `semL2 Γ₀`** with
   ZERO `Env.ofModuleRec` hypothesis and ZERO open structures!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepMemSafeTop

open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Rep (isTaggedScalar)
open LeanQbe.T.Std.Alloc.Spec (AllocMap)
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec (LkHeapMap)
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt (LkExtFramed)
open LeanQbe.T.Examples.LeanKernel.Runtime.Cert (lkRuntimeCertMod lkRuntimeCertSpecs)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Cert (lkEnvCertMod)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx (lkLocalCtxCore_fns)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine (lkTcEngineOwn_fns)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs (lkTypeCheckerMem)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
  (EnvSub cCall wp_cCall t1 t2 t3)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState (SpecMono lkCps)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
  (lkTcStateFullCertMod lkTcStateFullCertSpecs lkTcCoreBridge_fns lkTcExtraHelpers_fns
   lkTcStateClosed_fns)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp
  (lkTcStateLiveCertMod lkTcStateLiveExtra_fns lkTcStateLiveExtraSpecs lkTcStateLiveCertSpecs
   lkTcStateLiveCertEnv)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL2Api
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase (rcAdd1 rcSupp bufA bufF)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
  (LkLiveObjAtH lkExprTag liveExprIn_lkObjTagSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWp
  (lkUnivRtCoreMod lkUnivRtCoreSpecsTable)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase (liveCtor_sep)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
  (lkTcUnfoldDefinitionLiveSpec lkApplyRevArgsLiveSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled
  (sfLowerExtraFns sfLowerExtraSpecs sfLowerCompiledMod sfLowerCompiledEnv sfLowerBaseEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpUnfold
  (SfUnifiedUnfoldCoreSpec SfUnifiedUnfoldDefPlainSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp
  (sfUnifiedExtraSpecs sfUnifiedCompiledEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
  (SfUnfoldCoreSpec SfUnfoldDefPlainSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors (lkExprMkAppExtSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
  (sfAssemblyCoreMod sfAssemblyExtraSpecs sfAssemblyCoreCompiledEnv sfAssemblyCompiledEnv
   sfAssemblyExtEnv sfAssemblyCore_whnfRecCompiledSpecs)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpRec
  (sfAlgNatRecExtraFns sfAlgNatRecExtraSpecs sfAlgNatRecCompiledEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBeta
  (sfAlgExprExtraFns sfAlgExprExtraSpecs sfAlgExprCompiledEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpEnv
  (sfAlgLctxExtraFns sfAlgLctxExtraSpecs sfAlgLctxCompiledEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpEquiv
  (sfAlgLevelExtraFns sfAlgLevelExtraSpecs sfAlgLevelAlgEnv sfAlgLevelCompiledEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
  (sfFullCompiledTcMod sfFullCompiledTcEnv sfAlgAllCompiledEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermCore (msStep_trans_inv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermEnv
  (sfTcTotalTermAlgExtSpecs sfTcTotalTermCompiledEnv sfMsUnfoldCoreSpec sfMsUnfoldDefSpec
   msRestMem)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerTop
  (sfTcMemSafeInvalidOpEnv sfTcMemSafeCompiledEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase
  (msTcFixedMem sfDefaultHooksExtInv sfDefaultHooksExtInv_mono sfDefaultHooksExtInv_framed)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3a
  (SfMemSafeAccelReachErrZeroOk SfMemSafeAccelReachExtOk sfMemSafeAccelReachErrZeroOk_to_ext)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeReach
  (SfTcMemSafeInvAtMemReachCleanEx SfTcMemSafeInvAtMemReachClean msReach_to_liveHeapInv
   liveExprIn_mask_iff rcReachMs_mask_iff)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeEnv
  (sfMpzBoundLeExtraSpecs sfMpzBoundLeCompiledEnv sfMpzBoundLeCompiledEnv_sound
   sfMsUnfoldCoreLe2Spec sfMsUnfoldDefLe2Spec sfMpzBoundLe_lift_asm)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart2 (msReach_u64VecFillRev_spec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepMemSafeBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcBudgetStepMemSafeTop leaked arch imports: {arch.toList}"

/-! ## 1. `Env.ofTable` Utilities, `envConseqClose`, `Ψ`-Independence, & `unfoldDef` Elimination -/

private theorem envOfTable_false_of_not_any {tbl : List SpecEntry} {f : Sym} {as bs : List Ty}
    {xs m Q X} (hno : (tbl.any fun e => e.name == f) = false)
    (h : Env.ofTable tbl f as bs xs m Q X) : False := by
  induction tbl with
  | nil => exact h
  | cons e es ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hno
    rcases h with ⟨hEq, _⟩ | ⟨_, hRest⟩
    · exact hno.1 hEq.1
    · exact ih hno.2 hRest

private theorem envOfTable_append_left {a b : List SpecEntry} {f : Sym} {as bs : List Ty}
    {xs m Q X} (hno : (b.any fun e => e.name == f) = false) :
    Env.ofTable (a ++ b) f as bs xs m Q X ↔ Env.ofTable a f as bs xs m Q X := by
  induction a with
  | nil =>
    simp only [List.nil_append]
    exact ⟨fun h => False.elim (envOfTable_false_of_not_any hno h), fun h => False.elim h⟩
  | cons e es ih =>
    simp only [List.cons_append, Env.ofTable]
    exact or_congr_right (and_congr_right fun _ => ih)

private theorem envOfTable_take_iff {tbl : List SpecEntry} (n : Nat) {f : Sym} {as bs : List Ty}
    {xs m Q X} (hno : ((tbl.drop n).any fun e => e.name == f) = false) :
    Env.ofTable tbl f as bs xs m Q X ↔ Env.ofTable (tbl.take n) f as bs xs m Q X := by
  have h := envOfTable_append_left (a := tbl.take n) (b := tbl.drop n)
    (f := f) (as := as) (bs := bs) (xs := xs) (m := m) (Q := Q) (X := X) hno
  rwa [List.take_append_drop] at h

private theorem envOfTable_only_at {tbl : List SpecEntry} (idx : Nat) {e : SpecEntry}
    {f : Sym} {as bs : List Ty} {xs m Q X}
    (hget : tbl[idx]? = some e)
    (hpre : ((tbl.take idx).any fun e' => e'.name == f) = false)
    (hsuf : ((tbl.drop (idx + 1)).any fun e' => e'.name == f) = false)
    (h : Env.ofTable tbl f as bs xs m Q X) :
    ∃ hEq : e.name = f ∧ e.as = as ∧ e.rs = bs, e.cast hEq.2.1 hEq.2.2 xs m Q X := by
  induction idx generalizing tbl with
  | zero =>
    cases tbl with
    | nil => cases hget
    | cons a rest =>
      have ha : a = e := Option.some.inj hget
      subst ha
      rcases h with hHit | ⟨_, hTail⟩
      · exact hHit
      · exact False.elim (envOfTable_false_of_not_any hsuf hTail)
  | succ n ih =>
    cases tbl with
    | nil => cases hget
    | cons a rest =>
      simp only [List.take_succ_cons, List.any_cons, Bool.or_eq_false_iff,
        beq_eq_false_iff_ne] at hpre
      rcases h with ⟨hEq, _⟩ | ⟨_, hRest⟩
      · exact False.elim (hpre.1 hEq.1)
      · exact ih hget hpre.2 hsuf hRest

private theorem envOfTable_intro_idx {tbl : List SpecEntry} (idx : Nat) {e : SpecEntry}
    (hget : tbl[idx]? = some e)
    (hpre : ((tbl.take idx).any fun e' => e'.name == e.name) = false)
    {xs m Q X} (h : e.eff xs m Q X) :
    Env.ofTable tbl e.name e.as e.rs xs m Q X := by
  induction idx generalizing tbl with
  | zero =>
    cases tbl with
    | nil => cases hget
    | cons a rest =>
      have ha : a = e := Option.some.inj hget
      subst ha
      exact Or.inl ⟨⟨rfl, rfl, rfl⟩, h⟩
  | succ n ih =>
    cases tbl with
    | nil => cases hget
    | cons a rest =>
      simp only [List.take_succ_cons, List.any_cons, Bool.or_eq_false_iff,
        beq_eq_false_iff_ne] at hpre
      exact Or.inr ⟨fun hEq => hpre.1 hEq.1, ih hget hpre.2⟩

private abbrev sfPsiZero : CodeSpecEnv := fun _ _ _ _ _ _ _ => False

private def sfPsiDepNames : List Sym :=
  [ "lk_cpp0_try_reduce_accel", "lk_cpp0_try_reduce_accel_gated"
  , "lk_tc_accel_dispatch", "lk_sf_tc_unfold_definition" ]

private theorem envOfTable_congr_cons {e : SpecEntry} {es₁ es₂ : List SpecEntry}
    {f : Sym} {as bs : List Ty} {xs m Q X}
    (h : Env.ofTable es₁ f as bs xs m Q X ↔ Env.ofTable es₂ f as bs xs m Q X) :
    Env.ofTable (e :: es₁) f as bs xs m Q X ↔ Env.ofTable (e :: es₂) f as bs xs m Q X :=
  or_congr_right (and_congr_right fun _ => h)

private theorem sfLowerExtraSpecs_psi_iff (Ψ₁ Ψ₂ : CodeSpecEnv) {f : Sym} {as bs : List Ty}
    {xs m Q X} (hno : (sfPsiDepNames.any fun n => n == f) = false) :
    Env.ofTable (sfLowerExtraSpecs Ψ₁) f as bs xs m Q X ↔
      Env.ofTable (sfLowerExtraSpecs Ψ₂) f as bs xs m Q X := by
  dsimp only [sfLowerExtraSpecs]
  repeat apply envOfTable_congr_cons
  simp only [sfPsiDepNames, List.any_cons, List.any_nil, Bool.or_false,
    Bool.or_eq_false_iff] at hno
  have hno4 : ∀ Ψ,
      (([ ⟨"lk_cpp0_try_reduce_accel", [i64, i64, i64, i64], [i64],
            TypeChecker.Spec.lkCpp0TryReduceAccelSpec Ψ, false⟩
       , ⟨"lk_cpp0_try_reduce_accel_gated", [i64, i64, i64, i64, i32], [i64],
            TypeChecker.Spec.lkCpp0TryReduceAccelGatedSpec Ψ, false⟩
       , ⟨"lk_tc_accel_dispatch", [i64, i64], [i64],
            TypeChecker.LiveAccelWp.lkTcAccelDispatchSpec Ψ, false⟩
       , ⟨"lk_sf_tc_unfold_definition", [i64, i64], [i64],
            UnivTcCicEnvWpState.SfUnfoldDefSpec Ψ, false⟩ ] : List SpecEntry).any
        fun e => e.name == f) = false := by
    intro Ψ
    simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff]
    exact ⟨hno.1, hno.2.1, hno.2.2.1, hno.2.2.2⟩
  exact ⟨fun h => False.elim (envOfTable_false_of_not_any (hno4 Ψ₁) h),
    fun h => False.elim (envOfTable_false_of_not_any (hno4 Ψ₂) h)⟩

private theorem sfUnifiedExtraSpecs_psi_iff (Ψ₁ Ψ₂ : CodeSpecEnv) {f : Sym} {as bs : List Ty}
    {xs m Q X} (hno : (sfPsiDepNames.any fun n => n == f) = false) :
    Env.ofTable (sfUnifiedExtraSpecs Ψ₁) f as bs xs m Q X ↔
      Env.ofTable (sfUnifiedExtraSpecs Ψ₂) f as bs xs m Q X := by
  dsimp only [sfUnifiedExtraSpecs]
  repeat apply envOfTable_congr_cons
  simp only [sfPsiDepNames, List.any_cons, List.any_nil, Bool.or_false,
    Bool.or_eq_false_iff] at hno
  have hno1 : ∀ Ψ,
      (([ ⟨"lk_sf_tc_unfold_definition", [i64, i64], [i64],
            UnivTcCicUnifiedWpUnfold.SfUnifiedUnfoldDefSpec Ψ, false⟩ ] : List SpecEntry).any
        fun e => e.name == f) = false := by
    intro Ψ; simp only [List.any_cons, List.any_nil, Bool.or_false]; exact hno.2.2.2
  exact ⟨fun h => False.elim (envOfTable_false_of_not_any (hno1 Ψ₁) h),
    fun h => False.elim (envOfTable_false_of_not_any (hno1 Ψ₂) h)⟩

private theorem lkTcStateLiveCertEnv_psi_iff (Ψ₁ Ψ₂ : CodeSpecEnv) {f : Sym} {as bs : List Ty}
    {xs m Q X} (hno : (sfPsiDepNames.any fun n => n == f) = false) :
    lkTcStateLiveCertEnv Ψ₁ f as bs xs m Q X ↔ lkTcStateLiveCertEnv Ψ₂ f as bs xs m Q X := by
  have hd : ∀ Ψ, (lkTcStateLiveExtraSpecs Ψ).any (fun e => e.name == f) = false := by
    intro Ψ
    simp only [sfPsiDepNames, List.any_cons, List.any_nil, Bool.or_false,
      Bool.or_eq_false_iff] at hno
    simp only [lkTcStateLiveExtraSpecs, List.any_cons, List.any_nil, Bool.or_false,
      Bool.or_eq_false_iff]
    exact ⟨hno.1, hno.2.1, hno.2.2.1⟩
  dsimp only [lkTcStateLiveCertEnv, lkTcStateLiveCertSpecs]
  rw [envOfTable_append_left (hd Ψ₁), envOfTable_append_left (hd Ψ₂)]

private theorem sfMpzBoundLeCompiledEnv_psi_iff (Ψ₁ Ψ₂ : CodeSpecEnv) {f : Sym} {as bs : List Ty}
    {xs m Q X} (hno : (sfPsiDepNames.any fun n => n == f) = false) :
    sfMpzBoundLeCompiledEnv Ψ₁ f as bs xs m Q X ↔
      sfMpzBoundLeCompiledEnv Ψ₂ f as bs xs m Q X := by
  have hLow : sfLowerCompiledEnv Ψ₁ f as bs xs m Q X ↔ sfLowerCompiledEnv Ψ₂ f as bs xs m Q X :=
    or_congr_right (sfLowerExtraSpecs_psi_iff Ψ₁ Ψ₂ hno)
  have hUni : sfUnifiedCompiledEnv Ψ₁ f as bs xs m Q X ↔
      sfUnifiedCompiledEnv Ψ₂ f as bs xs m Q X :=
    or_congr hLow (sfUnifiedExtraSpecs_psi_iff Ψ₁ Ψ₂ hno)
  have hAsm : sfAssemblyCompiledEnv Ψ₁ f as bs xs m Q X ↔
      sfAssemblyCompiledEnv Ψ₂ f as bs xs m Q X :=
    or_congr (or_congr_left hUni) (lkTcStateLiveCertEnv_psi_iff Ψ₁ Ψ₂ hno)
  have hAlg : sfAlgAllCompiledEnv Ψ₁ f as bs xs m Q X ↔ sfAlgAllCompiledEnv Ψ₂ f as bs xs m Q X :=
    or_congr
      (or_congr
        (or_congr (or_congr_left hUni) (or_congr_left hUni))
        (or_congr_left hUni))
      (or_congr_left hAsm)
  exact or_congr_left (or_congr_left (or_congr_left (or_congr hAsm hAlg)))

/-! ## 2. Exact Tier 0–3 Acyclic Layer-2 Helper Lifting (`sfMpzBoundLeCompiledEnv` → `semAt`) -/

private def lkSfL2Tier1Fns : List Fn :=
  [ lk_tc_to_proj_idx, lk_tc_check_nat_size, lk_tc_check_level, lk_tc_is_quot_name
  , lk_tc_u64_vec_alloc, lk_tc_u64_vec_fill_fwd, lk_tc_u64_vec_free, lk_tc_mk_app_slice
  , lk_tc_is_nat_zero, lk_tc_is_nat_succ, lk_tc_obj_vec_free, lk_tc_vec_next_cap
  , lk_tc_is_eager_reduce, lk_tc_u64_vec_fill_rev, lk_tc_get_count_arg
  , lk_tc_is_constructor_app, lk_tc_get_rec_rule_for, lk_tc_mk_dont_care
  , lk_tc_is_delta, lk_tc_level_list_equiv, lk_tc_is_bool_true, lk_tc_state_clear_caches ]

private def lkSfL2Tier1Names : List Sym :=
  [ "lk_tc_to_proj_idx", "lk_tc_check_nat_size", "lk_tc_check_level", "lk_tc_is_quot_name"
  , "lk_tc_u64_vec_alloc", "lk_tc_u64_vec_fill_fwd", "lk_tc_u64_vec_free", "lk_tc_mk_app_slice"
  , "lk_tc_is_nat_zero", "lk_tc_is_nat_succ", "lk_tc_obj_vec_free", "lk_tc_vec_next_cap"
  , "lk_tc_is_eager_reduce", "lk_tc_u64_vec_fill_rev", "lk_tc_get_count_arg"
  , "lk_tc_is_constructor_app", "lk_tc_get_rec_rule_for", "lk_tc_mk_dont_care"
  , "lk_tc_is_delta", "lk_tc_level_list_equiv", "lk_tc_is_bool_true", "lk_tc_state_clear_caches" ]

private def lkSfL2Tier123Names : List Sym :=
  lkSfL2Tier1Names ++ ["lk_tc_sync_env", "lk_tc_unfold_definition_core"]

private theorem mem_l2_of_tcState {f : Fn} (hf : f ∈ lkTcState_fns)
    (h1 : (f.name != "lk_tc_set_err") = true)
    (h2 : (f.name == "lk_tc_unfold_definition") = false) :
    f ∈ lkSfTcEngineSccMod.fns := by
  have hOwn : f ∈ lkTcEngineOwn_fns := by
    simp only [lkTcEngineOwn_fns, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl hf)))
  refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hOwn, h1⟩, ?_⟩)
  simp [h2]

private theorem l2_tier1_props :
    ∀ f ∈ lkSfL2Tier1Fns, f ∈ lkSfTcEngineSccMod.fns ∧ f.Wf := by
  have hOne : ∀ {f : Fn}, f ∈ lkTcState_fns →
      (f.name != "lk_tc_set_err") = true →
      (f.name == "lk_tc_unfold_definition") = false →
      f ∈ lkSfTcEngineSccMod.fns ∧ f.Wf :=
    fun {f} hf h1 h2 => ⟨mem_l2_of_tcState hf h1 h2, lkTcState_fns_wf f hf⟩
  intro f hf
  dsimp only [lkSfL2Tier1Fns] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    exact hOne
      (by dsimp only [lkTcState_fns, lkTcStateSrc_fns]
          repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)) rfl rfl

private theorem l2_syncEnv_props :
    lk_tc_sync_env ∈ lkSfTcEngineSccMod.fns ∧ lk_tc_sync_env.Wf := by
  have hf : lk_tc_sync_env ∈ lkTcState_fns := by
    dsimp only [lkTcState_fns, lkTcStateSrc_fns]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  exact ⟨mem_l2_of_tcState hf rfl rfl, lkTcState_fns_wf _ hf⟩

private theorem l2_unfoldCore_props :
    lk_tc_unfold_definition_core ∈ lkSfTcEngineSccMod.fns ∧ lk_tc_unfold_definition_core.Wf := by
  have hf : lk_tc_unfold_definition_core ∈ lkTcState_fns := by
    dsimp only [lkTcState_fns, lkTcStateSrc_fns]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  exact ⟨mem_l2_of_tcState hf rfl rfl, lkTcState_fns_wf _ hf⟩

private theorem disjoint_names_of_all {fs : List Fn} {nms : List Sym}
    (hb : (fs.all fun f => !(nms.any fun n => n == f.name)) = true) :
    ∀ f ∈ fs, f.name ∈ nms → False := by
  intro f hf hnm
  have h1 := List.all_eq_true.mp hb f hf
  have h2 : (nms.any fun n => n == f.name) = true :=
    List.any_eq_true.mpr ⟨f.name, hnm, beq_self_eq_true _⟩
  rw [h2] at h1; cases h1

private theorem not_mem_tier123 {nm : Sym}
    (h : (lkSfL2Tier123Names.any fun n => n == nm) = false) (hm : nm ∈ lkSfL2Tier123Names) :
    False := by
  have h1 : (lkSfL2Tier123Names.any fun n => n == nm) = true :=
    List.any_eq_true.mpr ⟨nm, hm, beq_self_eq_true _⟩
  rw [h1] at h; cases h

private theorem disj_univ_tier123 :
    (lkUnivRtCoreMod.fns.all fun f => !(lkSfL2Tier123Names.any fun n => n == f.name)) = true := by
  t_kernel_rfl
private theorem disj_rt_tier123 :
    (lkRuntimeCertMod.fns.all fun f => !(lkSfL2Tier123Names.any fun n => n == f.name)) = true := by
  t_kernel_rfl
private theorem disj_env_tier123 :
    (lkEnvCertMod.fns.all fun f => !(lkSfL2Tier123Names.any fun n => n == f.name)) = true := by
  t_kernel_rfl
private theorem disj_br_tier123 :
    (lkTcCoreBridge_fns.all fun f => !(lkSfL2Tier123Names.any fun n => n == f.name)) = true := by
  t_kernel_rfl
private theorem disj_lc_tier123 :
    (lkLocalCtxCore_fns.all fun f => !(lkSfL2Tier123Names.any fun n => n == f.name)) = true := by
  t_kernel_rfl
private theorem disj_eh_tier123 :
    (lkTcExtraHelpers_fns.all fun f => !(lkSfL2Tier123Names.any fun n => n == f.name)) = true := by
  t_kernel_rfl
private theorem disj_live_tier123 :
    (lkTcStateLiveExtra_fns.all fun f =>
      !(lkSfL2Tier123Names.any fun n => n == f.name)) = true := by t_kernel_rfl
private theorem disj_algLc_tier123 :
    (sfAlgLctxExtraFns.all fun f => !(lkSfL2Tier123Names.any fun n => n == f.name)) = true := by
  t_kernel_rfl

private theorem sfFullCompiledTcMod_tier123_resolve :
    ∀ f ∈ sfFullCompiledTcMod.fns, f.name ∈ lkSfL2Tier123Names →
      f ∈ lkSfL2Tier1Fns ∨ f = lk_tc_sync_env ∨ f = lk_tc_unfold_definition_core := by
  have hMemT1 : ∀ {g : Fn},
      g ∈ lkSfL2Tier1Fns → g ∈ lkSfL2Tier1Fns ∨ g = lk_tc_sync_env ∨
        g = lk_tc_unfold_definition_core := fun h => Or.inl h
  have hInState : ∀ f ∈ lkTcStateClosed_fns, f.name ∈ lkSfL2Tier123Names →
      f ∈ lkSfL2Tier1Fns ∨ f = lk_tc_sync_env ∨ f = lk_tc_unfold_definition_core := by
    intro f hf hnm
    dsimp only [lkTcStateClosed_fns] at hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      first
      | exact False.elim (not_mem_tier123 rfl hnm)
      | exact Or.inr (Or.inl rfl)
      | (left; simp only [lkSfL2Tier1Fns, List.mem_cons, or_true, true_or])
  have hInLowEx : ∀ f ∈ sfLowerExtraFns, f.name ∈ lkSfL2Tier123Names →
      f ∈ lkSfL2Tier1Fns ∨ f = lk_tc_sync_env ∨ f = lk_tc_unfold_definition_core := by
    intro f hf hnm
    dsimp only [sfLowerExtraFns] at hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl
    all_goals
      first
      | exact False.elim (not_mem_tier123 rfl hnm)
      | exact Or.inr (Or.inr rfl)
      | (left; simp only [lkSfL2Tier1Fns, List.mem_cons, or_true, true_or])
  have hInAlgN : ∀ f ∈ sfAlgNatRecExtraFns, f.name ∈ lkSfL2Tier123Names →
      f ∈ lkSfL2Tier1Fns ∨ f = lk_tc_sync_env ∨ f = lk_tc_unfold_definition_core := by
    intro f hf hnm
    dsimp only [sfAlgNatRecExtraFns] at hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      first
      | exact False.elim (not_mem_tier123 rfl hnm)
      | (left; simp only [lkSfL2Tier1Fns, List.mem_cons, or_true, true_or])
  have hInAlgE : ∀ f ∈ sfAlgExprExtraFns, f.name ∈ lkSfL2Tier123Names →
      f ∈ lkSfL2Tier1Fns ∨ f = lk_tc_sync_env ∨ f = lk_tc_unfold_definition_core := by
    intro f hf hnm
    dsimp only [sfAlgExprExtraFns] at hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl
    all_goals
      first
      | exact False.elim (not_mem_tier123 rfl hnm)
      | (left; simp only [lkSfL2Tier1Fns, List.mem_cons, or_true, true_or])
  have hInAlgLv : ∀ f ∈ sfAlgLevelExtraFns, f.name ∈ lkSfL2Tier123Names →
      f ∈ lkSfL2Tier1Fns ∨ f = lk_tc_sync_env ∨ f = lk_tc_unfold_definition_core := by
    intro f hf hnm
    dsimp only [sfAlgLevelExtraFns] at hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      first
      | exact False.elim (not_mem_tier123 rfl hnm)
      | (left; simp only [lkSfL2Tier1Fns, List.mem_cons, or_true, true_or])
  have hTcFull : ∀ f ∈ lkTcStateFullCertMod.fns, f.name ∈ lkSfL2Tier123Names →
      f ∈ lkSfL2Tier1Fns ∨ f = lk_tc_sync_env ∨ f = lk_tc_unfold_definition_core := by
    intro f hf hnm
    dsimp only [lkTcStateFullCertMod] at hf
    simp only [List.mem_append, or_assoc] at hf
    rcases hf with h1 | h2 | h3 | h4 | h5
    · exact False.elim (disjoint_names_of_all disj_env_tier123 f h1 hnm)
    · exact False.elim (disjoint_names_of_all disj_br_tier123 f h2 hnm)
    · exact False.elim (disjoint_names_of_all disj_lc_tier123 f h3 hnm)
    · exact False.elim (disjoint_names_of_all disj_eh_tier123 f h4 hnm)
    · exact hInState f h5 hnm
  intro f hf hnm
  dsimp only [sfFullCompiledTcMod, sfAssemblyCoreMod, sfLowerCompiledMod,
    lkTcStateLiveCertMod] at hf
  simp only [List.mem_append, or_assoc] at hf
  rcases hf with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11
  · exact False.elim (disjoint_names_of_all disj_univ_tier123 f h1 hnm)
  · exact False.elim (disjoint_names_of_all disj_rt_tier123 f h2 hnm)
  · exact hTcFull f h3 hnm
  · exact hInLowEx f h4 hnm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h5
    rcases h5 with rfl | rfl | rfl
    · exact hMemT1 (by
        dsimp only [lkSfL2Tier1Fns]
        repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
    · exact hMemT1 (by
        dsimp only [lkSfL2Tier1Fns]
        repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
    · exact False.elim (not_mem_tier123 rfl hnm)
  · exact hTcFull f h6 hnm
  · exact False.elim (disjoint_names_of_all disj_live_tier123 f h7 hnm)
  · exact hInAlgN f h8 hnm
  · exact hInAlgE f h9 hnm
  · exact False.elim (disjoint_names_of_all disj_algLc_tier123 f h10 hnm)
  · exact hInAlgLv f h11 hnm

private theorem sfMpzBoundLe_step_fn_from_sound
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    {Γ₀ : Env} {k : Nat}
    (hfl : minFloor ≤ k) (hsc : stepCost ≤ k) (hmb : k ≤ maxB)
    {f : Fn} (hfL2 : f ∈ lkSfTcEngineSccMod.fns) (hwf : f.Wf)
    {allowed : List SigEntry} (hcalls : f.callsOk allowed [])
    (hAllow : ∀ g a b, (g, a, b) ∈ allowed →
      ∀ xs m P E, sfMpzBoundLeCompiledEnv sfPsiZero g a b xs m P E →
        semAt Γ₀ (k - stepCost) g a b xs m P E)
    {as bs : List Ty} {xs m Q X} (has : f.as = as) (hrs : f.rs = bs)
    (hwpRo : Func.wpRoInd RoState.empty (sfMpzBoundLeCompiledEnv sfPsiZero) sfPsiZero
      f.body (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X) :
    semAt Γ₀ k f.name as bs xs m Q X := by
  subst has; subst hrs
  have hwp0 : Func.wp (sfMpzBoundLeCompiledEnv sfPsiZero) f.body xs m Q X :=
    (wp_iff_wpRoInd_empty _ m).mpr hwpRo
  have hwp1 : Func.wp (semAt Γ₀ (k - stepCost)) f.body xs m Q X :=
    wp_env_agree_of_callsOk (hwf Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units f.as))
      hcalls hAllow m hwp0
  exact api.hstep Γ₀ k f hfL2 hfl hsc hmb xs m Q X hwp1

private theorem sfMpzBoundLe_lift_tier0
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    {Ψ : CodeSpecEnv} {Γ₀ : Env} (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    (k : Nat) {g : Sym} {a b : List Ty}
    (hsig : (g, a, b) ∈ lkSfTcEngineSccMod.externs.map Extern.sig)
    (hnin : g ∉ lkSfTcEngineSccMod.fns.map Fn.name)
    {xs m Q X} (h : sfMpzBoundLeCompiledEnv Ψ g a b xs m Q X) :
    semAt Γ₀ k g a b xs m Q X :=
  api.hext Γ₀ k g a b hsig hnin xs m Q X (hΓ₀ g a b xs m Q X h)

private theorem lkSfTcEngineExterns_disjoint_fns :
    ∀ g a b, (g, a, b) ∈ lkSfTcEngineSccMod.externs.map Extern.sig →
      g ∉ lkSfTcEngineSccMod.fns.map Fn.name := by
  have hb : (lkSfTcEngineExterns.all fun e =>
      !(lkSfTcEngine_fns.any fun f => f.name == e.name)) = true := by t_kernel_rfl
  intro g a b hsig hmem
  obtain ⟨e, he, heq⟩ := List.mem_map.mp hsig
  obtain ⟨f, hf, hfn⟩ := List.mem_map.mp hmem
  have hge : e.name = g := congrArg Prod.fst heq
  have h1 := List.all_eq_true.mp hb e he
  have h2 : (lkSfTcEngine_fns.any fun f => f.name == e.name) = true :=
    List.any_eq_true.mpr ⟨f, hf, beq_iff_eq.mpr (hfn.trans hge.symm)⟩
  rw [h2] at h1; cases h1

private def lkSfL2ExtNoPsi : List SigEntry :=
  (lkSfTcEngineExterns.map Extern.sig).filter fun s => !(sfPsiDepNames.any fun n => n == s.1)

private theorem l2_tier1_no_psiDep :
    ∀ f ∈ lkSfL2Tier1Fns, f.callsOk lkSfL2ExtNoPsi [] := by
  have hc : (lkSfL2Tier1Fns.all fun g => g.checkCallsOk lkSfL2ExtNoPsi []) = true := by
    t_kernel_rfl
  intro f hf
  exact Fn.callsOk_of_checkCallsOk (List.all_eq_true.mp hc f hf)

private theorem l2_syncEnv_no_psiDep :
    lk_tc_sync_env.callsOk (("lk_tc_state_clear_caches", [i64], []) :: lkSfL2ExtNoPsi) [] :=
  Fn.callsOk_of_checkCallsOk (by t_kernel_rfl)

private theorem l2_unfoldCore_no_psiDep :
    lk_tc_unfold_definition_core.callsOk
      (("lk_tc_is_delta", [i64, i64], [i64]) :: ("lk_tc_sync_env", [i64], []) ::
        lkSfL2ExtNoPsi) [] :=
  Fn.callsOk_of_checkCallsOk (by t_kernel_rfl)

private theorem sfMpzBoundLe_lift_tier1
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    {Ψ : CodeSpecEnv} {Γ₀ : Env} (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    {k : Nat} (hk : minFloor + stepCost ≤ k) (hmb : k ≤ maxB)
    {nm : Sym} (hnm : nm ∈ lkSfL2Tier1Names) {as bs : List Ty} {xs m Q X}
    (h : sfMpzBoundLeCompiledEnv Ψ nm as bs xs m Q X) :
    semAt Γ₀ k nm as bs xs m Q X := by
  have hnoDep : (sfPsiDepNames.any fun n => n == nm) = false := by
    have hb : (lkSfL2Tier1Names.all fun s => !(sfPsiDepNames.any fun n => n == s)) = true := by
      decide
    have h1 := List.all_eq_true.mp hb nm hnm
    cases hEq : (sfPsiDepNames.any fun n => n == nm) <;> simp_all
  have h0 := (sfMpzBoundLeCompiledEnv_psi_iff Ψ sfPsiZero hnoDep).mp h
  have hΨ0M : ∀ p a0 b0, SpecMono (sfPsiZero p a0 b0) :=
    fun _ _ _ _ _ _ _ _ _ hf => False.elim hf
  obtain ⟨f, hfMod, hfn, has, hrs, hwpRo⟩ :=
    sfMpzBoundLeCompiledEnv_sound RoState.empty sfPsiZero hΨ0M nm as bs xs m Q X h0
  have hIn123 : f.name ∈ lkSfL2Tier123Names := by
    rw [hfn]; exact List.mem_append_left _ hnm
  rcases sfFullCompiledTcMod_tier123_resolve f hfMod hIn123 with hf1 | rfl | rfl
  · obtain ⟨hfL2, hwf⟩ := l2_tier1_props f hf1
    have hcalls := l2_tier1_no_psiDep f hf1
    have hAllow : ∀ g a b, (g, a, b) ∈ lkSfL2ExtNoPsi →
        ∀ xs' m' P E, sfMpzBoundLeCompiledEnv sfPsiZero g a b xs' m' P E →
          semAt Γ₀ (k - stepCost) g a b xs' m' P E := by
      intro g a b hmem xs' m' P E hg
      obtain ⟨hsig, hnotd⟩ := List.mem_filter.mp hmem
      have hnd : (sfPsiDepNames.any fun n => n == g) = false := by
        cases hEq : (sfPsiDepNames.any fun n => n == g) <;> simp_all
      exact sfMpzBoundLe_lift_tier0 api hΓ₀ (k - stepCost) hsig
        (lkSfTcEngineExterns_disjoint_fns g a b hsig)
        ((sfMpzBoundLeCompiledEnv_psi_iff sfPsiZero Ψ hnd).mp hg)
    rw [← hfn]
    exact sfMpzBoundLe_step_fn_from_sound api (by omega) (by omega) hmb hfL2 hwf hcalls hAllow
      has hrs hwpRo
  · rw [← hfn] at hnm; exact False.elim (absurd hnm (by decide))
  · rw [← hfn] at hnm; exact False.elim (absurd hnm (by decide))

private theorem sfMpzBoundLe_lift_tier2
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    {Ψ : CodeSpecEnv} {Γ₀ : Env} (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    {k : Nat} (hk : minFloor + 2 * stepCost ≤ k) (hmb : k ≤ maxB)
    {as bs : List Ty} {xs m Q X}
    (h : sfMpzBoundLeCompiledEnv Ψ "lk_tc_sync_env" as bs xs m Q X) :
    semAt Γ₀ k "lk_tc_sync_env" as bs xs m Q X := by
  have h0 := (sfMpzBoundLeCompiledEnv_psi_iff Ψ sfPsiZero (by decide)).mp h
  have hΨ0M : ∀ p a0 b0, SpecMono (sfPsiZero p a0 b0) :=
    fun _ _ _ _ _ _ _ _ _ hf => False.elim hf
  obtain ⟨f, hfMod, hfn, has, hrs, hwpRo⟩ :=
    sfMpzBoundLeCompiledEnv_sound RoState.empty sfPsiZero hΨ0M "lk_tc_sync_env" as bs xs m Q X h0
  have hIn123 : f.name ∈ lkSfL2Tier123Names := by
    rw [hfn]; exact List.mem_append_right _ (List.mem_cons_self)
  rcases sfFullCompiledTcMod_tier123_resolve f hfMod hIn123 with hf1 | rfl | rfl
  · have hno : (lkSfL2Tier1Fns.all fun g => g.name != "lk_tc_sync_env") = true := by t_kernel_rfl
    have h1 := List.all_eq_true.mp hno f hf1
    rw [hfn] at h1; cases h1
  · obtain ⟨hfL2, hwf⟩ := l2_syncEnv_props
    have hAllow : ∀ g a b,
        (g, a, b) ∈ ("lk_tc_state_clear_caches", [i64], []) :: lkSfL2ExtNoPsi →
        ∀ xs' m' P E, sfMpzBoundLeCompiledEnv sfPsiZero g a b xs' m' P E →
          semAt Γ₀ (k - stepCost) g a b xs' m' P E := by
      intro g a b hmem xs' m' P E hg
      rcases List.mem_cons.mp hmem with hEq | hFlt
      · rcases Prod.mk.inj hEq with ⟨rfl, hEq2⟩
        rcases Prod.mk.inj hEq2 with ⟨rfl, rfl⟩
        exact sfMpzBoundLe_lift_tier1 api hΓ₀ (by omega) (by omega) (by decide)
          ((sfMpzBoundLeCompiledEnv_psi_iff sfPsiZero Ψ (by decide)).mp hg)
      · obtain ⟨hsig, hnotd⟩ := List.mem_filter.mp hFlt
        have hnd : (sfPsiDepNames.any fun n => n == g) = false := by
          cases hEq : (sfPsiDepNames.any fun n => n == g) <;> simp_all
        exact sfMpzBoundLe_lift_tier0 api hΓ₀ (k - stepCost) hsig
          (lkSfTcEngineExterns_disjoint_fns g a b hsig)
          ((sfMpzBoundLeCompiledEnv_psi_iff sfPsiZero Ψ hnd).mp hg)
    exact sfMpzBoundLe_step_fn_from_sound api (by omega) (by omega) hmb hfL2 hwf
      l2_syncEnv_no_psiDep hAllow has hrs hwpRo
  · cases hfn

private theorem sfMpzBoundLe_lift_tier3
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    {Ψ : CodeSpecEnv} {Γ₀ : Env} (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    {k : Nat} (hk : minFloor + 3 * stepCost ≤ k) (hmb : k ≤ maxB)
    {as bs : List Ty} {xs m Q X}
    (h : sfMpzBoundLeCompiledEnv Ψ "lk_tc_unfold_definition_core" as bs xs m Q X) :
    semAt Γ₀ k "lk_tc_unfold_definition_core" as bs xs m Q X := by
  have h0 := (sfMpzBoundLeCompiledEnv_psi_iff Ψ sfPsiZero (by decide)).mp h
  have hΨ0M : ∀ p a0 b0, SpecMono (sfPsiZero p a0 b0) :=
    fun _ _ _ _ _ _ _ _ _ hf => False.elim hf
  obtain ⟨f, hfMod, hfn, has, hrs, hwpRo⟩ :=
    sfMpzBoundLeCompiledEnv_sound RoState.empty sfPsiZero hΨ0M
      "lk_tc_unfold_definition_core" as bs xs m Q X h0
  have hIn123 : f.name ∈ lkSfL2Tier123Names := by
    rw [hfn]; exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
  rcases sfFullCompiledTcMod_tier123_resolve f hfMod hIn123 with hf1 | rfl | rfl
  · have hno : (lkSfL2Tier1Fns.all fun g => g.name != "lk_tc_unfold_definition_core") = true := by
      t_kernel_rfl
    have h1 := List.all_eq_true.mp hno f hf1
    rw [hfn] at h1; cases h1
  · cases hfn
  · obtain ⟨hfL2, hwf⟩ := l2_unfoldCore_props
    have hAllow : ∀ g a b,
        (g, a, b) ∈ ("lk_tc_is_delta", [i64, i64], [i64]) :: ("lk_tc_sync_env", [i64], []) ::
          lkSfL2ExtNoPsi →
        ∀ xs' m' P E, sfMpzBoundLeCompiledEnv sfPsiZero g a b xs' m' P E →
          semAt Γ₀ (k - stepCost) g a b xs' m' P E := by
      intro g a b hmem xs' m' P E hg
      rcases List.mem_cons.mp hmem with hEq1 | hRest1
      · rcases Prod.mk.inj hEq1 with ⟨rfl, hEq2⟩
        rcases Prod.mk.inj hEq2 with ⟨rfl, rfl⟩
        exact sfMpzBoundLe_lift_tier1 api hΓ₀ (by omega) (by omega) (by decide)
          ((sfMpzBoundLeCompiledEnv_psi_iff sfPsiZero Ψ (by decide)).mp hg)
      · rcases List.mem_cons.mp hRest1 with hEq2 | hFlt
        · rcases Prod.mk.inj hEq2 with ⟨rfl, hEq3⟩
          rcases Prod.mk.inj hEq3 with ⟨rfl, rfl⟩
          exact sfMpzBoundLe_lift_tier2 api hΓ₀ (by omega) (by omega)
            ((sfMpzBoundLeCompiledEnv_psi_iff sfPsiZero Ψ (by decide)).mp hg)
        · obtain ⟨hsig, hnotd⟩ := List.mem_filter.mp hFlt
          have hnd : (sfPsiDepNames.any fun n => n == g) = false := by
            cases hEq : (sfPsiDepNames.any fun n => n == g) <;> simp_all
          exact sfMpzBoundLe_lift_tier0 api hΓ₀ (k - stepCost) hsig
            (lkSfTcEngineExterns_disjoint_fns g a b hsig)
            ((sfMpzBoundLeCompiledEnv_psi_iff sfPsiZero Ψ hnd).mp hg)
    exact sfMpzBoundLe_step_fn_from_sound api (by omega) (by omega) hmb hfL2 hwf
      l2_unfoldCore_no_psiDep hAllow has hrs hwpRo

/-- **All `114` Non-`lk_tc_unfold_definition` Externs Lifted to `semAt Γ₀ k` (`depth ≤ 2`):**
every extern `ex ∈ lkTcFullRecMod.externs` with `ex.name ≠ "lk_tc_unfold_definition"` embeds
directly from `sfMpzBoundLeCompiledEnv Ψ` into `semAt Γ₀ k` whenever
`minFloor + 2 * stepCost ≤ k ≤ maxB`. -/
public theorem sfMpzBoundLe_lift_nonUnfold_externs
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    {Ψ : CodeSpecEnv} {Γ₀ : Env} (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    {k : Nat} (hk : minFloor + 2 * stepCost ≤ k) (hmb : k ≤ maxB) :
    ∀ ex ∈ lkTcFullRecMod.externs, ex.name ≠ "lk_tc_unfold_definition" →
      ∀ xs m Q X, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m Q X →
        semAt Γ₀ k ex.name ex.as ex.rs xs m Q X := by
  have hPart : (lkTcFullRecExterns.all fun ex =>
      ex.name == "lk_tc_unfold_definition" || ex.name == "lk_tc_sync_env" ||
      lkSfL2Tier1Names.any (fun n => n == ex.name) ||
      lkSfTcEngineExterns.any (fun e => e.name == ex.name && e.as == ex.as && e.rs == ex.rs)) =
      true := by t_kernel_rfl
  intro ex hex hne xs m Q X h
  have hc := List.all_eq_true.mp hPart ex hex
  simp only [Bool.or_eq_true, beq_iff_eq] at hc
  rcases hc with ((hUnf | hSync) | hT1) | hT0
  · exact False.elim (hne hUnf)
  · cases ex with
    | mk nm as bs =>
      simp only at hSync; subst hSync
      exact sfMpzBoundLe_lift_tier2 api hΓ₀ hk hmb h
  · obtain ⟨n, hn, hEq⟩ := List.any_eq_true.mp hT1
    have hEq' : n = ex.name := beq_iff_eq.mp hEq
    exact sfMpzBoundLe_lift_tier1 api hΓ₀ (by omega) hmb (hEq' ▸ hn) h
  · obtain ⟨e, he, hEq⟩ := List.any_eq_true.mp hT0
    have h1 := Bool.and_eq_true_iff.mp hEq
    have h2 := Bool.and_eq_true_iff.mp h1.1
    have hsig : (ex.name, ex.as, ex.rs) ∈ lkSfTcEngineSccMod.externs.map Extern.sig := by
      refine List.mem_map.mpr ⟨e, he, ?_⟩
      dsimp only [Extern.sig]
      rw [beq_iff_eq.mp h2.1, beq_iff_eq.mp h2.2, beq_iff_eq.mp h1.2]
    exact sfMpzBoundLe_lift_tier0 api hΓ₀ k hsig
      (lkSfTcEngineExterns_disjoint_fns _ _ _ hsig) h

/-! ## 3. Tier 4–5 SingleFile Unfold Lifting (`unfold_app_spine` & `unfold_definition`) -/

private theorem no_unfold_univSpecs :
    (lkUnivRtCoreSpecsTable.any fun e => e.name == "lk_tc_unfold_definition") = false := by
  t_kernel_rfl

private theorem no_unfold_rtSpecs :
    (lkRuntimeCertSpecs.any fun e => e.name == "lk_tc_unfold_definition") = false := by
  t_kernel_rfl

private theorem no_unfold_tcStateSpecs :
    (lkTcStateFullCertSpecs.any fun e => e.name == "lk_tc_unfold_definition") = false := by
  t_kernel_rfl

private theorem sfMpzBoundLe_unfoldDef_elim {Ψ : CodeSpecEnv} {tc e : BitVec 64} {m : Mem 64}
    {Q : Post [i64]}
    (h : sfMpzBoundLeCompiledEnv Ψ "lk_tc_unfold_definition" [i64, i64] [i64]
      (tc, e, ()) m Q (fun _ _ _ _ => False)) :
    ∃ (SUnfoldCore : Spec [i64, i64] [i64]),
      (sfMpzBoundLeCompiledEnv Ψ).Has "lk_tc_unfold_definition_core" SUnfoldCore ∧
      lkTcUnfoldDefinitionLiveSpec SUnfoldCore lkDecExtCoreSpec
        (lkApplyRevArgsLiveSpec lkExprMkAppExtSpec) (tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hNoBase : ∀ {xs m0 Q0 X0}, sfLowerBaseEnv "lk_tc_unfold_definition" [i64, i64] [i64]
      xs m0 Q0 X0 → False := by
    intro xs m0 Q0 X0 hb
    rcases hb with (h1 | h2) | h3
    · exact envOfTable_false_of_not_any no_unfold_univSpecs h1
    · exact envOfTable_false_of_not_any no_unfold_rtSpecs h2
    · exact envOfTable_false_of_not_any no_unfold_tcStateSpecs h3
  have hFromLow : ∀ {xs m0 Q0 X0},
      sfLowerCompiledEnv Ψ "lk_tc_unfold_definition" [i64, i64] [i64] xs m0 Q0 X0 →
      SfUnfoldDefPlainSpec xs m0 Q0 X0 := by
    intro xs m0 Q0 X0 hl
    rcases hl with hb | hex
    · exact False.elim (hNoBase hb)
    · have hget : (sfLowerExtraSpecs Ψ)[40]? =
          some ⟨"lk_tc_unfold_definition", [i64, i64], [i64], SfUnfoldDefPlainSpec, false⟩ := rfl
      have hpre : (((sfLowerExtraSpecs Ψ).take 40).any
          fun e' => e'.name == "lk_tc_unfold_definition") = false := rfl
      have hsuf : (((sfLowerExtraSpecs Ψ).drop 41).any
          fun e' => e'.name == "lk_tc_unfold_definition") = false := rfl
      obtain ⟨_, hcast⟩ := envOfTable_only_at 40 hget hpre hsuf hex
      exact hcast
  have hFromUni : sfUnifiedCompiledEnv Ψ "lk_tc_unfold_definition" [i64, i64] [i64]
      (tc, e, ()) m Q (fun _ _ _ _ => False) →
      ∃ (SUnfoldCore : Spec [i64, i64] [i64]),
        (sfMpzBoundLeCompiledEnv Ψ).Has "lk_tc_unfold_definition_core" SUnfoldCore ∧
        lkTcUnfoldDefinitionLiveSpec SUnfoldCore lkDecExtCoreSpec
          (lkApplyRevArgsLiveSpec lkExprMkAppExtSpec) (tc, e, ()) m Q (fun _ _ _ _ => False) := by
    intro hu
    rcases hu with hLow | hUEx
    · refine ⟨SfUnfoldCoreSpec, ?_, hFromLow hLow⟩
      intro xs' m' Q' X' hs
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        (envOfTable_intro_idx 39
          (e := ⟨"lk_tc_unfold_definition_core", [i64, i64], [i64], SfUnfoldCoreSpec, false⟩)
          rfl rfl hs))))))))
    · have hget : (sfUnifiedExtraSpecs Ψ)[11]? =
          some ⟨"lk_tc_unfold_definition", [i64, i64], [i64],
            SfUnifiedUnfoldDefPlainSpec, false⟩ := rfl
      have hpre : (((sfUnifiedExtraSpecs Ψ).take 11).any
          fun e' => e'.name == "lk_tc_unfold_definition") = false := rfl
      have hsuf : (((sfUnifiedExtraSpecs Ψ).drop 12).any
          fun e' => e'.name == "lk_tc_unfold_definition") = false := rfl
      obtain ⟨_, hcast⟩ := envOfTable_only_at 11 hget hpre hsuf hUEx
      refine ⟨SfUnifiedUnfoldCoreSpec, ?_, hcast⟩
      intro xs' m' Q' X' hs
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        (envOfTable_intro_idx 10
          (e := ⟨"lk_tc_unfold_definition_core", [i64, i64], [i64],
            SfUnifiedUnfoldCoreSpec, false⟩)
          rfl rfl hs)))))))
  have hFromAsm : sfAssemblyCompiledEnv Ψ "lk_tc_unfold_definition" [i64, i64] [i64]
      (tc, e, ()) m Q (fun _ _ _ _ => False) →
      ∃ (SUnfoldCore : Spec [i64, i64] [i64]),
        (sfMpzBoundLeCompiledEnv Ψ).Has "lk_tc_unfold_definition_core" SUnfoldCore ∧
        lkTcUnfoldDefinitionLiveSpec SUnfoldCore lkDecExtCoreSpec
          (lkApplyRevArgsLiveSpec lkExprMkAppExtSpec) (tc, e, ()) m Q (fun _ _ _ _ => False) := by
    intro ha
    rcases ha with (hu | hAsmEx) | hLive
    · exact hFromUni hu
    · exact False.elim (envOfTable_false_of_not_any rfl hAsmEx)
    · have hno : ((lkTcStateLiveCertSpecs Ψ).any
          fun e' => e'.name == "lk_tc_unfold_definition") = false := by
        dsimp only [lkTcStateLiveCertSpecs]
        rw [List.any_append, no_unfold_tcStateSpecs]
        rfl
      exact False.elim (envOfTable_false_of_not_any hno hLive)
  rcases h with (((hFull | hTtEx) | hInvOp) | hMpzEx)
  · rcases hFull with hAsm | hAlg
    · exact hFromAsm hAsm
    · rcases hAlg with (((hNat | hExpr) | hLctx) | hLvl)
      · rcases hNat with hu | he
        · exact hFromUni hu
        · exact False.elim (envOfTable_false_of_not_any rfl he)
      · rcases hExpr with hu | he
        · exact hFromUni hu
        · exact False.elim (envOfTable_false_of_not_any rfl he)
      · rcases hLctx with hu | he
        · exact hFromUni hu
        · exact False.elim (envOfTable_false_of_not_any rfl he)
      · rcases hLvl with ha | he
        · exact hFromAsm ha
        · exact False.elim (envOfTable_false_of_not_any rfl he)
  · have hget : sfTcTotalTermAlgExtSpecs[12]? =
        some ⟨"lk_tc_unfold_definition", [i64, i64], [i64], sfMsUnfoldDefSpec, false⟩ := rfl
    have hpre : ((sfTcTotalTermAlgExtSpecs.take 12).any
        fun e' => e'.name == "lk_tc_unfold_definition") = false := rfl
    have hsuf : ((sfTcTotalTermAlgExtSpecs.drop 13).any
        fun e' => e'.name == "lk_tc_unfold_definition") = false := rfl
    obtain ⟨_, hcast⟩ := envOfTable_only_at 12 hget hpre hsuf hTtEx
    refine ⟨sfMsUnfoldCoreSpec, ?_, hcast⟩
    intro xs' m' Q' X' hs
    exact Or.inl (Or.inl (Or.inr (envOfTable_intro_idx 11
      (e := ⟨"lk_tc_unfold_definition_core", [i64, i64], [i64], sfMsUnfoldCoreSpec, false⟩)
      rfl rfl hs)))
  · exact False.elim
      (by dsimp only [sfTcMemSafeInvalidOpEnv] at hInvOp; exact absurd hInvOp.1 (by decide))
  · have hget : sfMpzBoundLeExtraSpecs[38]? =
        some ⟨"lk_tc_unfold_definition", [i64, i64], [i64], sfMsUnfoldDefLe2Spec, false⟩ := rfl
    have hpre : ((sfMpzBoundLeExtraSpecs.take 38).any
        fun e' => e'.name == "lk_tc_unfold_definition") = false := rfl
    have hsuf : ((sfMpzBoundLeExtraSpecs.drop 39).any
        fun e' => e'.name == "lk_tc_unfold_definition") = false := rfl
    obtain ⟨_, hcast⟩ := envOfTable_only_at 38 hget hpre hsuf hMpzEx
    refine ⟨sfMsUnfoldCoreLe2Spec, ?_, hcast⟩
    intro xs' m' Q' X' hs
    exact Or.inr (envOfTable_intro_idx 37
      (e := ⟨"lk_tc_unfold_definition_core", [i64, i64], [i64], sfMsUnfoldCoreLe2Spec, false⟩)
      rfl rfl hs)

private theorem lkExprTag_getAppFn_ne_app : ∀ e : Core.Spec.LkExpr,
    BitVec.ofNat 32 (lkExprTag (lkExprGetAppFn e)) ≠ 5#32
  | .app f _ => lkExprTag_getAppFn_ne_app f
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const _ _ | .lam _ _ _ _
  | .forallE _ _ _ _ | .letE _ _ _ _ _ | .lit _ | .mdata _ _ | .proj _ _ _ => by
      simp [lkExprGetAppFn, lkExprTag]

private theorem msReach_unfoldCore_semAt
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    {cfg : SfTcMemSafeCfg} {rawBase : AllocMap}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    {Ψ : CodeSpecEnv} {Γ₀ : Env}
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    (hAcc : cfg.hooks ≠ 0#64 → SfMemSafeAccelReachExtOk cfg Ψ rawBase extInv)
    {k : Nat} (hk : minFloor + 3 * stepCost ≤ k) (hmb : k ≤ maxB)
    {H R A F d kf e eE m} {Q : Post t1}
    (hm : SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H R A F d kf m)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hneApp : BitVec.ofNat 32 (lkExprTag eE) ≠ 5#32)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H'
        (if r = 0#64 then R else rcAdd1 R r) A F d kf m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    semAt Γ₀ k "lk_tc_unfold_definition_core" t2 t1 (cfg.tc, e, ()) m Q
      (fun _ _ _ _ => False) := by
  have hs := sfMpzBoundLe_lowerOps_compiled_rawExt cfg rawBase extInv
    (fun hle h => extMono hle h) (fun h => extFramed h) Ψ hAcc
  obtain ⟨SUnfoldCore, hCoreHas, hLive⟩ :=
    sfMpzBoundLe_unfoldDef_elim (hs.expr.unfoldDef_ok hm he hRe hQ)
  rcases hm with ⟨Hraw, hmraw, rfl⟩
  have hinv := msReach_to_liveHeapInv hmraw
  have heRaw := liveExprIn_mask_iff.mp he
  have hTagRef : Runtime.Spec.lkObjTagSpec (e, ()) m
      (fun (t, ()) _ => t = BitVec.ofNat 32 (lkExprTag eE))
      (fun _ _ _ _ => False) :=
    liveExprIn_lkObjTagSpec hinv heRaw rfl
  have hCoreSpec : SUnfoldCore (cfg.tc, e, ()) m Q (fun _ _ _ _ => False) := by
    dsimp only [lkTcUnfoldDefinitionLiveSpec, lkCps, Runtime.Spec.lkObjTagSpec] at hLive hTagRef
    by_cases hsc : isTaggedScalar e = true
    · rw [ite_eq_left hsc] at hLive hTagRef
      rw [hTagRef, ite_eq_right hneApp] at hLive; exact hLive
    · rw [ite_eq_right hsc] at hLive hTagRef
      rcases hTagRef with ⟨h0, R0, hm0, ht0⟩
      rcases hLive with ⟨h1, R1, hm1, hbr⟩
      have htagEq := leanObjHdr_tag_det hm1 hm0
      rw [htagEq, ht0, ite_eq_right hneApp] at hbr
      exact hbr
  exact sfMpzBoundLe_lift_tier3 api hΓ₀ hk hmb (hCoreHas _ _ _ _ hCoreSpec)

private theorem array64_eq_of_sep : ∀ {xs ys : List (BitVec 64)} {a : BitVec 64}
    {R1 R2 : Mem 64 → Prop} {m : Mem 64},
    xs.length = ys.length → (array64 a xs ⋆ R1) m → (array64 a ys ⋆ R2) m → xs = ys
  | [], [], _, _, _, _, _, _, _ => rfl
  | x :: xs, y :: ys, a, R1, R2, m, hlen, h1, h2 => by
      simp only [array64] at h1 h2
      have hxy : x = y := Option.some.inj
        ((loadVal_cell64 (by fperm h1)).symm.trans (loadVal_cell64 (by fperm h2)))
      rw [hxy, array64_eq_of_sep (Nat.succ.inj hlen) (by fperm h1) (by fperm h2)]

private theorem lkAppRevArgsMem_reach {rt : BitVec 64} {R_env R : BitVec 64 → Nat}
    {H : Runtime.Spec.LkHeapMap} {mSp m : Mem 64} {P : Mem 64 → Prop}
    (hmSub : (P ⋆ Eq mSp) m) (hinv : LkLiveHeapInv rt H m) :
    ∀ {revArgs : List (BitVec 64)} {e hd : BitVec 64} {eE : Core.Spec.LkExpr},
      revArgs.length = Core.ProofsCoreAlgReplace.lkExprAppNumArgs eE →
      LiveExprIn H e eE → RcReachMs R_env R H e →
      TypeChecker.EngineWpState.lkAppRevArgsMem mSp e hd revArgs →
      ∀ p ∈ revArgs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs R_env R H p
  | [], _, _, _, _, _, _, _, _, h => False.elim (List.not_mem_nil h)
  | arg :: rest, e, hd, eE, hlen, he, hRe, hsp, p, hp => by
      cases eE with
      | app fE aE =>
        rcases he with ⟨fp, ap, hc, hfp, hap⟩
        rcases hsp with ⟨fn, R0, R1, hmFn, hmArg, hRest⟩
        obtain ⟨hdr, Fc, _, _, _, hmC⟩ := liveCtor_sep hinv hc
        have hmFnAll : (cell64 (e + 8#64) fn ⋆ (P ⋆ R0)) m := by
          have h0 := sep_mono_r (fun _ heq => heq ▸ hmFn) hmSub; fperm h0
        have hmArgAll : (cell64 (e + 16#64) arg ⋆ (P ⋆ R1)) m := by
          have h0 := sep_mono_r (fun _ heq => heq ▸ hmArg) hmSub; fperm h0
        simp only [array64] at hmC
        have h16 : e + 8#64 + 8 = e + 16#64 := by rw [BitVec.add_assoc]; rfl
        rw [h16] at hmC
        have hfnEq : fn = fp := Option.some.inj
          ((loadVal_cell64 hmFnAll).symm.trans (loadVal_cell64 (by fperm hmC)))
        have hargEq : arg = ap := Option.some.inj
          ((loadVal_cell64 hmArgAll).symm.trans (loadVal_cell64 (by fperm hmC)))
        subst hfnEq; subst hargEq
        rcases List.mem_cons.mp hp with rfl | htl
        · exact ⟨aE, hap, rcReachMs_child_ctor hRe hc (by simp)⟩
        · have hlen' : rest.length = Core.ProofsCoreAlgReplace.lkExprAppNumArgs fE := by
            simp [Core.ProofsCoreAlgReplace.lkExprAppNumArgs] at hlen; omega
          exact lkAppRevArgsMem_reach hmSub hinv hlen' hfp
            (rcReachMs_child_ctor hRe hc (by simp)) hRest p htl
      | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _
      | forallE _ _ _ _ | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
        simp [Core.ProofsCoreAlgReplace.lkExprAppNumArgs] at hlen

private theorem sfTcInv_tcStRtHooks {cfg rawBase extInv H R A F d k m}
    (hm : SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H R A F d k m) :
    ∃ R0, (cell64 cfg.tc cfg.st ⋆ cell64 cfg.st cfg.rt ⋆
      cell64 (cfg.tc + 104#64) cfg.hooks ⋆ R0) m := by
  rcases hm with ⟨_, hm0, _⟩
  rcases hm0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
  unfold msTcFixedMem lkTypeCheckerMem at hmem
  exact ⟨_, by fperm hmem⟩

private theorem msReach_unfoldAppSpine_semAt
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    {cfg : SfTcMemSafeCfg} {rawBase : AllocMap}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    {Ψ : CodeSpecEnv} {Γ₀ : Env}
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    (hAcc : cfg.hooks ≠ 0#64 → SfMemSafeAccelReachExtOk cfg Ψ rawBase extInv)
    {k : Nat} (hk : minFloor + 4 * stepCost ≤ k) (hmb : k ≤ maxB)
    {H R A F d kf e eE m} {Q : Post t1}
    (hm : SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H R A F d kf m)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H'
        (if r = 0#64 then R else rcAdd1 R r) A F d kf m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    semAt Γ₀ k "lk_sf_tc_unfold_app_spine" t2 t1 (cfg.tc, e, ()) m Q
      (fun _ _ _ _ => False) := by
  have hs0 := sfMpzBoundLe_lowerOps_compiled_rawExt cfg rawBase extInv
    (fun hle h => extMono hle h) (fun h => extFramed h) Ψ hAcc
  have hNonUnf := sfMpzBoundLe_lift_nonUnfold_externs api hΓ₀ (k := k - stepCost)
    (by omega) (by omega)
  have hs : TcMemSafeLower cfg.R_env cfg.rt cfg.pool cfg.st cfg.tc cfg.M
      (SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv)
      (fun nm as bs xs m0 Q0 X0 =>
        if nm = "lk_tc_unfold_definition" then True
        else semAt Γ₀ (k - stepCost) nm as bs xs m0 Q0 X0) :=
    tcMemSafeLower_map_env hs0
      (fun ex hex hne xs m0 Q0 X0 h => by
        rw [ite_eq_right hne]; exact hNonUnf ex hex hne xs m0 Q0 X0 h)
      (fun _ _ _ _ => by rw [ite_eq_left rfl]; trivial)
  have hCall : ∀ {nm as bs xs m0} {k0 : Post bs},
      nm ≠ "lk_tc_unfold_definition" →
      (if nm = "lk_tc_unfold_definition" then True
       else semAt Γ₀ (k - stepCost) nm as bs xs m0 k0 (fun _ _ _ _ => False)) →
      cCall (semAt Γ₀ (k - stepCost)) nm as bs xs k0 m0 := fun hne h => by
    rw [ite_eq_right hne] at h; exact ⟨_, h, fun _ _ hp => hp⟩
  obtain ⟨R0, hR0⟩ := sfTcInv_tcStRtHooks hm
  have hMem : lk_sf_tc_unfold_app_spine ∈ lkSfTcEngineSccMod.fns := List.mem_cons_self
  refine api.hstep Γ₀ k lk_sf_tc_unfold_app_spine hMem (by omega) (by omega) hmb
    (cfg.tc, e, ()) m Q _
    (lk_sf_tc_unfold_app_spine_cCall_wp (semAt Γ₀ (k - stepCost)) (by fperm hR0) ?_)
  refine hCall (by decide) (hs.expr.getAppFn_ok hm he hRe fun f0 hRf0 hf0 => ?_)
  refine ⟨_, msReach_unfoldCore_semAt api (rawBase := rawBase) (extInv := extInv)
    (fun hle h => extMono hle h) (fun h => extFramed h)
    hΓ₀ hAcc (k := k - stepCost) (by omega) (by omega)
    hm hf0 hRf0 (lkExprTag_getAppFn_ne_app eE) fun f H2 m2 hst2 hm2 hf2 => ?_,
    fun _ _ hp => hp⟩
  dsimp only
  by_cases hf0Eq : f = 0#64
  · rw [ite_eq_left hf0Eq]; rw [ite_eq_left hf0Eq] at hm2
    exact hQ 0#64 H2 m2 hst2 (by rw [ite_eq_left rfl]; exact hm2) (fun h => absurd rfl h)
  · rw [ite_eq_right hf0Eq]; rw [ite_eq_right hf0Eq] at hm2
    obtain ⟨fE, hfE⟩ := hf2 hf0Eq
    have he2 := liveExprIn_msStep hst2 hRe he
    have hRe2 := rcReachMs_step (hs.inv.inv_noDangling hm) (fun _ => hs.inv.inv_live_R hm) hst2 hRe
    have hRe2' := rcReachMs_add1 (x := f) hRe2
    refine hCall (by decide) (hs.expr.getAppNumArgs_ok hm2 he2 fun n hnEq _ _ _ => ?_)
    let Γ' := semAt Γ₀ (k - stepCost)
    let cont (data sz ret : BitVec 64) (m4 : Mem 64) : Prop :=
      if ret = 0#64 then
        cCall Γ' "lk_tc_set_err" [i64, i32, i64, i64, i64] []
          (cfg.tc, 15#32, 0#64, 0#64, 0#64, ()) (fun () =>
          cCall Γ' "lk_tc_u64_vec_free" t2 [] (cfg.rt, data, ()) (fun () =>
            cCall Γ' "lk_dec" t2 [i32] (cfg.rt, f, ()) (fun _ m7 => Q (0#64, ()) m7))) m4
      else
        cCall Γ' "lk_apply_rev_args" [i64, i64, i64, i64] t1 (cfg.rt, f, data, sz, ())
          (fun (out, ()) m5 =>
            if out = 0#64 then
              cCall Γ' "lk_tc_set_err" [i64, i32, i64, i64, i64] []
                (cfg.tc, 15#32, 0#64, 0#64, 0#64, ()) (fun () =>
                cCall Γ' "lk_tc_u64_vec_free" t2 [] (cfg.rt, data, ()) (fun () =>
                  cCall Γ' "lk_dec" t2 [i32] (cfg.rt, 1#64, ())
                    (fun _ m8 => Q (0#64, ()) m8))) m5
            else
              cCall Γ' "lk_tc_u64_vec_free" t2 [] (cfg.rt, data, ()) (fun () =>
                cCall Γ' "lk_dec" t2 [i32] (cfg.rt, 1#64, ())
                  (fun _ m7 => Q (out, ()) m7)) m5) m4
    have hCont : ∀ data sz capB ptrs ret m4,
        (data = 0#64 → ptrs = []) → ptrs.length ≤ 0x01000000 →
        UnivTcWhnfDeepWpBase.BufTok A data capB ptrs →
        (ret ≠ 0#64 → sz.toNat ≤ ptrs.length ∧
          ∀ p ∈ ptrs, ∃ aE, LiveExprIn H2 p aE ∧ RcReachMs cfg.R_env R H2 p) →
        SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H2 (rcAdd1 R f)
          (bufA A data capB) (bufF data capB ptrs F) d kf m4 →
        cont data sz ret m4 := by
      intro data sz capB ptrs ret m4 hd0 hlenB htok hret hm4
      have hTrans2 : ∀ {H3 H4}, MsStep cfg.R_env R H2 H3 → MsStep cfg.R_env R H3 H4 →
          MsStep cfg.R_env R H2 H4 := fun h1 h2 =>
        msStep_trans (hs.inv.inv_noDangling hm2)
          (fun q hq => hs.inv.inv_live_R hm2
            (by unfold rcSupp UnivTcWhnfDeepWpBase.rcFull at hq ⊢; unfold rcAdd1; omega)) h1 h2
      dsimp only [cont]
      by_cases hr0 : ret = 0#64
      · rw [ite_eq_left hr0]
        refine hCall (by decide) (hs.inv.setErr_ok hm4 (by decide) (Or.inl rfl) (Or.inl rfl)
          (Or.inl rfl) fun H3 m5 hext3 hm5 => ?_)
        refine hCall (by decide) (hs.vl.u64VecFree_ok htok hm5 fun m6 hm6 => ?_)
        refine hCall (by decide) (hs.inv.dec_ok hm6 fun _ H4 m7 hst4 hm7 => ?_)
        exact hQ 0#64 H4 m7
          (msStep_trans_inv hs.inv hm hst2 (hTrans2 (msStep_of_heapExt hext3) hst4))
          (by rw [ite_eq_left rfl]; exact hm7) (fun h => absurd rfl h)
      · rw [ite_eq_right hr0]
        obtain ⟨hszLe, hptrs⟩ := hret hr0
        refine hCall (by decide) (hs.expr.applyRevArgs_ok hm4 hd0 hlenB hfE hptrs
          hszLe fun out H3 m5 hst3 hm5 hout => ?_); dsimp only
        by_cases ho0 : out = 0#64
        · rw [ite_eq_left ho0]; rw [ite_eq_left ho0] at hm5
          refine hCall (by decide) (hs.inv.setErr_ok hm5 (by decide) (Or.inl rfl) (Or.inl rfl)
            (Or.inl rfl) fun H4 m6 hext4 hm6 => ?_)
          refine hCall (by decide) (hs.vl.u64VecFree_ok htok hm6 fun m7 hm7 => ?_)
          refine hCall (by decide) (hs.inv.dec_scalar_ok hm7 fun _ m8 hm8 => ?_)
          exact hQ 0#64 H4 m8
            (msStep_trans_inv hs.inv hm hst2 (hTrans2 hst3 (msStep_of_heapExt hext4)))
            (by rw [ite_eq_left rfl]; exact hm8) (fun h => absurd rfl h)
        · rw [ite_eq_right ho0]; rw [ite_eq_right ho0] at hm5
          refine hCall (by decide) (hs.vl.u64VecFree_ok htok hm5 fun m6 hm6 => ?_)
          refine hCall (by decide) (hs.inv.dec_scalar_ok hm6 fun _ m7 hm7 => ?_)
          exact hQ out H3 m7 (msStep_trans_inv hs.inv hm hst2 hst3)
            (by rw [ite_eq_right ho0]; exact hm7) hout
    dsimp only
    by_cases hn0 : n = 0#64
    · rw [ite_eq_left hn0]
      exact hCont 0#64 0#64 0 [] e m2 (fun _ => rfl) (by decide) (fun h => absurd rfl h)
        (fun _ => ⟨by decide, fun _ h => False.elim (List.not_mem_nil h)⟩)
        (by simpa [bufA, bufF] using hm2)
    · rw [ite_eq_right hn0]
      refine hCall (by decide) (hs.vl.u64VecAlloc_fresh_ok hm2 hn0 fun raw m4 hres => ?_)
      dsimp only
      rcases hres with ⟨rfl, hm4⟩ | ⟨capB, old, hraw0, holdLen, hnLe, htok, hm4⟩
      · rw [ite_eq_left rfl]
        exact hCont 0#64 0#64 0 [] 0#64 m4 (fun _ => rfl) (by decide) (fun h => absurd rfl h)
          (fun h => absurd rfl h) (by simpa [bufA, bufF] using hm4)
      · rw [ite_eq_right hraw0]
        rcases hm4 with ⟨H2raw, hm4raw, hH2Eq⟩
        have hFill0 := msReach_u64VecFillRev_spec hm4raw
          (liveExprIn_mask_iff.mp (hH2Eq ▸ he2)) (rcReachMs_mask_iff.mp (hH2Eq ▸ hRe2'))
          hraw0 holdLen hnEq hnLe
          (Q := fun (hd, ()) m5 =>
            ∀ revArgs' mSp', revArgs'.length = n.toNat → (array64 raw revArgs' ⋆ Eq mSp') m5 →
              (∀ p ∈ revArgs', ∃ aE, LiveExprIn H2 p aE ∧ RcReachMs cfg.R_env R H2 p) →
              cont raw n hd m5)
          (fun hd hdE ptrs m5 hlen _ _ _ hm5 revArgs' mSp' hrevLen hm5' hRevReach => by
            have hArrP : ∃ Rp, (array64 raw ptrs ⋆ Rp) m5 := by
              rcases hm5 with ⟨mF, _, _, _, _, _, _, _, _, _, _, _, _, hmF, _, _, _, _, _, _, _,
                _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem5⟩
              rw [bufF, ite_eq_right hraw0] at hmF
              unfold UnivTcWhnfDeepWpBase.u64VecMem at hmF
              have ⟨R5, h0⟩ : ∃ R5, (Eq mF ⋆ R5) m5 := ⟨_, by fperm hmem5⟩
              have h1 := sep_mono (fun _ heq => heq ▸ hmF) h0
              exact ⟨_, by fperm h1⟩
            obtain ⟨Rp, hArrP⟩ := hArrP
            have hEqPtrs : ptrs = revArgs' :=
              array64_eq_of_sep (hlen.trans hrevLen.symm) hArrP hm5'
            subst hEqPtrs
            have htok' : UnivTcWhnfDeepWpBase.BufTok A raw capB ptrs := fun hr => by
              have ⟨h1, h2, h3, h4⟩ := htok hr; exact ⟨h1, h2, by rwa [hlen, ← holdLen], h4⟩
            exact hCont raw n capB ptrs hd m5 (fun h => absurd h hraw0) (by omega) htok'
              (fun _ => ⟨by omega, hRevReach⟩) ⟨H2raw, hm5, hH2Eq⟩)
        rcases hFill0 with ⟨hd, revArgs, old', mSp, Rsp, hrevLen, hold', hlt, hsp, hRsp, hmSp, hF⟩
        have hRevR : ∀ p ∈ revArgs, ∃ aE, LiveExprIn H2 p aE ∧ RcReachMs cfg.R_env R H2 p := by
          have hRaw := lkAppRevArgsMem_reach hmSp (msReach_to_liveHeapInv hm4raw)
            (hrevLen.trans hnEq) (liveExprIn_mask_iff.mp (hH2Eq ▸ he2))
            (rcReachMs_mask_iff.mp (hH2Eq ▸ hRe2)) hsp
          intro p hp
          obtain ⟨aE, haE, hRa⟩ := hRaw p hp
          exact ⟨aE, hH2Eq ▸ liveExprIn_mask_iff.mpr haE, hH2Eq ▸ rcReachMs_mask_iff.mpr hRa⟩
        have hFillReal : TypeChecker.EngineWpState.lkTcU64VecFillRevSpec (e, raw, n, ()) m4
            (fun (hd, ()) m5 => cont raw n hd m5) (fun _ _ _ _ => False) :=
          ⟨hd, revArgs, old', mSp, Rsp, hrevLen, hold', hlt, hsp, hRsp, hmSp,
            fun m5 hm5 => hF m5 hm5 revArgs mSp hrevLen hm5 hRevR⟩
        exact ⟨_, sfMpzBoundLe_lift_tier1 api hΓ₀ (by omega) (by omega) (by decide)
          (sfMpzBoundLe_lift_asm (sfAssemblyCore_whnfRecCompiledSpecs Ψ).has_u64VecFillRev
            _ _ _ _ hFillReal),
          fun _ _ hp => hp⟩

private theorem sfMpzBoundLe_semAt_unfoldDef_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    {cfg : SfTcMemSafeCfg} {rawBase : AllocMap}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    {Ψ : CodeSpecEnv} {Γ₀ : Env}
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    (hAcc : cfg.hooks ≠ 0#64 → SfMemSafeAccelReachExtOk cfg Ψ rawBase extInv)
    {k : Nat} (hk : minFloor + tcMemSafeL2ExtDepth * stepCost ≤ k) (hmb : k ≤ maxB)
    {H R A F d kf e eE m} {Q : Post t1}
    (hm : SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H R A F d kf m)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H'
        (if r = 0#64 then R else rcAdd1 R r) A F d kf m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    semAt Γ₀ k "lk_tc_unfold_definition" t2 t1 (cfg.tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hs0 := sfMpzBoundLe_lowerOps_compiled_rawExt cfg rawBase extInv
    (fun hle h => extMono hle h) (fun h => extFramed h) Ψ hAcc
  have hNonUnf := sfMpzBoundLe_lift_nonUnfold_externs api hΓ₀ (k := k - stepCost)
    (by unfold tcMemSafeL2ExtDepth at hk; omega) (by omega)
  have hFnMem : { lk_sf_tc_unfold_definition with name := "lk_tc_unfold_definition" } ∈
      lkSfTcEngineSccMod.fns := by
    have hInOwn : lk_tc_unfold_definition ∈ lkTcEngineOwn_fns := by
      simp only [lkTcEngineOwn_fns, List.mem_append]
      refine Or.inl (Or.inl (Or.inl (Or.inl ?_)))
      dsimp only [lkTcState_fns, lkTcStateSrc_fns]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
    refine List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨lk_tc_unfold_definition, List.mem_filter.mpr ⟨hInOwn, rfl⟩, rfl⟩)
  have hLift : ∀ {nm as bs xs m0} {k0 : Post bs} (idx : Nat),
      lkTcFullRecExterns[idx]? = some (Extern.mk nm as bs) →
      (nm != "lk_tc_unfold_definition") = true →
      sfMpzBoundLeCompiledEnv Ψ nm as bs xs m0 k0 (fun _ _ _ _ => False) →
      cCall (semAt Γ₀ (k - stepCost)) nm as bs xs k0 m0 := fun {nm as bs xs m0 k0} idx hget hne h =>
    ⟨_, hNonUnf ⟨nm, as, bs⟩ (List.mem_of_getElem? hget)
      (fun heq => by dsimp only at heq; rw [heq] at hne; cases hne) xs m0 k0 _ h,
      fun _ _ hp => hp⟩
  have hAfter : ∀ {H1 m1}, MsStep cfg.R_env R H H1 →
      SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H1 R A F d kf m1 →
      cCall (semAt Γ₀ (k - stepCost)) "lk_obj_tag" t1 [i32] (e, ()) (fun (t, ()) m2 =>
        if t = 5#32 then
          cCall (semAt Γ₀ (k - stepCost)) "lk_sf_tc_unfold_app_spine" t2 t1 (cfg.tc, e, ()) Q m2
        else
          cCall (semAt Γ₀ (k - stepCost)) "lk_tc_unfold_definition_core" t2 t1
            (cfg.tc, e, ()) Q m2) m1 := fun {H1 m1} hst1 hm1 => by
    have he1 := liveExprIn_msStep hst1 hRe he
    have hRe1 := rcReachMs_step (hs0.inv.inv_noDangling hm)
      (fun _ => hs0.inv.inv_live_R hm) hst1 hRe
    refine hLift 0 rfl rfl (hs0.inv.tag_expr_ok hm1 he1
      fun t h0 h1 h2 h3 h4 _ h6 h7 _ h9 h10 h11 hall => ?_)
    dsimp only
    by_cases ht5 : t = 5#32
    · rw [ite_eq_left ht5]
      exact ⟨_, msReach_unfoldAppSpine_semAt api (rawBase := rawBase) (extInv := extInv)
        (fun hle h => extMono hle h) (fun h => extFramed h) hΓ₀ hAcc (k := k - stepCost)
        (by unfold tcMemSafeL2ExtDepth at hk; omega) (by omega) hm1 he1 hRe1
        fun r H2 m2 hst2 hm2 hr => hQ r H2 m2 (msStep_trans_inv hs0.inv hm hst1 hst2) hm2 hr,
        fun _ _ hp => hp⟩
    · rw [ite_eq_right ht5]
      have hneApp : BitVec.ofNat 32 (lkExprTag eE) ≠ 5#32 := by
        rcases hall with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
          ⟨nm, ty, val, b, nd, rfl⟩
        · obtain ⟨_, rfl⟩ := h0 rfl; simp [lkExprTag]
        · obtain ⟨_, rfl⟩ := h3 rfl; simp [lkExprTag]
        · obtain ⟨_, rfl⟩ := h2 rfl; simp [lkExprTag]
        · obtain ⟨_, _, _, _, rfl⟩ := h7 rfl; simp [lkExprTag]
        · obtain ⟨_, _, rfl⟩ := h4 rfl; simp [lkExprTag]
        · obtain ⟨_, _, _, _, rfl⟩ := h6 rfl; simp [lkExprTag]
        · obtain ⟨_, rfl⟩ := h9 rfl; simp [lkExprTag]
        · obtain ⟨_, _, rfl⟩ := h10 rfl; simp [lkExprTag]
        · obtain ⟨_, rfl⟩ := h1 rfl; simp [lkExprTag]
        · obtain ⟨_, _, _, rfl⟩ := h11 rfl; simp [lkExprTag]
        · exact absurd rfl ht5
        · simp [lkExprTag]
      exact ⟨_, msReach_unfoldCore_semAt api (rawBase := rawBase) (extInv := extInv)
        (fun hle h => extMono hle h) (fun h => extFramed h)
        hΓ₀ hAcc (k := k - stepCost)
        (by unfold tcMemSafeL2ExtDepth at hk; omega) (by omega) hm1 he1 hRe1 hneApp
        fun r H2 m2 hst2 hm2 hr => hQ r H2 m2 (msStep_trans_inv hs0.inv hm hst1 hst2) hm2 hr,
        fun _ _ hp => hp⟩
  obtain ⟨R0, hR0⟩ := sfTcInv_tcStRtHooks hm
  refine api.hstep Γ₀ k
    { lk_sf_tc_unfold_definition with name := "lk_tc_unfold_definition" }
    hFnMem (by unfold tcMemSafeL2ExtDepth at hk; omega)
    (by unfold tcMemSafeL2ExtDepth at hk; omega) hmb (cfg.tc, e, ()) m Q _
    (lk_sf_tc_unfold_definition_cCall_wp (semAt Γ₀ (k - stepCost)) hR0 ?_)
  by_cases hhk : cfg.hooks = 0#64
  · rw [ite_eq_left hhk]
    exact hAfter (msStep_refl cfg.R_env R H) hm
  · rw [ite_eq_right hhk]
    refine hLift 11 rfl rfl (hs0.expr.accelDispatch_ok hm he hRe fun ar H1 m1 hst1 hm1 har => ?_)
    obtain ⟨err, Re, hme⟩ := hs0.inv.inv_err hm1
    refine ⟨err, Re, hme, ?_⟩
    by_cases herr : err ≠ 0#32
    · rw [ite_eq_left herr]
      by_cases har0 : ar ≠ 0#64
      · rw [ite_eq_left har0]; rw [ite_eq_right har0] at hm1
        refine hLift 3 rfl rfl (hs0.inv.dec_ok hm1 fun _ H2 m2 hst2 hm2 => ?_)
        exact hQ 0#64 H2 m2 (msStep_trans_inv hs0.inv hm hst1 hst2)
          (by rw [ite_eq_left rfl]; exact hm2) (fun h => absurd rfl h)
      · rw [ite_eq_right har0]
        have harEq : ar = 0#64 := Classical.not_not.mp har0
        rw [ite_eq_left harEq] at hm1
        exact hQ 0#64 H1 m1 hst1 (by rw [ite_eq_left rfl]; exact hm1) (fun h => absurd rfl h)
    · rw [ite_eq_right herr]
      by_cases har0 : ar ≠ 0#64
      · rw [ite_eq_left har0]; exact hQ ar H1 m1 hst1 hm1 har
      · rw [ite_eq_right har0]
        have harEq : ar = 0#64 := Classical.not_not.mp har0
        rw [ite_eq_left harEq] at hm1
        exact hAfter hst1 hm1

public section

/-! ## 4. Closed `TcMemSafeLower` on `semAt` & All-7 `semL2 Γ₀` Master Theorems -/

/-- **Parametric `153/153` `TcMemSafeLower` Directly in `semAt Γ₀ (minFloor + 5 * stepCost)`:**
lifts ALL `153/153` fields of `sfMpzBoundLe_lowerOps_compiled_rawExt` onto compiled Layer-2
`semAt Γ₀ (minFloor + 5 * stepCost)` over caller's `(rawBase, extInv)`! -/
theorem sfMpzBoundLe_lowerOps_semAt_rawExt
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (cfg : SfTcMemSafeCfg) (rawBase : AllocMap)
    (extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (Ψ : CodeSpecEnv) {Γ₀ : Env}
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    (hAcc : cfg.hooks ≠ 0#64 → SfMemSafeAccelReachExtOk cfg Ψ rawBase extInv)
    (hB : minFloor + tcMemSafeL2ExtDepth * stepCost ≤ maxB) :
    TcMemSafeLower cfg.R_env cfg.rt cfg.pool cfg.st cfg.tc cfg.M
      (SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv)
      (semAt Γ₀ (minFloor + tcMemSafeL2ExtDepth * stepCost)) :=
  tcMemSafeLower_map_env
    (sfMpzBoundLe_lowerOps_compiled_rawExt cfg rawBase extInv
      (fun hle h => extMono hle h) (fun h => extFramed h) Ψ hAcc)
    (sfMpzBoundLe_lift_nonUnfold_externs api hΓ₀
      (by unfold tcMemSafeL2ExtDepth; omega) hB)
    (fun hm he hRe hQ =>
      sfMpzBoundLe_semAt_unfoldDef_ok api (rawBase := rawBase) (extInv := extInv)
        (fun hle h => extMono hle h) (fun h => extFramed h)
        hΓ₀ hAcc (Nat.le_refl _) hB hm he hRe hQ)

/-- **Closed `153/153` `TcMemSafeLower` Directly in `semAt Γ₀ (minFloor + 5 * stepCost)`:**
100% backwards-compatible specialization of `sfMpzBoundLe_lowerOps_semAt_rawExt`! -/
theorem sfMpzBoundLe_lowerOps_semAt
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (cfg : SfTcMemSafeCfg) (Ψ : CodeSpecEnv) {Γ₀ : Env}
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    (hAcc : cfg.hooks ≠ 0#64 → SfMemSafeAccelReachErrZeroOk cfg Ψ)
    (hB : minFloor + tcMemSafeL2ExtDepth * stepCost ≤ maxB) :
    TcMemSafeLower cfg.R_env cfg.rt cfg.pool cfg.st cfg.tc cfg.M
      (SfTcMemSafeInvAtMemReachClean cfg Ψ)
      (semAt Γ₀ (minFloor + tcMemSafeL2ExtDepth * stepCost)) :=
  sfMpzBoundLe_lowerOps_semAt_rawExt api cfg AllocMap.empty (sfDefaultHooksExtInv cfg Ψ)
    (fun hle h => sfDefaultHooksExtInv_mono hle h) (fun h => sfDefaultHooksExtInv_framed h)
    Ψ hΓ₀ (fun hp => sfMemSafeAccelReachErrZeroOk_to_ext hp (hAcc hp)) hB

/-- **Parametric `semAt` All-7 TC Entry Total Memory-Safety Theorem** over caller's
`(rawBase, extInv)` directly in `semAt Γ₀ (minFloor + tcMemSafeDagConst cfg.M * (fl + 1) *
stepCost)`! -/
theorem sfMpzBoundLe_budgetApi_7entries_semAt_rawExt
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (cfg : SfTcMemSafeCfg) (rawBase : AllocMap)
    (extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (Ψ : CodeSpecEnv) {Γ₀ : Env}
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    (hAcc : cfg.hooks ≠ 0#64 → SfMemSafeAccelReachExtOk cfg Ψ rawBase extInv)
    {fl : Nat} (hB : minFloor + tcMemSafeDagConst cfg.M * (fl + 1) * stepCost ≤ maxB) :
    let Γ := semAt Γ₀ (minFloor + tcMemSafeDagConst cfg.M * (fl + 1) * stepCost)
    let invMs := SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv
    (∀ {H R A F d k e lp eE lps m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      LiveLpsIn H lp lps → HeapReach H (rcSupp cfg.R_env) lp →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
      Γ "lk_tc_check" t3 t1 (cfg.tc, e, lp, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e s eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      LkLiveObjAtH H s → (s = 0#64 ∨ RcReachMs cfg.R_env R H s) →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) → Q (r, ()) m') →
      Γ "lk_tc_ensure_sort" t3 t1 (cfg.tc, e, s, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      (∀ res H' m', MsStep cfg.R_env R H H' → invMs H' R A F d k m' →
        (res ≠ 2#32 → ∃ k' < k, invMs H' R A F d k' m') → Q (res, ()) m') →
      Γ "lk_tc_is_prop" t2 [i32] (cfg.tc, e, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k t s tE sE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H t tE → RcReachMs cfg.R_env R H t →
      LiveExprIn H s sE → RcReachMs cfg.R_env R H s →
      (∀ res H' m', MsStep cfg.R_env R H H' → invMs H' R A F d k m' → Q (res, ()) m') →
      Γ "lk_tc_is_def_eq" t3 [i32] (cfg.tc, t, s, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
      Γ "lk_tc_whnf" t2 t1 (cfg.tc, e, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ k' < k, invMs H' (rcAdd1 R r) A F d k' m' ∧
          ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
      Γ "lk_tc_infer" t2 t1 (cfg.tc, e, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e s eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      LkLiveObjAtH H s → (s = 0#64 ∨ RcReachMs cfg.R_env R H s) →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) → Q (r, ()) m') →
      Γ "lk_tc_ensure_sort_core" t3 t1 (cfg.tc, e, s, ()) m Q (fun _ _ _ _ => False)) := by
  have h5le : minFloor + tcMemSafeL2ExtDepth * stepCost ≤ maxB := by
    have h1 : tcMemSafeL2ExtDepth ≤ tcMemSafeDagConst cfg.M * (fl + 1) := by
      unfold tcMemSafeL2ExtDepth tcMemSafeDagConst
      have h2 : 13 * (cfg.M + 2) * 1 ≤ 13 * (cfg.M + 2) * (fl + 1) :=
        Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.zero_le fl))
      omega
    have h3 := Nat.mul_le_mul_right stepCost h1
    omega
  exact lkTcFullMemSafe_budgetApi_semAt api lkTcFullRecMod_fns_sub_lkSfTcEngineSccMod
    (sfMpzBoundLe_lowerOps_semAt_rawExt api cfg rawBase extInv
      (fun hle h => extMono hle h) (fun h => extFramed h) Ψ hΓ₀ hAcc h5le) (Nat.le_refl _)
    (fun k hk _ ex _ xs m Q X h => api.hbmono Γ₀ _ k hk ex.name ex.as ex.rs xs m Q X h) hB

/-- **Master Unified (Plain + Mode-V) `semAt` All-7 TC Entry Total Memory-Safety Theorem:**
100% backwards-compatible specialization of `sfMpzBoundLe_budgetApi_7entries_semAt_rawExt`! -/
theorem sfMpzBoundLe_budgetApi_7entries_semAt
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (cfg : SfTcMemSafeCfg) (Ψ : CodeSpecEnv) {Γ₀ : Env}
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    (hAcc : cfg.hooks ≠ 0#64 → SfMemSafeAccelReachErrZeroOk cfg Ψ)
    {fl : Nat} (hB : minFloor + tcMemSafeDagConst cfg.M * (fl + 1) * stepCost ≤ maxB) :
    let Γ := semAt Γ₀ (minFloor + tcMemSafeDagConst cfg.M * (fl + 1) * stepCost)
    let invMs := SfTcMemSafeInvAtMemReachClean cfg Ψ
    (∀ {H R A F d k e lp eE lps m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      LiveLpsIn H lp lps → HeapReach H (rcSupp cfg.R_env) lp →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
      Γ "lk_tc_check" t3 t1 (cfg.tc, e, lp, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e s eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      LkLiveObjAtH H s → (s = 0#64 ∨ RcReachMs cfg.R_env R H s) →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) → Q (r, ()) m') →
      Γ "lk_tc_ensure_sort" t3 t1 (cfg.tc, e, s, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      (∀ res H' m', MsStep cfg.R_env R H H' → invMs H' R A F d k m' →
        (res ≠ 2#32 → ∃ k' < k, invMs H' R A F d k' m') → Q (res, ()) m') →
      Γ "lk_tc_is_prop" t2 [i32] (cfg.tc, e, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k t s tE sE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H t tE → RcReachMs cfg.R_env R H t →
      LiveExprIn H s sE → RcReachMs cfg.R_env R H s →
      (∀ res H' m', MsStep cfg.R_env R H H' → invMs H' R A F d k m' → Q (res, ()) m') →
      Γ "lk_tc_is_def_eq" t3 [i32] (cfg.tc, t, s, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
      Γ "lk_tc_whnf" t2 t1 (cfg.tc, e, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ k' < k, invMs H' (rcAdd1 R r) A F d k' m' ∧
          ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
      Γ "lk_tc_infer" t2 t1 (cfg.tc, e, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e s eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      LkLiveObjAtH H s → (s = 0#64 ∨ RcReachMs cfg.R_env R H s) →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) → Q (r, ()) m') →
      Γ "lk_tc_ensure_sort_core" t3 t1 (cfg.tc, e, s, ()) m Q (fun _ _ _ _ => False)) :=
  sfMpzBoundLe_budgetApi_7entries_semAt_rawExt api cfg AllocMap.empty
    (sfDefaultHooksExtInv cfg Ψ) (fun hle h => sfDefaultHooksExtInv_mono hle h)
    (fun h => sfDefaultHooksExtInv_framed h) Ψ hΓ₀
    (fun hp => sfMemSafeAccelReachErrZeroOk_to_ext hp (hAcc hp)) hB

/-- **Parametric `semL2 Γ₀` All-7 TC Entry Total Memory-Safety Theorem
(`sfMpzBoundLe_budgetApi_7entries_rawExt`):**
for ANY `api`, `rawBase`, monotone framed `extInv`, `hΓ₀`, and `fl` within `maxB`, ALL `7`
top-level TC entry points hold directly in `semL2 Γ₀` over `SfTcMemSafeInvAtMemReachCleanEx`! -/
theorem sfMpzBoundLe_budgetApi_7entries_rawExt
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (cfg : SfTcMemSafeCfg) (rawBase : AllocMap)
    (extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (Ψ : CodeSpecEnv) {Γ₀ : Env}
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    (hAcc : cfg.hooks ≠ 0#64 → SfMemSafeAccelReachExtOk cfg Ψ rawBase extInv)
    {fl : Nat} (hB : minFloor + tcMemSafeDagConst cfg.M * (fl + 1) * stepCost ≤ maxB) :
    let invMs := SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv
    (∀ {H R A F d k e lp eE lps m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      LiveLpsIn H lp lps → HeapReach H (rcSupp cfg.R_env) lp →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
      semL2 Γ₀ "lk_tc_check" t3 t1 (cfg.tc, e, lp, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e s eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      LkLiveObjAtH H s → (s = 0#64 ∨ RcReachMs cfg.R_env R H s) →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) → Q (r, ()) m') →
      semL2 Γ₀ "lk_tc_ensure_sort" t3 t1 (cfg.tc, e, s, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      (∀ res H' m', MsStep cfg.R_env R H H' → invMs H' R A F d k m' →
        (res ≠ 2#32 → ∃ k' < k, invMs H' R A F d k' m') → Q (res, ()) m') →
      semL2 Γ₀ "lk_tc_is_prop" t2 [i32] (cfg.tc, e, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k t s tE sE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H t tE → RcReachMs cfg.R_env R H t →
      LiveExprIn H s sE → RcReachMs cfg.R_env R H s →
      (∀ res H' m', MsStep cfg.R_env R H H' → invMs H' R A F d k m' → Q (res, ()) m') →
      semL2 Γ₀ "lk_tc_is_def_eq" t3 [i32] (cfg.tc, t, s, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
      semL2 Γ₀ "lk_tc_whnf" t2 t1 (cfg.tc, e, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ k' < k, invMs H' (rcAdd1 R r) A F d k' m' ∧
          ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
      semL2 Γ₀ "lk_tc_infer" t2 t1 (cfg.tc, e, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e s eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      LkLiveObjAtH H s → (s = 0#64 ∨ RcReachMs cfg.R_env R H s) →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) → Q (r, ()) m') →
      semL2 Γ₀ "lk_tc_ensure_sort_core" t3 t1 (cfg.tc, e, s, ()) m Q (fun _ _ _ _ => False)) := by
  have h5le : minFloor + tcMemSafeL2ExtDepth * stepCost ≤ maxB := by
    have h1 : tcMemSafeL2ExtDepth ≤ tcMemSafeDagConst cfg.M * (fl + 1) := by
      unfold tcMemSafeL2ExtDepth tcMemSafeDagConst
      have h2 : 13 * (cfg.M + 2) * 1 ≤ 13 * (cfg.M + 2) * (fl + 1) :=
        Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.zero_le fl))
      omega
    have h3 := Nat.mul_le_mul_right stepCost h1
    omega
  exact lkTcFullMemSafe_budgetApi api lkTcFullRecMod_fns_sub_lkSfTcEngineSccMod
    (sfMpzBoundLe_lowerOps_semAt_rawExt api cfg rawBase extInv
      (fun hle h => extMono hle h) (fun h => extFramed h) Ψ hΓ₀ hAcc h5le) (Nat.le_refl _)
    (fun k hk _ ex _ xs m Q X h => api.hbmono Γ₀ _ k hk ex.name ex.as ex.rs xs m Q X h) hB

/-- **Parametric Plain-Mode (`cfg.hooks = 0#64`, `0` `hAcc`) `semL2 Γ₀` All-7 TC Entry Theorem
(`sfMpzBoundLe_budgetApi_plain_7entries_rawExt`)** over caller's `(rawBase, extInv)`! -/
theorem sfMpzBoundLe_budgetApi_plain_7entries_rawExt
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (cfg : SfTcMemSafeCfg) (rawBase : AllocMap)
    (extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (Ψ : CodeSpecEnv) {Γ₀ : Env}
    (hPlain : cfg.hooks = 0#64)
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    {fl : Nat} (hB : minFloor + tcMemSafeDagConst cfg.M * (fl + 1) * stepCost ≤ maxB) :
    let invMs := SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv
    (∀ {H R A F d k e lp eE lps m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      LiveLpsIn H lp lps → HeapReach H (rcSupp cfg.R_env) lp →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
      semL2 Γ₀ "lk_tc_check" t3 t1 (cfg.tc, e, lp, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e s eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      LkLiveObjAtH H s → (s = 0#64 ∨ RcReachMs cfg.R_env R H s) →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) → Q (r, ()) m') →
      semL2 Γ₀ "lk_tc_ensure_sort" t3 t1 (cfg.tc, e, s, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      (∀ res H' m', MsStep cfg.R_env R H H' → invMs H' R A F d k m' →
        (res ≠ 2#32 → ∃ k' < k, invMs H' R A F d k' m') → Q (res, ()) m') →
      semL2 Γ₀ "lk_tc_is_prop" t2 [i32] (cfg.tc, e, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k t s tE sE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H t tE → RcReachMs cfg.R_env R H t →
      LiveExprIn H s sE → RcReachMs cfg.R_env R H s →
      (∀ res H' m', MsStep cfg.R_env R H H' → invMs H' R A F d k m' → Q (res, ()) m') →
      semL2 Γ₀ "lk_tc_is_def_eq" t3 [i32] (cfg.tc, t, s, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
      semL2 Γ₀ "lk_tc_whnf" t2 t1 (cfg.tc, e, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ k' < k, invMs H' (rcAdd1 R r) A F d k' m' ∧
          ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
      semL2 Γ₀ "lk_tc_infer" t2 t1 (cfg.tc, e, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e s eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      LkLiveObjAtH H s → (s = 0#64 ∨ RcReachMs cfg.R_env R H s) →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) → Q (r, ()) m') →
      semL2 Γ₀ "lk_tc_ensure_sort_core" t3 t1 (cfg.tc, e, s, ()) m Q (fun _ _ _ _ => False)) :=
  sfMpzBoundLe_budgetApi_7entries_rawExt api cfg rawBase extInv
    (fun hle h => extMono hle h) (fun h => extFramed h) Ψ hΓ₀ (fun h => absurd hPlain h) hB

/-- **Master Unified (Plain + Mode-V) `semL2 Γ₀` All-7 TC Entry Total Memory-Safety Theorem
(`sfMpzBoundLe_budgetApi_7entries`):**
100% backwards-compatible specialization of `sfMpzBoundLe_budgetApi_7entries_rawExt`! -/
theorem sfMpzBoundLe_budgetApi_7entries
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (cfg : SfTcMemSafeCfg) (Ψ : CodeSpecEnv) {Γ₀ : Env}
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    (hAcc : cfg.hooks ≠ 0#64 → SfMemSafeAccelReachErrZeroOk cfg Ψ)
    {fl : Nat} (hB : minFloor + tcMemSafeDagConst cfg.M * (fl + 1) * stepCost ≤ maxB) :
    let invMs := SfTcMemSafeInvAtMemReachClean cfg Ψ
    (∀ {H R A F d k e lp eE lps m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      LiveLpsIn H lp lps → HeapReach H (rcSupp cfg.R_env) lp →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
      semL2 Γ₀ "lk_tc_check" t3 t1 (cfg.tc, e, lp, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e s eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      LkLiveObjAtH H s → (s = 0#64 ∨ RcReachMs cfg.R_env R H s) →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) → Q (r, ()) m') →
      semL2 Γ₀ "lk_tc_ensure_sort" t3 t1 (cfg.tc, e, s, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      (∀ res H' m', MsStep cfg.R_env R H H' → invMs H' R A F d k m' →
        (res ≠ 2#32 → ∃ k' < k, invMs H' R A F d k' m') → Q (res, ()) m') →
      semL2 Γ₀ "lk_tc_is_prop" t2 [i32] (cfg.tc, e, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k t s tE sE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H t tE → RcReachMs cfg.R_env R H t →
      LiveExprIn H s sE → RcReachMs cfg.R_env R H s →
      (∀ res H' m', MsStep cfg.R_env R H H' → invMs H' R A F d k m' → Q (res, ()) m') →
      semL2 Γ₀ "lk_tc_is_def_eq" t3 [i32] (cfg.tc, t, s, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
      semL2 Γ₀ "lk_tc_whnf" t2 t1 (cfg.tc, e, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ k' < k, invMs H' (rcAdd1 R r) A F d k' m' ∧
          ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
      semL2 Γ₀ "lk_tc_infer" t2 t1 (cfg.tc, e, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e s eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      LkLiveObjAtH H s → (s = 0#64 ∨ RcReachMs cfg.R_env R H s) →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) → Q (r, ()) m') →
      semL2 Γ₀ "lk_tc_ensure_sort_core" t3 t1 (cfg.tc, e, s, ()) m Q (fun _ _ _ _ => False)) :=
  sfMpzBoundLe_budgetApi_7entries_rawExt api cfg AllocMap.empty
    (sfDefaultHooksExtInv cfg Ψ) (fun hle h => sfDefaultHooksExtInv_mono hle h)
    (fun h => sfDefaultHooksExtInv_framed h) Ψ hΓ₀
    (fun hp => sfMemSafeAccelReachErrZeroOk_to_ext hp (hAcc hp)) hB

/-- **Master Plain-Mode (`cfg.hooks = 0#64`) `semL2 Γ₀` All-7 TC Entry Total Memory-Safety Theorem
(`sfMpzBoundLe_budgetApi_plain_7entries`):**
100% backwards-compatible specialization of `sfMpzBoundLe_budgetApi_plain_7entries_rawExt`! -/
theorem sfMpzBoundLe_budgetApi_plain_7entries
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (cfg : SfTcMemSafeCfg) (Ψ : CodeSpecEnv) {Γ₀ : Env}
    (hPlain : cfg.hooks = 0#64)
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    {fl : Nat} (hB : minFloor + tcMemSafeDagConst cfg.M * (fl + 1) * stepCost ≤ maxB) :
    let invMs := SfTcMemSafeInvAtMemReachClean cfg Ψ
    (∀ {H R A F d k e lp eE lps m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      LiveLpsIn H lp lps → HeapReach H (rcSupp cfg.R_env) lp →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
      semL2 Γ₀ "lk_tc_check" t3 t1 (cfg.tc, e, lp, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e s eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      LkLiveObjAtH H s → (s = 0#64 ∨ RcReachMs cfg.R_env R H s) →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) → Q (r, ()) m') →
      semL2 Γ₀ "lk_tc_ensure_sort" t3 t1 (cfg.tc, e, s, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      (∀ res H' m', MsStep cfg.R_env R H H' → invMs H' R A F d k m' →
        (res ≠ 2#32 → ∃ k' < k, invMs H' R A F d k' m') → Q (res, ()) m') →
      semL2 Γ₀ "lk_tc_is_prop" t2 [i32] (cfg.tc, e, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k t s tE sE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H t tE → RcReachMs cfg.R_env R H t →
      LiveExprIn H s sE → RcReachMs cfg.R_env R H s →
      (∀ res H' m', MsStep cfg.R_env R H H' → invMs H' R A F d k m' → Q (res, ()) m') →
      semL2 Γ₀ "lk_tc_is_def_eq" t3 [i32] (cfg.tc, t, s, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
      semL2 Γ₀ "lk_tc_whnf" t2 t1 (cfg.tc, e, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ k' < k, invMs H' (rcAdd1 R r) A F d k' m' ∧
          ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
      semL2 Γ₀ "lk_tc_infer" t2 t1 (cfg.tc, e, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e s eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      LkLiveObjAtH H s → (s = 0#64 ∨ RcReachMs cfg.R_env R H s) →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) → Q (r, ()) m') →
      semL2 Γ₀ "lk_tc_ensure_sort_core" t3 t1 (cfg.tc, e, s, ()) m Q (fun _ _ _ _ => False)) :=
  sfMpzBoundLe_budgetApi_plain_7entries_rawExt api cfg AllocMap.empty
    (sfDefaultHooksExtInv cfg Ψ) (fun hle h => sfDefaultHooksExtInv_mono hle h)
    (fun h => sfDefaultHooksExtInv_framed h) Ψ hPlain hΓ₀ hB

end

-- 100% direct `#assert_std3` on EVERY public declaration:
#assert_std3 sfMpzBoundLe_lift_nonUnfold_externs
#assert_std3 sfMpzBoundLe_lowerOps_semAt_rawExt
#assert_std3 sfMpzBoundLe_lowerOps_semAt
#assert_std3 sfMpzBoundLe_budgetApi_7entries_semAt_rawExt
#assert_std3 sfMpzBoundLe_budgetApi_7entries_semAt
#assert_std3 sfMpzBoundLe_budgetApi_7entries_rawExt
#assert_std3 sfMpzBoundLe_budgetApi_plain_7entries_rawExt
#assert_std3 sfMpzBoundLe_budgetApi_7entries
#assert_std3 sfMpzBoundLe_budgetApi_plain_7entries

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepMemSafeTop
