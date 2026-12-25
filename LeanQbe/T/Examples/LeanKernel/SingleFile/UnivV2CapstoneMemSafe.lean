/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CacheDriverPlug
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Layer1bGlueTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverBodyCloseSafe
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Capstone Memory-Safety Collapse (`SingleFile/UnivV2CapstoneMemSafe`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom rules, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new open hypothesis
`structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **`86 / 86` (`100.0%`!) ZERO-EXTERN `SimpleInductV2` Total Safety + `Γ1b` Lifting:**
   - `v2SimpleIndL12ExternsOk_wired86` & `lk_sf_v2_ad_add_inductive_wired86_total_safe`:
     composes MR 182's `v2SimpleIndL12ExternsOk_wired85` with MR 184's
     `sfL2_has_tc_state_clear_caches_v2` (**ZERO** remaining extern hypotheses!).
   - `v2PlainTc5SafeEx_of_budgetApi_Γ1b`, `v2SimpleIndL12ExternsOk_wired86_Γ1b`, &
     `lk_sf_v2_ad_add_inductive_wired86_Γ1b_total_safe`: lifts ALL `86 / 86` externs and all `5`
     Plain TC entries directly onto `Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro)
     lkSfAccHookMod.fns` (**ZERO `hΓ1b`**, **ZERO `hTcClrC`**, **ZERO extern hypotheses**!).
   - `v2IndDispatch_of_wired86_Γ1b`: discharges `lkTcAddInductiveExtSpec Ψ_ad` for BOTH Plain
     (`hooks = 0#64`) AND Mode-V (`hooks = blk + 400#64`) directly from
     `lk_sf_v2_ad_add_inductive_wired86_Γ1b_total_safe`!
2. **Unconditional `0`-`hΓ1b`, `0`-`hCacheWfBridge` Plain & Mode-V `4`-Adapter Safety at `Γ1b`:**
   - `v2AdPlain_4adapters_Γ1b_uncond`: discharges ALL `4` Plain V2 TC adapters over
     `v2AdPlainRunMem` directly in `sfV2AdTcEnv ro Ψ semL2 Γ1b` (**ZERO `hΓ1b`**,
     **ZERO `hCacheWfBridge`**, **ZERO `hTcClrC`**!).
   - `v2AdMvPlug_4adapters_Γ1b_uncond`: composes MR 185's `lkSfV2Ad4_budgetApi_Γ1b_v2Plug_live`
     with MR 184's `v2AdMvPlug_cacheWfBridge_holds` directly in `sfV2AdTcEnv ro Ψ semL2 Γ1b`
     (**ZERO `hΓ1b`**, **ZERO `hCacheWfBridge`**, **ZERO `hCbMiss`**, **ZERO `hNb5Safe`**!).
3. **Compile-Time `#eval`-Verified `0`-Hypothesis (`isForall = false` Raw & `Meta.whnf`) Arch-Free
   Master Witness (`lk_sf_v2_capstone_mem_safe_zero_hyp`).**
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneMemSafe

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.Std3CleanCacheWp Env.AddDeclProofs Env.QuotProofs
open TypeChecker.State TypeChecker.Spec TypeChecker.LocalCtxProofs TypeChecker.EngineProofs
open TypeChecker.EngineWpState hiding SpecMono lkCps lkCps_mono wp_call_m
open Accel.Hook.Spec
open Kernel KernelV2 SimpleInductV2 Wp Wp2 FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL1Check
open FullWpL2Api FullWpL2Plain FullWpL3Plain NativeBinCb NativeBinWpCore NativeBinWp NativeBinMulti
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeHelpersWp8
open UnivDecodeBridgeWpBase
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaDriverWpModeV
open UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec
open UnivDeclStepTotalSafeAddDeclBase
open UnivTcCicEnvWpInv (SfTcDyn SfTcCaches)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec lkTwoZoneExt_malloc_buf lkTwoZoneExt_free_buf)
open UnivTcCicEnvWpCtors (lkLitMkExtSpec lkExprMkLitExtSpec lkExprMkAppExtSpec lkExprMkConstExtSpec)
open UnivTcCicUnifiedWpBase (rcUnit lkEnvLiveMemVerCov sfTcCachesMapRc)
open UnivTcCicUnifiedWpExprEq (lkExprEqualHeapSpec)
open UnivTcWhnfDeepWpBase (LkLiveObjAtH rcAdd1 rcSupp rcFull)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open UnivTcTotalTermBase (SfTcMemSafeCfg LiveLctxChainMemSafe MsStep RcReachMs SfMemSafeCachesWf)
open UnivMpzBoundLeBase (LkHeapStrictSub LkHeapMpzBoundWfOnReach lkHeapReachPart)
open UnivMpzBoundLeReach (SfTcMemSafeInvAtMemReachCleanEx lkHeapMaskTwoZone
  liveExprIn_mask_iff liveLpsIn_mask_iff rcReachMs_mask_iff)
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv)
open UnivTcBudgetStepSoundL1 (sfTcReachL1Fns sfTcReachL1Names sfL1L2_checks_all)
open UnivTcBudgetStepSoundScc (sfBudSccCovers_b sfCheckDisj5 sfLiveTree)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivTcBudgetStepMemSafeWitness (sfBudgetWitApi sfBudgetWitSemL2 sfBudgetWitM0PlainMaxB)
open UnivTcCacheExitBase UnivTcCacheExitSafe
open UnivModeVTotalSafeCb (lkCpp0MkProdNatNatGenSpec lkCpp0MkResOkPairGenSpec)
open UnivV2AccelTcSafeBase (lkSfV2AllocTcSpec lkSfV2ClampMrd lkSfV2ClampFuel)
open UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open UnivV2AccelTcSafeTop (sfV2AdTcEnv sfV2AdTcEnv_has_ad_check sfV2AdTcEnv_has_ad_ensure_sort
  sfV2AdTcEnv_has_ad_is_prop sfV2AdTcEnv_has_ad_is_def_eq)
open UnivV2AccelTcSafeTopBridgeBase (lkTcDestroyExtCoreSpec SfV2AdPreInv sfV2AdBridge_tcInit_mono
  sfV2AdBridge_writeOptU32_step sfV2AdBridge_tcMem_to_region120)
open UnivV2AccelTcPlugRo UnivV2AccelTcPlugRo3 UnivV2AccelTcPlugStd3
open UnivV2AccelTcPlugBridge UnivV2AccelTcPlugTop
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeAddIndBase
open UnivV2SimpleIndSafeTcAdapters
  (v2_extFramed_cell32_upd v2_cacheBufs_mem_td v2ExtFramed_of_split)
open UnivV2SimpleIndSafeTop
open UnivV2CapstoneWireInd (sfL2_has_v2_tc_destroy)
open UnivV2CapstoneWireInd2
open UnivV2CacheDriverPlug
open UnivV2Layer1bGlue
open UnivV2Layer1bGlueTop
open UnivV2DriverWpModeV (lkSfV2ModeVBlkInv)
open UnivV2DriverBodyCloseSafe
open UnivV2DriverWpWitness (v2WitRo)
open UnivLeafUpdQuotSafeUpdWitness (wit_lkSfRtLiveMod_nodup)
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2CapstoneMemSafe leaked arch imports: {arch.toList}"

/-! ## 0. Private Helpers -/

private theorem cm_dagConst_pos : 2 ≤ tcMemSafeDagConst 0 * (128 + 1) := by
  unfold tcMemSafeDagConst; decide

private theorem cm_sfCanonΓL1_le_Γ1b (ro : RoState) (Ψ1b : CodeSpecEnv) :
    Env.le (sfCanonΓL1 lkSfRtLiveMod ro)
      (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) := by
  have hD := sfBudSccCovers_b.2; simp only [sfCheckDisj5, Bool.and_eq_true] at hD
  have hdom1 : EnvDomSub (sfCanonΓL1 lkSfRtLiveMod ro) (lkSfRtLiveMod.fns.map Fn.name) := by
    unfold sfCanonΓL1
    simpa only [List.append_nil] using
      envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec) (fns := lkSfRtLiveMod.fns) envDomSub_bot
  have hx1 : EnvXFree (sfCanonΓL1 lkSfRtLiveMod ro) := by
    unfold sfCanonΓL1; exact foldFnEnv_xFree _ _ _ _
  have hNotLive : ∀ nm ∈ lkSfAccHookMod.fns.map Fn.name, nm ∉ lkSfRtLiveMod.fns.map Fn.name := by
    intro nm hnm hlive
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hlive
    have h1 := List.all_eq_true.mp hD.1.1.1.2 f.name hnm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
    have h2 := List.all_eq_true.mp hD.1.1.1.1.1.1.1 f.name
      (List.contains_iff_mem.mp (List.mem_filter.mp hf).2)
    rw [h1.1] at h2; cases h2
  exact foldFnEnv_le hx1 hdom1 (listNodup_nodup hD.1.1.1.1.1.2) hNotLive

private theorem cm_botΨ_mono : ∀ p a b, Env.QuotProofs.SpecMono (sfBotCodeSpec p a b) :=
  fun _ _ _ _ _ _ _ _ _ h => h.elim

private theorem cm_botΨ_le (Ψ1b : CodeSpecEnv) :
    ∀ p a b x m0 P E, sfBotCodeSpec p a b x m0 P E → Ψ1b p a b x m0 P E :=
  fun _ _ _ _ _ _ _ h => h.elim

private def cm_envOr (Γ₁ Γ₂ : Env) : Env :=
  fun f a b xs m Q X => Γ₁ f a b xs m Q X ∨ Γ₂ f a b xs m Q X

private def cm_l1ReachNotInL2 : List SigEntry :=
  [ ("c0_mheap_malloc", [i64, i64], [i64]), ("c0_mheap_free", [i64, i64], []),
    ("lk_is_scalar", [i64], [i32]), ("lk_obj_tag", [i64], [i32]),
    ("lk_ctor_get", [i64, i32], [i64]), ("lk_inc", [i64], []),
    ("lk_dec", [i64, i64], [i32]), ("lk_box", [i64], [i64]),
    ("lk_alloc_string", [i64, i64, i64, i64], [i64]), ("lk_name_anon", [], [i64]),
    ("lk_name_eq", [i64, i64, i64], [i32]), ("lk_name_mk_str", [i64, i64, i64], [i64]),
    ("lk_list_nil", [], [i64]), ("lk_list_cons", [i64, i64, i64], [i64]),
    ("lk_level_zero", [], [i64]), ("lk_level_is_geq", [i64, i64, i64, i64], [i32]),
    ("lk_level_is_never_zero", [i64, i64], [i32]),
    ("lk_level_normalizes_to_zero", [i64, i64], [i32]),
    ("lk_expr_has_fvar", [i64], [i32]), ("lk_expr_has_loose_bvars", [i64], [i32]),
    ("lk_expr_binder_info", [i64], [i32]),
    ("lk_expr_instantiate1", [i64, i64, i64], [i64]),
    ("lk_expr_eqv", [i64, i64, i64, i64], [i32]),
    ("lk_expr_mk_sort", [i64, i64], [i64]), ("lk_expr_mk_const", [i64, i64, i64], [i64]),
    ("lk_expr_mk_app", [i64, i64, i64], [i64]),
    ("lk_lctx_find_decl", [i64, i64], [i64]),
    ("lk_lctx_mk_pi", [i64, i64, i64, i64, i64, i32], [i64]),
    ("lk_lctx_mk_lambda", [i64, i64, i64, i64, i64, i32], [i64]),
    ("lk_cinfo_lparams", [i64], [i64]), ("lk_cinfo_type", [i64], [i64]),
    ("lk_env_find_rt", [i64, i64, i64, i64], [i64]) ]

private theorem cm_l1Reach_sigs_ok :
    (cm_l1ReachNotInL2.all fun s =>
      (sfTcReachL1Fns.map Fn.sig).contains s &&
      !(lkSfTcEngineSccMod.fns.map Fn.name).contains s.1) = true := by t_kernel_rfl

private def cm_l1DirectNotInL2 : List Sym :=
  [ "lk_name_append_after", "lk_name_append_index_after", "lk_name_replace_prefix",
    "lk_mk_rec_name", "lk_list_len", "lk_level_mk_param", "lk_level_lparams_to_levels",
    "lk_expr_has_mvar", "lk_expr_check_structural", "lk_expr_infer_implicit",
    "lk_lctx_init", "lk_lctx_destroy", "lk_lctx_get_type", "lk_lctx_mk_cdecl_fresh",
    "lk_ldecl_user_name", "lk_ngen_init_kernel_fresh", "lk_ngen_destroy",
    "lk_decl_kind", "lk_decl_is_unsafe_induct", "lk_decl_induct_lparams",
    "lk_decl_induct_nparams", "lk_decl_induct_types", "lk_indtype_name",
    "lk_indtype_type", "lk_indtype_ctors", "lk_indtype_is_impredicative",
    "lk_indtype_is_k", "lk_indtype_has_projections", "lk_indtype_has_eta",
    "lk_indtype_has_large_elim", "lk_ctor_decl_name", "lk_ctor_decl_type",
    "lk_cval_mk", "lk_ax_val_mk", "lk_induct_val_mk", "lk_induct_val_finish",
    "lk_ctor_val_mk", "lk_ctor_val_set_unsafe", "lk_rec_rule_mk", "lk_rec_val_mk",
    "lk_rec_val_finish", "lk_cinfo_mk_ax", "lk_cinfo_mk_induct", "lk_cinfo_mk_ctor",
    "lk_cinfo_mk_rec", "lk_env_contains", "lk_env_add_const", "lk_env_erase",
    "lk_env_update_clean_induct_block" ]

private theorem cm_l1Direct_not_in_l2 :
    (cm_l1DirectNotInL2.all fun s =>
      !(lkSfTcEngineSccMod.fns.map Fn.name).contains s) = true := by t_kernel_rfl

private theorem cm_l2Mem_3 :
    "lk_tc_state_clear_caches" ∈ lkSfTcEngineSccMod.fns.map Fn.name ∧
    "lk_tc_init" ∈ lkSfTcEngineSccMod.fns.map Fn.name ∧
    "lk_tc_destroy" ∈ lkSfTcEngineSccMod.fns.map Fn.name := by decide

private theorem cm_reach_sig_lift {ro : RoState} {Ψ1b : CodeSpecEnv}
    {nm : Sym} {as bs : List Ty} (hIn : cm_l1ReachNotInL2.contains (nm, as, bs) = true)
    {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X1 X : XPost}
    (h : sfMpzBoundLeCompiledEnv sfBotCodeSpec nm as bs xs m Q X1) :
    foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns nm as bs xs m Q X := by
  have hAll := List.all_eq_true.mp cm_l1Reach_sigs_ok (nm, as, bs) (List.contains_iff_mem.mp hIn)
  simp only [Bool.and_eq_true] at hAll
  obtain ⟨f, hf, hsig⟩ := List.mem_map.mp (List.contains_iff_mem.mp hAll.1)
  have h1 : f.name = nm := congrArg Prod.fst hsig
  have h2 : f.as = as := congrArg (fun t => t.2.1) hsig
  have h3 : f.rs = bs := congrArg (fun t => t.2.2) hsig
  subst h1 h2 h3
  exact cm_sfCanonΓL1_le_Γ1b ro Ψ1b _ _ _ xs m Q X
    (sfMpzBoundLeCompiledEnv_reachL1_le_sfCanonΓL1 ro cm_botΨ_mono hf h)

private theorem cm_reach_notInL2 {nm : Sym} {as bs : List Ty}
    (hIn : cm_l1ReachNotInL2.contains (nm, as, bs) = true) :
    nm ∉ lkSfTcEngineSccMod.fns.map Fn.name := by
  have hAll := List.all_eq_true.mp cm_l1Reach_sigs_ok (nm, as, bs) (List.contains_iff_mem.mp hIn)
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hAll
  intro hm; rw [List.contains_iff_mem.mpr hm] at hAll; cases hAll.2

private theorem cm_direct_notInL2 {nm : Sym} (hIn : cm_l1DirectNotInL2.contains nm = true) :
    nm ∉ lkSfTcEngineSccMod.fns.map Fn.name := by
  have hAll := List.all_eq_true.mp cm_l1Direct_not_in_l2 nm (List.contains_iff_mem.mp hIn)
  simp only [Bool.not_eq_true'] at hAll
  intro hm; rw [List.contains_iff_mem.mpr hm] at hAll; cases hAll

private theorem cm_or_to_extSem {semL2 : Env → Env} {ro : RoState} {Ψ1b : CodeSpecEnv}
    {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hIn : cm_l1ReachNotInL2.contains (nm, as, bs) = true)
    (hHas : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
      (cm_envOr (sfMpzBoundLeCompiledEnv sfBotCodeSpec)
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns))).Has nm S) :
    (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
      (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)).Has nm S := by
  have hnin := cm_reach_notInL2 hIn
  intro xs m Q X hs
  have h0 := hHas xs m Q X hs
  dsimp only [extendSemEnv] at h0 ⊢
  rw [ite_eq_right hnin] at h0 ⊢
  rcases h0 with h1 | h2
  · exact cm_reach_sig_lift hIn h1
  · exact h2

private theorem cm_l1_to_extSem {semL2 : Env → Env} {ro : RoState} {Ψ1b : CodeSpecEnv}
    {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hIn : cm_l1DirectNotInL2.contains nm = true)
    (hHas : (sfCanonΓL1 lkSfRtLiveMod ro).Has nm S) :
    (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
      (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)).Has nm S := by
  have hnin := cm_direct_notInL2 hIn
  have hx1 : EnvXFree (sfCanonΓL1 lkSfRtLiveMod ro) := by
    unfold sfCanonΓL1; exact foldFnEnv_xFree _ _ _ _
  intro xs m Q X hs
  dsimp only [extendSemEnv]; rw [ite_eq_right hnin]
  exact cm_sfCanonΓL1_le_Γ1b ro Ψ1b _ _ _ xs m Q _ (hx1 _ _ _ xs m Q X _ (hHas xs m Q X hs))

private theorem cm_plainTc5_budgetApi_5entries_Γ1b
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ1b : CodeSpecEnv)
    (hB : minFloor + tcMemSafeDagConst 0 * (128 + 1) * stepCost ≤ maxB)
    {rt pool envRaw stRaw tcRaw lh ln mrd fuel : BitVec 64} {safety : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxNodes : List (BitVec 64)} {rest : Bag} {F_slack F : Mem 64 → Prop} {m : Mem 64}
    (hrtNe : rt ≠ 0#64) (htc8Ne : tcRaw + 8#64 ≠ 0#64) (hflLe : fuel.toNat ≤ 128)
    (hEnv : sfSafeEnvInv (H, ext) envRaw envData) (hTc : sfSafeTcInv (H, ext) stRaw envRaw td)
    (hVer : td.envVer = lkTcEnvVerTag envRaw envData.ver)
    (hAr : v2EnvRecArityOk (H, ext) envData) (hNg : td.ngIdx.toNat ≤ 0xFFFFFFFF)
    (hLctx : LiveLctxChainMemSafe H lctxNodes lh)
    (hInv : v2HeapInv H (bagAdd (v2BagOfOptPtr lh) (bagAdd td.bag (bagAdd envData.bag rest))))
    (hSplit : v2ExtFramedSplit ext tcRaw stRaw envRaw envData td F)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      sfTcMem tcRaw stRaw lh ln pool safety 0#32 0#64 0#64 mrd fuel
        0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
      td.mem (H, ext) stRaw rt pool envRaw ⋆ envData.mem (H, ext) envRaw ⋆ F_slack ⋆ F) m) :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    let R_all := bagAdd (v2BagOfOptPtr lh) (bagAdd td.bag (bagAdd envData.bag rest))
    let H_clean := lkHeapMaskTwoZone (lkHeapReachPart H (rcSupp R_all))
    ∃ (lkenv : LkEnv) (cfg : SfTcMemSafeCfg) (rawBase : AllocMap)
      (extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop),
      cfg.tc = tcRaw ∧ cfg.st = stRaw ∧ cfg.rt = rt ∧ cfg.pool = pool ∧
      cfg.envP = envRaw ∧ cfg.envVer = envData.ver ∧ cfg.hooks = 0#64 ∧
      cfg.M = 0 ∧ cfg.R_env = bagAdd envData.bag rest ∧ cfg.lkenv = lkenv ∧
      v2Mr128BridgePin H ext tcRaw stRaw envRaw envData td rest F_slack F cfg rawBase extInv ∧
      SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H_clean (fun _ => 0)
        AllocMap.empty emp lctxNodes.length fuel.toNat m ∧
      (∀ {e : BitVec 64} {eE : LkExpr} {Q : Post [i64]},
        LiveExprIn H e eE → HeapReach H (fun q => 0 < bagAdd envData.bag rest q) e →
        (∀ r H' m', MsStep cfg.R_env (fun _ => 0) H_clean H' →
          SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H'
            (if r = 0#64 then fun _ => 0 else rcAdd1 (fun _ => 0) r)
            AllocMap.empty emp lctxNodes.length fuel.toNat m' →
          (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
        semL2 Γ1b "lk_tc_whnf" [i64, i64] [i64] (tcRaw, e, ()) m Q (fun _ _ _ _ => False)) ∧
      (∀ {e : BitVec 64} {eE : LkExpr} {Q : Post [i64]},
        LiveExprIn H e eE → HeapReach H (fun q => 0 < bagAdd envData.bag rest q) e →
        (∀ r H' m', MsStep cfg.R_env (fun _ => 0) H_clean H' →
          SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H'
            (if r = 0#64 then fun _ => 0 else rcAdd1 (fun _ => 0) r)
            AllocMap.empty emp lctxNodes.length fuel.toNat m' →
          (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
        semL2 Γ1b "lk_tc_infer" [i64, i64] [i64] (tcRaw, e, ()) m Q (fun _ _ _ _ => False)) ∧
      (∀ {e lp : BitVec 64} {eE : LkExpr} {lps : List LkName} {Q : Post [i64]},
        LiveExprIn H e eE → HeapReach H (fun q => 0 < bagAdd envData.bag rest q) e →
        LiveLpsIn H lp lps → HeapReach H (fun q => 0 < bagAdd envData.bag rest q) lp →
        (∀ r H' m', MsStep cfg.R_env (fun _ => 0) H_clean H' →
          SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H'
            (if r = 0#64 then fun _ => 0 else rcAdd1 (fun _ => 0) r)
            AllocMap.empty emp lctxNodes.length fuel.toNat m' →
          (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
        semL2 Γ1b "lk_tc_check" [i64, i64, i64] [i64] (tcRaw, e, lp, ()) m Q
          (fun _ _ _ _ => False)) ∧
      (∀ {e s : BitVec 64} {eE : LkExpr} {Q : Post [i64]},
        LiveExprIn H e eE → HeapReach H (fun q => 0 < bagAdd envData.bag rest q) e →
        LkLiveObjAtH H s → (s = 0#64 ∨ HeapReach H (fun q => 0 < bagAdd envData.bag rest q) s) →
        (∀ r H' m', MsStep cfg.R_env (fun _ => 0) H_clean H' →
          SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H'
            (if r = 0#64 then fun _ => 0 else rcAdd1 (fun _ => 0) r)
            AllocMap.empty emp lctxNodes.length fuel.toNat m' →
          (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) → Q (r, ()) m') →
        semL2 Γ1b "lk_tc_ensure_sort" [i64, i64, i64] [i64] (tcRaw, e, s, ()) m Q
          (fun _ _ _ _ => False)) ∧
      (∀ {t s : BitVec 64} {tE sE : LkExpr} {Q : Post [i32]},
        LiveExprIn H t tE → HeapReach H (fun q => 0 < bagAdd envData.bag rest q) t →
        LiveExprIn H s sE → HeapReach H (fun q => 0 < bagAdd envData.bag rest q) s →
        (∀ res H' m', MsStep cfg.R_env (fun _ => 0) H_clean H' →
          SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H' (fun _ => 0)
            AllocMap.empty emp lctxNodes.length fuel.toNat m' → Q (res, ()) m') →
        semL2 Γ1b "lk_tc_is_def_eq" [i64, i64, i64] [i32] (tcRaw, t, s, ()) m Q
          (fun _ _ _ _ => False)) := by
  obtain ⟨lkenv, cfg, rawBase, extInv, htc, hst, hrt, hpl, henv, hvr, hhk, _, _, hM, hRenv, hlk,
    hPin, hExtMono, hExtFr, hInvC⟩ :=
    v2PlainTc5_enter_rawExt hrtNe htc8Ne hEnv hTc hVer hAr hNg hLctx hInv hSplit hm
  have h7 := sfMpzBoundLe_budgetApi_7entries_Γ1b_rawExt api ro cfg rawBase extInv
    (fun hle h => hExtMono hle h) (fun h => hExtFr h)
    cm_botΨ_mono (cm_botΨ_le Ψ1b) (fun h => absurd hhk h) (fl := 128) (hM ▸ hB)
  let R_all := bagAdd (v2BagOfOptPtr lh) (bagAdd td.bag (bagAdd envData.bag rest))
  let H_sub := lkHeapReachPart H (rcSupp R_all)
  have hLePart : LkHeapLeOn (HeapReach H (rcSupp R_all)) H H_sub := fun p o hp hH =>
    ⟨o, (by unfold H_sub lkHeapReachPart; rw [ite_eq_left hp]; exact hH), rfl, rfl, rfl, rfl⟩
  have hLiftR : ∀ {x : BitVec 64},
      HeapReach H (fun q => 0 < bagAdd envData.bag rest q) x →
      HeapReach H (rcSupp R_all) x := fun hr =>
    heapReach_mono_roots (fun q hq => by simp only [rcSupp, R_all, bagAdd] at hq ⊢; omega) hr
  have hReachMask : ∀ {x : BitVec 64},
      HeapReach H (fun q => 0 < bagAdd envData.bag rest q) x →
      RcReachMs cfg.R_env (fun _ => 0) (lkHeapMaskTwoZone H_sub) x := fun {x} hr => by
    rw [rcReachMs_mask_iff]
    have hr' : HeapReach H (rcSupp (rcFull cfg.R_env (fun _ => 0))) x :=
      heapReach_mono_roots (fun q hq => by simp only [rcSupp, rcFull, hRenv]; omega) hr
    exact UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _)
      (hLePart.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, rcFull, hRenv, R_all, bagAdd] at hq ⊢; omega) hp)
      (fun _ hq => TwoZoneReach.root hq) _ hr'
  have hReachEnvMask : ∀ {x : BitVec 64},
      HeapReach H (fun q => 0 < bagAdd envData.bag rest q) x →
      HeapReach (lkHeapMaskTwoZone H_sub) (rcSupp cfg.R_env) x := fun hr =>
    heapReach_mono_roots (fun q hq => by simp only [rcSupp, rcFull] at hq ⊢; omega)
      (hReachMask hr)
  refine ⟨lkenv, cfg, rawBase, extInv, htc, hst, hrt, hpl, henv, hvr, hhk, hM, hRenv, hlk, hPin,
    hInvC, ?_, ?_, ?_, ?_, ?_⟩
  · intro e eE Q he hre hQ
    exact htc ▸ h7.2.2.2.2.1 hflLe hInvC
      (liveExprIn_mask_iff.mpr (liveExprIn_mono_on hLePart (heapClosed_reach _ _) (hLiftR hre) he))
      (hReachMask hre) hQ
  · intro e eE Q he hre hQ
    exact htc ▸ h7.2.2.2.2.2.1 hflLe hInvC
      (liveExprIn_mask_iff.mpr (liveExprIn_mono_on hLePart (heapClosed_reach _ _) (hLiftR hre) he))
      (hReachMask hre)
      fun r H' m' hms hInv' hr => hQ r H' m' hms hInv' fun hne =>
        let ⟨_, _, _, rE, hrE⟩ := hr hne; ⟨rE, hrE⟩
  · intro e lp eE lps Q he hre hlp hrlp hQ
    exact htc ▸ h7.1 hflLe hInvC
      (liveExprIn_mask_iff.mpr (liveExprIn_mono_on hLePart (heapClosed_reach _ _) (hLiftR hre) he))
      (hReachMask hre)
      (liveLpsIn_mask_iff.mpr (liveLpsIn_mono_on hLePart (heapClosed_reach _ _) (hLiftR hrlp) hlp))
      (hReachEnvMask hrlp) hQ
  · intro e s eE Q he hre hs hrs hQ
    have hsMask : LkLiveObjAtH (lkHeapMaskTwoZone H_sub) s := by
      rcases hrs with rfl | hrs'
      · exact Or.inl rfl
      · rcases hs with rfl | hsc | ⟨o, ho⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hsc)
        · exact Or.inr (Or.inr ⟨_, by
            unfold lkHeapMaskTwoZone H_sub lkHeapReachPart
            rw [ite_eq_left (hLiftR hrs'), ho]; rfl⟩)
    exact htc ▸ h7.2.1 hflLe hInvC
      (liveExprIn_mask_iff.mpr (liveExprIn_mono_on hLePart (heapClosed_reach _ _) (hLiftR hre) he))
      (hReachMask hre) hsMask (hrs.imp id fun h => hReachMask h) hQ
  · intro t s tE sE Q ht hrt' hs hrs hQ
    exact htc ▸ h7.2.2.2.1 hflLe hInvC
      (liveExprIn_mask_iff.mpr (liveExprIn_mono_on hLePart (heapClosed_reach _ _) (hLiftR hrt') ht))
      (hReachMask hrt')
      (liveExprIn_mask_iff.mpr (liveExprIn_mono_on hLePart (heapClosed_reach _ _) (hLiftR hrs) hs))
      (hReachMask hrs) hQ

public section

/-! ## 1. `86 / 86` (`100.0%`!) ZERO-EXTERN `SimpleInductV2` Total Safety & `Γ1b` Lifting -/

/-- **`86 / 86` (`100.0%`!) ZERO-EXTERN Discharge of `v2SimpleIndL12ExternsOk`
(`v2SimpleIndL12ExternsOk_wired86`):**
composes MR 182's `v2SimpleIndL12ExternsOk_wired85` (`85 / 86`) with MR 184's
`sfL2_has_tc_state_clear_caches_v2` (`86th / 86`), leaving **ZERO** remaining extern hypotheses! -/
theorem v2SimpleIndL12ExternsOk_wired86
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ : CodeSpecEnv) {Γ₀ : Env}
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ₀)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hB : minFloor + tcMemSafeDagConst 0 * (128 + 1) * stepCost ≤ maxB) :
    v2SimpleIndL12ExternsOk (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀) := by
  have h1step : minFloor + stepCost ≤ maxB := by
    have hm : 1 * stepCost ≤ tcMemSafeDagConst 0 * (128 + 1) * stepCost :=
      Nat.mul_le_mul_right stepCost (Nat.le_trans (by decide : 1 ≤ 2) cm_dagConst_pos)
    omega
  exact v2SimpleIndL12ExternsOk_wired85 api ro Ψ hΓ₀ hL1 hnd hB
    (sfL2_has_tc_state_clear_caches_v2 api hL1 hnd h1step)

/-- **`86 / 86` (`100.0%`!) ZERO-EXTERN `SimpleInductV2` Total Memory Safety
(`lk_sf_v2_ad_add_inductive_wired86_total_safe`):**
composes `v2SimpleIndL12ExternsOk_wired86` (`86 / 86`, **ZERO** remaining extern hypotheses!)
directly into `lk_sf_v2_ad_add_inductive_total_safe` over `sfV2SimpleIndEnv` (`M = 0`, `fuel = 128`,
`XPost := False`, `0` leaks!). -/
theorem lk_sf_v2_ad_add_inductive_wired86_total_safe
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ : CodeSpecEnv) {Γ₀ : Env} (rt pool : BitVec 64)
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ₀)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hB : minFloor + tcMemSafeDagConst 0 * (128 + 1) * stepCost ≤ maxB) :
    (sfV2SimpleIndEnv ro Ψ (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀)).Has
      "lk_sf_v2_ad_add_inductive" (lkSfV2AdAddInductiveSpec rt pool) :=
  lk_sf_v2_ad_add_inductive_total_safe api ro Ψ rt pool hΓ₀ hB
    (v2SimpleIndL12ExternsOk_wired86 api ro Ψ hΓ₀ hL1 hnd hB)

/-- **ZERO-`hΓ1b` Direct MR 128 `v2PlainTc5SafeEx` Discharge Directly Over `Γ1b`
(`v2PlainTc5SafeEx_of_budgetApi_Γ1b`):**
upgrades `v2PlainTc5SafeEx_of_budgetApi` directly onto real Layer-1/1b
`Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns` via MR 185's
`sfMpzBoundLe_budgetApi_7entries_Γ1b_rawExt` (**ZERO `hΓ1b`**, **ZERO cache-exit hyps!**). -/
theorem v2PlainTc5SafeEx_of_budgetApi_Γ1b
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ1b : CodeSpecEnv) (rt pool : BitVec 64)
    (hB : minFloor + tcMemSafeDagConst 0 * (128 + 1) * stepCost ≤ maxB) :
    v2PlainTc5SafeEx
      (semL2 (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)) rt pool := by
  have hExit : v2Mr128CacheExitBridge rt pool := v2Mr128CacheExitBridge_holds rt pool
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro H ext envRaw stRaw tcRaw lh ln mrd fuel e safety eE envData td lctxNodes rest F_slack F m
      Q hPre he hre hQ
    rcases hPre with ⟨hrtNe, htcNe, htc8Ne, hflLe, hEnv, hTc, hVer, hAr, hNg, hLctx, hInv, hSp, _,
      hm⟩
    obtain ⟨lkenv, cfg, rawBase, extInv, htc, hst, hrt, hpl, henv, hvr, hhk, hM, hRenv, hlk, hPin,
      hInvC, hWhnf, _, _, _, _⟩ :=
      cm_plainTc5_budgetApi_5entries_Γ1b api ro Ψ1b hB hrtNe htc8Ne hflLe
        hEnv hTc hVer hAr hNg hLctx hInv hSp hm
    exact hWhnf he hre fun r Hc' m' hStep hInvC' hrE => by
      obtain ⟨H', ext', lh', ln', lp', ds', er', lps', rd', mrd', fuel', err', pad',
        de1', de2', dnm', hooks', nms', td', hLiftE, hRest⟩ :=
        hExit hrtNe htcNe htc8Ne hflLe hEnv hTc hVer hAr hNg hLctx hInv hSp
          htc hst hrt hpl henv hvr hhk hM hRenv hlk hPin hInvC hStep hInvC'
      exact hQ r H' ext' m' ⟨lh', ln', lp', ds', er', lps', rd', mrd', fuel', err', pad',
        de1', de2', dnm', hooks', nms', td', hRest⟩
        (fun hne => let ⟨rE, hrE'⟩ := hrE hne; ⟨rE, hLiftE hrE'⟩)
  · intro H ext envRaw stRaw tcRaw lh ln mrd fuel e safety eE envData td lctxNodes rest F_slack F m
      Q hPre he hre hQ
    rcases hPre with ⟨hrtNe, htcNe, htc8Ne, hflLe, hEnv, hTc, hVer, hAr, hNg, hLctx, hInv, hSp, _,
      hm⟩
    obtain ⟨lkenv, cfg, rawBase, extInv, htc, hst, hrt, hpl, henv, hvr, hhk, hM, hRenv, hlk, hPin,
      hInvC, _, hInfer, _, _, _⟩ :=
      cm_plainTc5_budgetApi_5entries_Γ1b api ro Ψ1b hB hrtNe htc8Ne hflLe
        hEnv hTc hVer hAr hNg hLctx hInv hSp hm
    exact hInfer he hre fun r Hc' m' hStep hInvC' hrE => by
      obtain ⟨H', ext', lh', ln', lp', ds', er', lps', rd', mrd', fuel', err', pad',
        de1', de2', dnm', hooks', nms', td', hLiftE, hRest⟩ :=
        hExit hrtNe htcNe htc8Ne hflLe hEnv hTc hVer hAr hNg hLctx hInv hSp
          htc hst hrt hpl henv hvr hhk hM hRenv hlk hPin hInvC hStep hInvC'
      exact hQ r H' ext' m' ⟨lh', ln', lp', ds', er', lps', rd', mrd', fuel', err', pad',
        de1', de2', dnm', hooks', nms', td', hRest⟩
        (fun hne => let ⟨rE, hrE'⟩ := hrE hne; ⟨rE, hLiftE hrE'⟩)
  · intro H ext envRaw stRaw tcRaw lh ln mrd fuel e lp safety eE lps envData td lctxNodes rest
      F_slack F m Q hPre he hre hl hrl hQ
    rcases hPre with ⟨hrtNe, htcNe, htc8Ne, hflLe, hEnv, hTc, hVer, hAr, hNg, hLctx, hInv, hSp, _,
      hm⟩
    obtain ⟨lkenv, cfg, rawBase, extInv, htc, hst, hrt, hpl, henv, hvr, hhk, hM, hRenv, hlk, hPin,
      hInvC, _, _, hCheck, _, _⟩ :=
      cm_plainTc5_budgetApi_5entries_Γ1b api ro Ψ1b hB hrtNe htc8Ne hflLe
        hEnv hTc hVer hAr hNg hLctx hInv hSp hm
    exact hCheck he hre hl hrl fun r Hc' m' hStep hInvC' hrE => by
      obtain ⟨H', ext', lh', ln', lp', ds', er', lps', rd', mrd', fuel', err', pad',
        de1', de2', dnm', hooks', nms', td', hLiftE, hRest⟩ :=
        hExit hrtNe htcNe htc8Ne hflLe hEnv hTc hVer hAr hNg hLctx hInv hSp
          htc hst hrt hpl henv hvr hhk hM hRenv hlk hPin hInvC hStep hInvC'
      exact hQ r H' ext' m' ⟨lh', ln', lp', ds', er', lps', rd', mrd', fuel', err', pad',
        de1', de2', dnm', hooks', nms', td', hRest⟩
        (fun hne => let ⟨rE, hrE'⟩ := hrE hne; ⟨rE, hLiftE hrE'⟩)
  · intro H ext envRaw stRaw tcRaw lh ln mrd fuel e s safety eE envData td lctxNodes rest F_slack F
      m Q hPre he hre hs hrs hQ
    rcases hPre with ⟨hrtNe, htcNe, htc8Ne, hflLe, hEnv, hTc, hVer, hAr, hNg, hLctx, hInv, hSp, _,
      hm⟩
    obtain ⟨lkenv, cfg, rawBase, extInv, htc, hst, hrt, hpl, henv, hvr, hhk, hM, hRenv, hlk, hPin,
      hInvC, _, _, _, hSort, _⟩ :=
      cm_plainTc5_budgetApi_5entries_Γ1b api ro Ψ1b hB hrtNe htc8Ne hflLe
        hEnv hTc hVer hAr hNg hLctx hInv hSp hm
    exact hSort he hre hs hrs fun r Hc' m' hStep hInvC' hrE => by
      obtain ⟨H', ext', lh', ln', lp', ds', er', lps', rd', mrd', fuel', err', pad',
        de1', de2', dnm', hooks', nms', td', hLiftE, hRest⟩ :=
        hExit hrtNe htcNe htc8Ne hflLe hEnv hTc hVer hAr hNg hLctx hInv hSp
          htc hst hrt hpl henv hvr hhk hM hRenv hlk hPin hInvC hStep hInvC'
      exact hQ r H' ext' m' ⟨lh', ln', lp', ds', er', lps', rd', mrd', fuel', err', pad',
        de1', de2', dnm', hooks', nms', td', hRest⟩
        (fun hne => let ⟨uE, huE⟩ := hrE hne; ⟨uE, hLiftE huE⟩)
  · intro H ext envRaw stRaw tcRaw lh ln mrd fuel t s safety tE sE envData td lctxNodes rest F_slack
      F m Q hPre ht hrt' hs hrs hQ
    rcases hPre with ⟨hrtNe, htcNe, htc8Ne, hflLe, hEnv, hTc, hVer, hAr, hNg, hLctx, hInv, hSp, _,
      hm⟩
    obtain ⟨lkenv, cfg, rawBase, extInv, htc, hst, hrt, hpl, henv, hvr, hhk, hM, hRenv, hlk, hPin,
      hInvC, _, _, _, _, hDefEq⟩ :=
      cm_plainTc5_budgetApi_5entries_Γ1b api ro Ψ1b hB hrtNe htc8Ne hflLe
        hEnv hTc hVer hAr hNg hLctx hInv hSp hm
    exact hDefEq ht hrt' hs hrs fun res Hc' m' hStep hInvC' => by
      obtain ⟨H', ext', lh', ln', lp', ds', er', lps', rd', mrd', fuel', err', pad',
        de1', de2', dnm', hooks', nms', td', _, hRest⟩ :=
        hExit (r := 0#64) hrtNe htcNe htc8Ne hflLe hEnv hTc hVer hAr hNg hLctx hInv hSp
          htc hst hrt hpl henv hvr hhk hM hRenv hlk hPin hInvC hStep (by simpa using hInvC')
      exact hQ res H' ext' m' ⟨lh', ln', lp', ds', er', lps', rd', mrd', fuel', err', pad',
        de1', de2', dnm', hooks', nms', td', hRest⟩

/-- **`86 / 86` (`100.0%`!) ZERO-EXTERN & ZERO-`hΓ1b` Discharge Directly Over `Γ1b`
(`v2SimpleIndL12ExternsOk_wired86_Γ1b`):**
lifts ALL `86 / 86` extern obligations of `SimpleInductV2` directly into
`extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b` with **ZERO `hΓ1b`**,
**ZERO `hTcClrC`**, and **ZERO remaining extern hypotheses**! -/
theorem v2SimpleIndL12ExternsOk_wired86_Γ1b
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ1b : CodeSpecEnv)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hB : minFloor + tcMemSafeDagConst 0 * (128 + 1) * stepCost ≤ maxB) :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    v2SimpleIndL12ExternsOk (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b) := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let Γ_tmp := cm_envOr (sfMpzBoundLeCompiledEnv sfBotCodeSpec) Γ1b
  have hL1_1b : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ1b := cm_sfCanonΓL1_le_Γ1b ro Ψ1b
  have h86 := v2SimpleIndL12ExternsOk_wired86 api ro sfBotCodeSpec (Γ₀ := Γ_tmp)
    (fun _ _ _ _ _ _ _ h => Or.inl h)
    (fun _ _ _ _ _ _ _ h => Or.inr (hL1_1b _ _ _ _ _ _ _ h)) hnd hB
  rcases h86 with ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
      a16, a17, a18, a19, a20, a21⟩,
    ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
      b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27⟩,
    ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15,
      c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30⟩,
    ⟨d1, d2, d3, d4, d5, _, _, _⟩⟩
  have hL1_ext : ∀ {nm as bs} {S : Spec as bs}, cm_l1DirectNotInL2.contains nm = true →
      (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ_tmp).Has nm S →
      (sfCanonΓL1 lkSfRtLiveMod ro).Has nm S →
      (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b).Has nm S :=
    fun hIn _ hL1 => cm_l1_to_extSem hIn hL1
  have hDir : ∀ {nm as bs} {S : Spec as bs}, cm_l1DirectNotInL2.contains nm = true →
      (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ_tmp).Has nm S →
      (∀ xs m Q X, sfMpzBoundLeCompiledEnv sfBotCodeSpec nm as bs xs m Q X → False) →
      (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b).Has nm S := by
    intro nm as bs S hIn hHas hNo xs m Q X hs
    have hnin := cm_direct_notInL2 hIn
    have h0 := hHas xs m Q X hs
    dsimp only [extendSemEnv] at h0 ⊢; rw [ite_eq_right hnin] at h0 ⊢
    exact h0.elim (fun h => False.elim (hNo _ _ _ _ h)) id
  -- Direct L1 lifts for the 2 names outside `sfTcReachL1Fns` (`lk_list_len`, `lk_expr_has_mvar`)
  -- plus the 49 direct `sfCanonΓL1` lifts (passing through `Γ1b`)!
  have h1step : minFloor + stepCost ≤ maxB := by
    have hm : 1 * stepCost ≤ tcMemSafeDagConst 0 * (128 + 1) * stepCost :=
      Nat.mul_le_mul_right stepCost (Nat.le_trans (by decide : 1 ≤ 2) cm_dagConst_pos)
    omega
  have hClrL2 : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b).Has
      "lk_tc_state_clear_caches" v2TcClearCachesSpec := fun xs m Q _ hs => by
    dsimp only [extendSemEnv]; rw [ite_eq_left cm_l2Mem_3.1]
    exact sfL2_has_tc_state_clear_caches_v2 api hL1_1b hnd h1step xs m Q _ hs
  have hInitL2 : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b).Has
      "lk_tc_init" sfTcInitSpec := fun xs m Q _ hs => by
    dsimp only [extendSemEnv]; rw [ite_eq_left cm_l2Mem_3.2.1]
    have hAt := sfL2_has_tc_init api hL1_1b hnd (k := minFloor + stepCost)
      (Nat.le_add_right _ _) (Nat.le_add_left _ _) h1step
    exact api.hsem Γ1b _ _ _ xs m Q _
      (api.hbmono Γ1b (minFloor + stepCost) maxB h1step _ _ _ xs m Q _ (hAt xs m Q _ hs))
  have hDec1 : Γ1b.Has "lk_dec" lkDecExtCoreSpec := fun xs m Q X hs =>
    cm_reach_sig_lift (by decide)
      (UnivMpzBoundLeEnv.sfMpzBoundLe_lift_asm
        (UnivTcFullAssemblyWpBase.sfAssemblyCore_compiledCalleeEnv sfBotCodeSpec).hDecExt
        xs m Q X hs)
  have hLctxD1 : Γ1b.Has "lk_lctx_destroy" UnivV2SimpleIndSafeL1.lkLctxDestroyExtSpec :=
    fun xs m Q X hs => hL1_1b _ _ _ xs m Q X
      ((UnivV2SimpleIndSafeL1.sfCanonΓL1_has_v2_rec_lctx_lvl ro hnd).2.2.2.2.2.2.2.2.2.1
        xs m Q X hs)
  have hDestL2 : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b).Has
      "lk_tc_destroy" v2TcDestroySpec := fun xs m Q _ hs => by
    dsimp only [extendSemEnv]; rw [ite_eq_left cm_l2Mem_3.2.2]
    exact sfL2_has_v2_tc_destroy api hDec1 hLctxD1 hB xs m Q _ hs
  have hGet := UnivV2SimpleIndSafeL1.sfCanonΓL1_has_v2_getters ro hnd
  have hRec := UnivV2SimpleIndSafeL1.sfCanonΓL1_has_v2_rec_lctx_lvl ro hnd
  -- For the direct `sfCanonΓL1` L1 functions from `wired85`, pass them directly!
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨cm_or_to_extSem (by decide) a1, cm_or_to_extSem (by decide) a2,
      cm_or_to_extSem (by decide) a3, cm_or_to_extSem (by decide) a4,
      cm_or_to_extSem (by decide) a5, cm_or_to_extSem (by decide) a6,
      cm_or_to_extSem (by decide) a7, cm_or_to_extSem (by decide) a8,
      cm_or_to_extSem (by decide) a9, cm_or_to_extSem (by decide) a10,
      cm_or_to_extSem (by decide) a11, cm_or_to_extSem (by decide) a12,
      cm_l1_to_extSem (by decide)
        (UnivV2CapstoneWireInd2AlgNameBase.sfCanonΓL1_has_v2_name_append_after ro hnd),
      cm_l1_to_extSem (by decide)
        (UnivV2CapstoneWireInd2AlgNameBase.sfCanonΓL1_has_v2_name_append_index_after ro hnd),
      cm_l1_to_extSem (by decide)
        (UnivV2CapstoneWireInd2AlgName.sfCanonΓL1_has_v2_name_replace_prefix ro hnd),
      cm_l1_to_extSem (by decide)
        (UnivV2CapstoneWireInd2Builders.sfCanonΓL1_has_v2_mk_rec_name ro hnd),
      cm_or_to_extSem (by decide) a17,
      cm_l1_to_extSem (by decide) hGet.2.1,
      cm_or_to_extSem (by decide) a19, cm_or_to_extSem (by decide) a20,
      cm_or_to_extSem (by decide) a21⟩
  · exact ⟨cm_or_to_extSem (by decide) b1,
      cm_l1_to_extSem (by decide)
        (UnivV2CapstoneWireInd2Builders.sfCanonΓL1_has_v2_level_mk_param ro hnd),
      cm_l1_to_extSem (by decide)
        (UnivV2CapstoneWireInd2Builders.sfCanonΓL1_has_v2_lparams_to_levels ro hnd),
      cm_or_to_extSem (by decide) b4, cm_or_to_extSem (by decide) b5,
      cm_or_to_extSem (by decide) b6,
      cm_l1_to_extSem (by decide) (FullWpL1Env.sfCanonΓL1_has_expr_has_mvar ro hnd),
      cm_or_to_extSem (by decide) b8, cm_or_to_extSem (by decide) b9,
      cm_or_to_extSem (by decide) b10,
      cm_l1_to_extSem (by decide)
        (UnivV2CapstoneWireInd2Lctx.sfCanonΓL1_has_v2_expr_check_structural ro hnd),
      cm_or_to_extSem (by decide) b12, cm_or_to_extSem (by decide) b13,
      cm_l1_to_extSem (by decide)
        (UnivV2CapstoneWireInd2AlgExpr.sfCanonΓL1_has_v2_expr_infer_implicit ro hnd),
      cm_or_to_extSem (by decide) b15, cm_or_to_extSem (by decide) b16,
      cm_or_to_extSem (by decide) b17,
      cm_l1_to_extSem (by decide) (FullWpL1Env2.sfCanonΓL1_has_lctx_init ro hnd),
      cm_l1_to_extSem (by decide) (fun xs m Q X hs => hRec.2.2.2.2.2.2.2.2.2.1 xs m Q X
        (UnivV2CapstoneWireIndBase.v2_lctxDestroy_of_ext hs)),
      cm_or_to_extSem (by decide) b20,
      cm_l1_to_extSem (by decide) hRec.2.2.2.2.2.2.2.2.2.2.2.1,
      cm_l1_to_extSem (by decide)
        (UnivV2CapstoneWireIndLast2Lctx.v2_lctxMkCdeclFresh_of_compiled ro hnd),
      cm_or_to_extSem (by decide) b23, cm_or_to_extSem (by decide) b24,
      cm_l1_to_extSem (by decide) hGet.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      cm_l1_to_extSem (by decide) (UnivV2CapstoneWireInd2Lctx.sfCanonΓL1_has_v2_ngen_init ro hnd),
      cm_l1_to_extSem (by decide) (fun xs m Q X hs =>
        UnivArenaDriverWpExt.sfCanonΓL1_has_ngen_destroy_ext ro hnd xs m Q X
          (UnivV2CapstoneWireIndBase.v2_ngenDestroy_of_ext hs))⟩
  · exact ⟨cm_l1_to_extSem (by decide) (FullWpL1Env.sfCanonΓL1_has_decl_kind ro hnd),
      cm_l1_to_extSem (by decide) hGet.2.2.2.2.2.1,
      cm_l1_to_extSem (by decide) hGet.2.2.1,
      cm_l1_to_extSem (by decide) hGet.2.2.2.1,
      cm_l1_to_extSem (by decide) hGet.2.2.2.2.1,
      cm_l1_to_extSem (by decide) hGet.2.2.2.2.2.2.1,
      cm_l1_to_extSem (by decide) hGet.2.2.2.2.2.2.2.1,
      cm_l1_to_extSem (by decide) hGet.2.2.2.2.2.2.2.2.1,
      cm_l1_to_extSem (by decide) hGet.2.2.2.2.2.2.2.2.2.1,
      cm_l1_to_extSem (by decide) hGet.2.2.2.2.2.2.2.2.2.2.1,
      cm_l1_to_extSem (by decide) hGet.2.2.2.2.2.2.2.2.2.2.2.1,
      cm_l1_to_extSem (by decide) hGet.2.2.2.2.2.2.2.2.2.2.2.2.1,
      cm_l1_to_extSem (by decide) hGet.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      cm_l1_to_extSem (by decide) hGet.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      cm_l1_to_extSem (by decide) hGet.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      cm_or_to_extSem (by decide) c16,
      cm_or_to_extSem (by decide) c17,
      cm_l1_to_extSem (by decide) (UnivV2CapstoneWireInd2Ctors.sfCanonΓL1_has_v2_cval_mk ro hnd),
      cm_l1_to_extSem (by decide) (UnivV2CapstoneWireInd2Ctors.sfCanonΓL1_has_v2_ax_val_mk ro hnd),
      cm_l1_to_extSem (by decide)
        (UnivV2CapstoneWireInd2Ctors.sfCanonΓL1_has_v2_induct_val_mk ro hnd),
      cm_l1_to_extSem (by decide) (UnivV2CapstoneWireIndFin3.v2_inductValFinish_of_compiled ro hnd),
      cm_l1_to_extSem (by decide)
        (UnivV2CapstoneWireInd2Ctors.sfCanonΓL1_has_v2_ctor_val_mk ro hnd),
      cm_l1_to_extSem (by decide)
        (UnivV2CapstoneWireIndFin3.v2_ctorValSetUnsafe_of_compiled ro hnd),
      cm_l1_to_extSem (by decide)
        (UnivV2CapstoneWireInd2Ctors.sfCanonΓL1_has_v2_rec_rule_mk ro hnd),
      cm_l1_to_extSem (by decide) (UnivV2CapstoneWireInd2Ctors.sfCanonΓL1_has_v2_rec_val_mk ro hnd),
      cm_l1_to_extSem (by decide) (UnivV2CapstoneWireIndFin3.v2_recValFinish_of_compiled ro hnd),
      cm_l1_to_extSem (by decide)
        (UnivV2CapstoneWireInd2Ctors.sfCanonΓL1_has_v2_cinfo_mk_ax ro hnd),
      cm_l1_to_extSem (by decide)
        (UnivV2CapstoneWireInd2Ctors.sfCanonΓL1_has_v2_cinfo_mk_induct ro hnd),
      cm_l1_to_extSem (by decide)
        (UnivV2CapstoneWireInd2Ctors.sfCanonΓL1_has_v2_cinfo_mk_ctor ro hnd),
      cm_l1_to_extSem (by decide)
        (UnivV2CapstoneWireInd2Ctors.sfCanonΓL1_has_v2_cinfo_mk_rec ro hnd)⟩
  · exact ⟨cm_l1_to_extSem (by decide) (fun xs m Q X hs =>
        UnivDeclStepTotalSafeEnvBase.sfCanonΓL1_has_env_contains_local ro hnd xs m Q X
          (UnivV2CapstoneWireInd.v2_envContains_of_local hs)),
      cm_or_to_extSem (by decide) d2,
      cm_l1_to_extSem (by decide) (UnivV2CapstoneWireIndLast2.v2_envAddConst_of_compiled ro hnd),
      cm_l1_to_extSem (by decide) (UnivV2CapstoneWireInd2EnvMut.sfCanonΓL1_has_v2_env_erase ro hnd),
      cm_l1_to_extSem (by decide)
        (UnivV2CapstoneWireInd2EnvClean.sfCanonΓL1_has_v2_env_clean_induct_block ro hnd),
      hClrL2, hInitL2, hDestL2⟩

/-- **`86 / 86` (`100.0%`!) ZERO-EXTERN & ZERO-`hΓ1b` `SimpleInductV2` Total Memory Safety
Directly Over `Γ1b` (`lk_sf_v2_ad_add_inductive_wired86_Γ1b_total_safe`):**
discharges `lk_sf_v2_ad_add_inductive` (`lkSfV2AdAddInductiveSpec rt pool`) directly inside
`sfV2SimpleIndEnv ro Ψ (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b)` with
**ZERO `hΓ1b`**, **ZERO `hTcClrC`**, **ZERO cache-exit hyps**, and **ZERO extern hypotheses**! -/
theorem lk_sf_v2_ad_add_inductive_wired86_Γ1b_total_safe
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ Ψ1b : CodeSpecEnv) (rt pool : BitVec 64)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hB : minFloor + tcMemSafeDagConst 0 * (128 + 1) * stepCost ≤ maxB) :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    (sfV2SimpleIndEnv ro Ψ (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b)).Has
      "lk_sf_v2_ad_add_inductive" (lkSfV2AdAddInductiveSpec rt pool) :=
  lk_sf_v2_ad_add_inductive_env_total_safe ro Ψ _ rt pool
    (v2SimpleIndL12ExternsOk_wired86_Γ1b api ro Ψ1b hnd hB)
    (v2PlainTc5SafeEx_extendSemEnv (v2PlainTc5SafeEx_of_budgetApi_Γ1b api ro Ψ1b rt pool hB))

/-- **Unified Plain & Mode-V `lkTcAddInductiveExtSpec` Dispatch Hook Discharge from `86 / 86`
`SimpleInductV2` (`v2IndDispatch_of_wired86_Γ1b`):**
discharges `lkTcAddInductiveExtSpec Ψ_ad (rt, opsRaw, 0#64, envRaw, declPtr, ())` for BOTH
Plain (`hooks = 0#64`) AND Mode-V (`hooks = blk + 400#64`) directly from
`lk_sf_v2_ad_add_inductive_wired86_Γ1b_total_safe` (**ZERO `hΓ1b`, ZERO `hTcClrC`, ZERO externs**)!
-/
theorem v2IndDispatch_of_wired86_Γ1b
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ Ψ1b Ψ_ad : CodeSpecEnv)
    {rt hooks envRaw stRaw declPtr ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {le pad oe0 : BitVec 32} {H0 : LkHeapMap} {ext0 : AllocMap}
    {ed0 : LkDecodeEnvData} {td0 : LkDecodeTcStateData} {declV : LkDecl} {R0 : Bag}
    {F_rest : Mem 64 → Prop} {m : Mem 64} {Q : Post [.bool, i32]}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hB : minFloor + tcMemSafeDagConst 0 * (128 + 1) * stepCost ≤ maxB)
    (hΨAI : ∀ xs m0 Q0 X0,
      sfV2SimpleIndEnv ro Ψ
        (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
          (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns))
        "lk_sf_v2_ad_add_inductive" [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0
        (fun _ _ _ _ => False) →
      Ψ_ad pAI [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0 X0)
    (hOpsNe : opsRaw ≠ 0#64) (hOps48Ne : opsRaw + 48#64 ≠ 0#64) (hAINe : pAI ≠ 0#64)
    (hrtNe : rt ≠ 0#64) (hCtxNe : ctxRaw ≠ 0#64) (hEnvNe : envRaw ≠ 0#64)
    (hStNe : stRaw ≠ 0#64) (hDeclNe : declPtr ≠ 0#64)
    (hEnv : sfSafeEnvInv (H0, ext0) envRaw ed0)
    (hTc : sfSafeTcInv (H0, ext0) stRaw envRaw td0)
    (hAr : v2EnvRecArityOk (H0, ext0) ed0) (hNg : td0.ngIdx.toNat ≤ 0xFFFFFFFF)
    (hDecl : LiveDeclIn H0 declPtr declV) (hDeclR : HeapReach H0 (rcSupp R0) declPtr)
    (hInv : v2HeapInv H0 (bagAdd td0.bag (bagAdd ed0.bag R0)))
    (hSplit : v2ExtFramedSplit ext0 0#64 stRaw envRaw ed0 td0
      (lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le pad ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw oe0 0#32 ⋆ F_rest))
    (hFr : LkExtFramed ext0
      (td0.mem (H0, ext0) stRaw rt 0#64 envRaw ⋆ ed0.mem (H0, ext0) envRaw ⋆
       lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le pad ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw oe0 0#32 ⋆ F_rest))
    (hm : (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆
      td0.mem (H0, ext0) stRaw rt 0#64 envRaw ⋆ ed0.mem (H0, ext0) envRaw ⋆
      lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le pad ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw oe0 0#32 ⋆ F_rest) m)
    (hQ : ∀ (ok : Bool) (err : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap)
        (ed' : LkDecodeEnvData) (td' : LkDecodeTcStateData) (errSlot' : BitVec 32) (m' : Mem 64),
      LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H' →
      (∀ q c, (q = stRaw ∨ q = envRaw ∨ ∀ mF, (lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le pad ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ F_rest) mF → q ∈ mF) →
        q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → ext' q = some c) →
      sfSafeEnvInv (H', ext') envRaw ed' → sfSafeTcInv (H', ext') stRaw envRaw td' →
      v2EnvRecArityOk (H', ext') ed' → td'.ngIdx.toNat ≤ 0xFFFFFFFF →
      v2HeapInv H' (bagAdd td'.bag (bagAdd ed'.bag R0)) →
      (∃ mF',
        (lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le pad ⋆
         lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot' 0#32 ⋆ F_rest) mF' ∧
        v2ExtFramedSplit ext' 0#64 stRaw envRaw ed' td' (Eq mF') ∧
        LkExtFramed ext'
          (td'.mem (H', ext') stRaw rt 0#64 envRaw ⋆ ed'.mem (H', ext') envRaw ⋆ Eq mF') ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
         td'.mem (H', ext') stRaw rt 0#64 envRaw ⋆ ed'.mem (H', ext') envRaw ⋆ Eq mF') m') →
      Q (ok, err, ()) m') :
    lkTcAddInductiveExtSpec Ψ_ad (rt, opsRaw, 0#64, envRaw, declPtr, ()) m Q
      (fun _ _ _ _ => False) := by
  let F_ops := cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆
    cell64 (opsRaw + 16#64) pIP ⋆ cell64 (opsRaw + 24#64) pDE ⋆
    cell64 (opsRaw + 32#64) pAI ⋆ cell64 (opsRaw + 40#64) ctxRaw ⋆
    cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_rest
  dsimp only [lkTcAddInductiveExtSpec]
  rw [ite_eq_right hOpsNe]
  refine ⟨pAI, _, by unfold lkAddDeclTcOpsMem at hm; fperm hm, ?_⟩
  rw [ite_eq_right hAINe]
  refine ⟨ctxRaw, oe0,
    LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆
    td0.mem (H0, ext0) stRaw rt 0#64 envRaw ⋆ ed0.mem (H0, ext0) envRaw ⋆
    lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le pad ⋆
    cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
    cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
    cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_rest,
    by unfold lkAddDeclTcOpsMem at hm; fperm hm, fun mw hmw => ?_⟩
  have hFcall : ∀ e : BitVec 32,
      (sfCtxMem ctxRaw stRaw hooks 64#64 128#64 le pad ⋆
        (if opsRaw + 48#64 = 0#64 then emp else cell (t := i32) (opsRaw + 48#64) e) ⋆ F_ops) =
      (lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le pad ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw e 0#32 ⋆ F_rest) := fun e => by
    rw [ite_eq_right hOps48Ne]; funext mx; apply propext; constructor
    · intro h; dsimp only [F_ops] at h; unfold sfCtxMem at h; unfold lkSfCtxMem lkAddDeclTcOpsMem
      fperm h
    · intro h; dsimp only [F_ops]; unfold lkSfCtxMem lkAddDeclTcOpsMem at h; unfold sfCtxMem
      fperm h
  have hSplit0 : v2ExtFramedSplit ext0 0#64 stRaw envRaw ed0 td0
      (sfCtxMem ctxRaw stRaw hooks 64#64 128#64 le pad ⋆
        (if opsRaw + 48#64 = 0#64 then emp
         else cell (t := i32) (opsRaw + 48#64) 0#32) ⋆ F_ops) := by
    intro q c hqc
    rcases hSplit q c hqc with h1 | h2 | h3 | h4 | h5 | h6
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
    · right; right; right; right; right
      exact v2_ai_outMem_dom_eq (oe1 := oe0) (oe2 := 0#32) (by rw [hFcall oe0]; exact h6)
  have hFr0 : LkExtFramed ext0
      (td0.mem (H0, ext0) stRaw rt 0#64 envRaw ⋆ ed0.mem (H0, ext0) envRaw ⋆
       (sfCtxMem ctxRaw stRaw hooks 64#64 128#64 le pad ⋆
        (if opsRaw + 48#64 = 0#64 then emp
         else cell (t := i32) (opsRaw + 48#64) 0#32) ⋆ F_ops)) := by
    have hFr' : LkExtFramed ext0
        (cell (t := i32) (opsRaw + 48#64) oe0 ⋆
          (td0.mem (H0, ext0) stRaw rt 0#64 envRaw ⋆ ed0.mem (H0, ext0) envRaw ⋆
           lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le pad ⋆ F_ops)) :=
      fun q c hqc mx hmx => hFr q c hqc mx (by
        dsimp only [F_ops] at hmx; unfold lkAddDeclTcOpsMem; fperm hmx)
    intro q c hqc mx hmx
    exact v2_extFramed_cell32_upd (v2 := 0#32) hFr' q c hqc mx (by
      rw [ite_eq_right hOps48Ne] at hmx; unfold sfCtxMem at hmx; unfold lkSfCtxMem; fperm hmx)
  have hInd := lk_sf_v2_ad_add_inductive_wired86_Γ1b_total_safe api ro Ψ Ψ1b rt 0#64 hnd hB
  refine ⟨fun (rc, ()) m1 =>
    ∃ (H' : LkHeapMap) (ext' : AllocMap) (ed' : LkDecodeEnvData) (td' : LkDecodeTcStateData)
      (mF' : Mem 64),
      LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H' ∧
      (∀ q c, (q = stRaw ∨ q = envRaw ∨ ∀ mF, (lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le pad ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ F_rest) mF → q ∈ mF) →
        q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → ext' q = some c) ∧
      sfSafeEnvInv (H', ext') envRaw ed' ∧ sfSafeTcInv (H', ext') stRaw envRaw td' ∧
      v2EnvRecArityOk (H', ext') ed' ∧ td'.ngIdx.toNat ≤ 0xFFFFFFFF ∧
      v2HeapInv H' (bagAdd td'.bag (bagAdd ed'.bag R0)) ∧
      (lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le pad ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw rc 0#32 ⋆ F_rest) mF' ∧
      v2ExtFramedSplit ext' 0#64 stRaw envRaw ed' td' (Eq mF') ∧
      LkExtFramed ext'
        (td'.mem (H', ext') stRaw rt 0#64 envRaw ⋆ ed'.mem (H', ext') envRaw ⋆ Eq mF') ∧
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
       td'.mem (H', ext') stRaw rt 0#64 envRaw ⋆ ed'.mem (H', ext') envRaw ⋆ Eq mF') m1,
    hΨAI _ mw _ _ (hInd _ mw _ _ ⟨rfl, rfl, stRaw, hooks, 64#64, 128#64, le, pad, 0#32, H0, ext0,
      ed0, td0, declV, R0, F_ops, hrtNe, hCtxNe, hEnvNe, hStNe, hDeclNe, hEnv, hTc, hAr, hNg,
      hDecl, hDeclR, hInv, hSplit0, hFr0,
      by dsimp only; rw [ite_eq_right hOps48Ne]; dsimp only [F_ops]; unfold sfCtxMem
         unfold lkSfCtxMem at hmw; fperm hmw,
      fun rc H' ext' ed' td' m1 hle hKeep hEnv' hTc' hAr' hNg' hInv' ⟨mF', hmF', hSp', hFr', hm1⟩ =>
        ⟨H', ext', ed', td', mF', hle,
          (fun q c hq hb he => hKeep q c (Or.imp_right (Or.imp_right fun hq' => by
            dsimp only; rw [hFcall 0#32]; exact hq') hq) hb he),
          hEnv', hTc', hAr', hNg', hInv', (by dsimp only at hmF'; rw [← hFcall rc]; exact hmF'),
          hSp', hFr', hm1⟩⟩),
    ?_⟩
  rintro rc m1 ⟨H', ext', ed', td', mF', hle, hKeep, hEnv', hTc', hAr', hNg', hInv', hmF',
    hSp', hFr', hm1⟩
  by_cases hrc : rc ≠ 0#32
  · rw [ite_eq_left hrc]
    exact hQ false rc H' ext' ed' td' rc m1 hle hKeep hEnv' hTc' hAr' hNg' hInv'
      ⟨mF', hmF', hSp', hFr', hm1⟩
  · rw [ite_eq_right hrc]
    have hrc0 : rc = 0#32 := Classical.not_not.mp hrc; subst hrc0
    have hm1Full : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
        td'.mem (H', ext') stRaw rt 0#64 envRaw ⋆ ed'.mem (H', ext') envRaw ⋆
        lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le pad ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ F_rest) m1 := by
      have h1 := sep_mono (P := Eq mF') (fun _ h => h ▸ hmF') (by fperm hm1 : (Eq mF' ⋆ _) m1)
      fperm h1
    refine ⟨0#32, _, by unfold lkAddDeclTcOpsMem at hm1Full; fperm hm1Full, ?_⟩
    rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
    exact hQ true 0#32 H' ext' ed' td' 0#32 m1 hle hKeep hEnv' hTc' hAr' hNg' hInv'
      ⟨mF', hmF', hSp', hFr', hm1⟩

end

/-! ## 2. Unconditional `0`-`hΓ1b`, `0`-`hCacheWfBridge` Plain-Mode (`hooks = 0#64`) `4`-Adapters -/

private theorem cm_cell64_mem_base {a v : BitVec 64} {m : Mem 64} (hc : cell64 a v m) :
    a ∈ m :=
  region_mem_base (by decide) (cell_to_region (b := 8) hc)

private theorem cm_clearCaches_mono : Env.QuotProofs.SpecMono v2TcClearCachesSpec :=
  fun ⟨_, ⟨⟩⟩ _ _ _ _ _ ⟨a, b, c, d, e, f, g, h, h1, h2, h3, h4, hk⟩ hQ =>
    ⟨a, b, c, d, e, f, g, h, h1, h2, h3, h4, fun H' td' m' x1 x2 x3 x4 x5 x6 x7 =>
      hQ _ _ (hk H' td' m' x1 x2 x3 x4 x5 x6 x7)⟩

private theorem cm_tcDest_mono : Env.QuotProofs.SpecMono v2TcDestroySpec :=
  fun ⟨_, ⟨⟩⟩ _ _ _ _ _ ⟨a, b, c, d, e, f, g, h, i, j, k, l, n, o, p, q, r, s, H, ext, R, F,
    h1, h2, h3, hk⟩ hQ =>
    ⟨a, b, c, d, e, f, g, h, i, j, k, l, n, o, p, q, r, s, H, ext, R, F, h1, h2, h3,
      fun H' m' x1 x2 x3 x4 => hQ _ _ (hk H' m' x1 x2 x3 x4)⟩

private theorem cm_env_mem_mono {envData : LkDecodeEnvData} {envRaw : BitVec 64}
    {HA HB : LkHeapMap} {extA extB : AllocMap}
    (hRaw : ∀ c, envData.es ≠ 0#64 → extA envData.es = some c → extB envData.es = some c)
    {m : Mem 64} (h : envData.mem (HA, extA) envRaw m) : envData.mem (HB, extB) envRaw m := by
  unfold LkDecodeEnvData.mem at h ⊢
  by_cases hes : envData.es = 0#64
  · rw [ite_eq_left hes] at h ⊢; exact h
  · rw [ite_eq_right hes] at h ⊢
    cases htok : envData.tokEs with
    | none => simp only [htok] at h ⊢
    | some c => simp only [htok] at h ⊢; exact ⟨h.1, ⟨hRaw c hes h.2.1.1, h.2.1.2⟩, h.2.2⟩

private theorem cm_exprMap_mem_mono {d : LkDecodeExprMapData} {p : BitVec 64}
    {HA HB : LkHeapMap} {extA extB : AllocMap}
    (hRaw : ∀ c, d.es ≠ 0#64 → extA d.es = some c → extB d.es = some c) {m : Mem 64}
    (h : d.mem (HA, extA) p m) : d.mem (HB, extB) p m := by
  unfold LkDecodeExprMapData.mem at h ⊢
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at h ⊢; exact h
  · rw [ite_eq_right hes] at h ⊢
    cases htok : d.tokEs with
    | none => simp only [htok] at h ⊢
    | some c =>
      simp only [htok] at h ⊢; exact ⟨h.1, h.2.1, ⟨hRaw c hes h.2.2.1.1, h.2.2.1.2⟩, h.2.2.2⟩

private theorem cm_exprPset_mem_mono {d : LkDecodeExprPsetData} {p : BitVec 64}
    {HA HB : LkHeapMap} {extA extB : AllocMap}
    (hRaw : ∀ c, d.es ≠ 0#64 → extA d.es = some c → extB d.es = some c) {m : Mem 64}
    (h : d.mem (HA, extA) p m) : d.mem (HB, extB) p m := by
  unfold LkDecodeExprPsetData.mem at h ⊢
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at h ⊢; exact h
  · rw [ite_eq_right hes] at h ⊢
    cases htok : d.tokEs with
    | none => simp only [htok] at h ⊢
    | some c =>
      simp only [htok] at h ⊢; exact ⟨h.1, h.2.1, ⟨hRaw c hes h.2.2.1.1, h.2.2.1.2⟩, h.2.2.2⟩

private theorem cm_td_mem_mono {td : LkDecodeTcStateData} {stRaw rt pool envRaw : BitVec 64}
    {HA HB : LkHeapMap} {extA extB : AllocMap}
    (hRaw : ∀ q c, (q = td.c0.es ∨ q = td.c1.es ∨ q = td.c2.es ∨ q = td.c3.es ∨
      q = td.c4.es ∨ q = td.s0.es ∨ q = td.s1.es) → q ≠ 0#64 → extA q = some c → extB q = some c)
    {m : Mem 64} (h : td.mem (HA, extA) stRaw rt pool envRaw m) :
    td.mem (HB, extB) stRaw rt pool envRaw m := by
  unfold LkDecodeTcStateData.mem at h ⊢
  have h0 := sep_mono (fun _ => cm_exprMap_mem_mono (HB := HB)
    (fun c hne hp => hRaw _ c (Or.inl rfl) hne hp)) (by fperm h)
  have h1 := sep_mono (fun _ => cm_exprMap_mem_mono (HB := HB)
    (fun c hne hp => hRaw _ c (Or.inr (Or.inl rfl)) hne hp)) (by fperm h0)
  have h2 := sep_mono (fun _ => cm_exprMap_mem_mono (HB := HB)
    (fun c hne hp => hRaw _ c (Or.inr (Or.inr (Or.inl rfl))) hne hp)) (by fperm h1)
  have h3 := sep_mono (fun _ => cm_exprMap_mem_mono (HB := HB)
    (fun c hne hp => hRaw _ c (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hne hp)) (by fperm h2)
  have h4 := sep_mono (fun _ => cm_exprMap_mem_mono (HB := HB)
    (fun c hne hp => hRaw _ c (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hne hp))
    (by fperm h3)
  have h5 := sep_mono (fun _ => cm_exprPset_mem_mono (HB := HB)
    (fun c hne hp => hRaw _ c (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) hne hp))
    (by fperm h4)
  have h6 := sep_mono (fun _ => cm_exprPset_mem_mono (HB := HB)
    (fun c hne hp => hRaw _ c (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))) hne hp))
    (by fperm h5)
  fperm h6

private theorem cm_envRecArityOk_mono {H H' : LkHeapMap} {ext ext' : AllocMap}
    {envRaw : BitVec 64} {envData : LkDecodeEnvData} {R : Bag}
    (hEnv : sfSafeEnvInv (H, ext) envRaw envData)
    (hAr : v2EnvRecArityOk (H, ext) envData)
    (hwf' : LkHeapWf H')
    (hle : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag R))) H H') :
    v2EnvRecArityOk (H', ext') envData := by
  intro s rv hmem hst hci'
  by_cases hes : envData.es = 0#64
  · rw [(hEnv.2.1 hes).2.2.2.1] at hmem; cases hmem
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, hsnd, _, _⟩ := hEnv.2.2 hes
    obtain ⟨_, ci0, _, _, hci0, _⟩ := hsnd s hmem hst
    have hcPos : 0 < envData.bag s.cinfo := by
      unfold LkDecodeEnvData.bag; generalize envData.slots = ss at hmem ⊢
      induction ss with
      | nil => cases hmem
      | cons x xs ih =>
        dsimp only [bagOfEnvSlots]
        rcases List.mem_cons.mp hmem with rfl | htl
        · rw [ite_eq_left hst]; exact bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _))
        · by_cases hx : (x.state &&& 3#64) = 1#64
          · rw [ite_eq_left hx]; exact bagAdd_pos_right (bagAdd_pos_right (ih htl))
          · rw [ite_eq_right hx]; exact ih htl
    have hci0' : LiveCInfoIn H' s.cinfo ci0 :=
      liveCInfoIn_mono_on hle (heapClosed_reach _ _)
        (TwoZoneReach.root (bagAdd_pos_left hcPos)) hci0
    exact hAr s rv hmem hst (liveCInfoIn_func hwf' hci0' hci' ▸ hci0)

private theorem cm_tcMem_to_region120 {tc st lh ln lp : BitVec 64}
    {ds er : BitVec 32} {lps rd mrd fl : BitVec 64} {err pad : BitVec 32}
    {d1 d2 dn hooks nms : BitVec 64} {m : Mem 64}
    (hm : sfTcMem tc st lh ln lp ds er lps rd mrd fl err pad d1 d2 dn hooks nms m) :
    region tc 120 m := by
  apply sfV2AdBridge_tcMem_to_region120 (tc := tc) (st := st) (lh := lh) (ln := ln) (lp := lp)
    (ds := ds) (er := er) (lps := lps) (rd := rd) (mrd := mrd) (fl := fl) (err := err)
    (pad := pad) (d1 := d1) (d2 := d2) (dn := dn) (hooks := hooks) (nms := nms)
  unfold sfTcMem FullWpL1Env2.sfLocalCtxMem sfKernelDiagMem at hm
  unfold lkTypeCheckerMem lkLocalCtxMem lkKernelDiagMem; fperm hm

private theorem cm_plain_extFramed_of_split {rt envRaw stRaw tcRaw : BitVec 64}
    {H1 : LkHeapMap} {ext1 : AllocMap} {ed : LkDecodeEnvData} {td1 : LkDecodeTcStateData}
    {safety : BitVec 32} {F_slack F : Mem 64 → Prop}
    (hEnv1 : sfSafeEnvInv (H1, ext1) envRaw ed)
    (hSp1 : v2ExtFramedSplit ext1 tcRaw stRaw envRaw ed td1 F) :
    LkExtFramed ext1
      (sfTcMem tcRaw stRaw 1#64 0#64 0#64 safety 0#32 0#64 0#64 64#64 128#64
         0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
       td1.mem (H1, ext1) stRaw rt 0#64 envRaw ⋆ ed.mem (H1, ext1) envRaw ⋆ F_slack ⋆ F) := by
  intro q c hqc mx hmx
  rcases hSp1 q c hqc with ⟨_, rfl⟩ | rfl | rfl | ⟨hne, rfl⟩ | hbuf | hF
  · exact sep_mem_of_left (by unfold sfTcMem at hmx; fperm hmx : (cell64 q stRaw ⋆ _) mx)
      (fun _ => cm_cell64_mem_base)
  · exact sep_mem_of_left (by unfold LkDecodeTcStateData.mem at hmx; fperm hmx :
      (cell64 q rt ⋆ _) mx) (fun _ => cm_cell64_mem_base)
  · exact sep_mem_of_left (by fperm hmx : (ed.mem (H1, ext1) q ⋆ _) mx) fun mE hmE => by
      unfold LkDecodeEnvData.mem at hmE
      by_cases hes : ed.es = 0#64
      · rw [ite_eq_left hes] at hmE
        exact sep_mem_of_left (by unfold lkEnvFullMem lkEnvStructMem at hmE; fperm hmE.2.2)
          (fun _ => cm_cell64_mem_base)
      · rw [ite_eq_right hes, (hEnv1.2.2 hes).2.2.2.2.2.1] at hmE
        exact sep_mem_of_left (by unfold lkEnvFullMem lkEnvStructMem at hmE; fperm hmE.2.2)
          (fun _ => cm_cell64_mem_base)
  · exact sep_mem_of_left (by fperm hmx : (ed.mem (H1, ext1) envRaw ⋆ _) mx) fun mE hmE => by
      unfold LkDecodeEnvData.mem at hmE; rw [ite_eq_right hne] at hmE
      obtain ⟨hcapP, _, _, _, _, htok, hsl, _⟩ := hEnv1.2.2 hne
      rw [htok] at hmE
      have hneS : ed.slots ≠ [] := fun h => by rw [h] at hsl; simp at hsl; omega
      exact sep_mem_of_left (by fperm hmE.2.2 : (lkEnvSlots ed.es ed.slots ⋆ _) mE)
        fun _ hS => by
          cases hsl' : ed.slots with
          | nil => exact absurd hsl' hneS
          | cons s _ =>
            rw [hsl'] at hS; unfold lkEnvSlots LkEnvSlot.atPtr at hS
            exact sep_mem_of_left (by fperm hS) (fun _ => cm_cell64_mem_base)
  · exact sep_mem_of_left (by fperm hmx : (td1.mem (H1, ext1) stRaw rt 0#64 envRaw ⋆ _) mx)
      (fun _ hmT => v2_cacheBufs_mem_td hbuf hmT)
  · exact sep_mem_of_left (by fperm hmx) hF

private theorem cm_plain_outer_err_mem {ctxRaw stRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {le e1 e2 : BitVec 32} {F_out : Mem 64 → Prop} {q : BitVec 64}
    (hq : ∀ mF, (lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 le 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw e1 0#32 ⋆ F_out) mF → q ∈ mF) :
    ∀ mF, (lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 le 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw e2 0#32 ⋆ F_out) mF → q ∈ mF := by
  intro mF hmF
  have hFr : LkExtFramed (fun p => if p = q then some 1 else none)
      (cell (t := i32) (opsRaw + 48#64) e1 ⋆
        (lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 le 0#32 ⋆
         cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
         cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
         cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out)) := by
    intro p _ hp m1 hm1
    have hpq : p = q := Classical.byContradiction fun hne => by simp [hne] at hp
    subst hpq; exact hq m1 (by unfold lkAddDeclTcOpsMem; fperm hm1)
  exact v2_extFramed_cell32_upd (v2 := e2) hFr q 1 (by simp) mF
    (by unfold lkAddDeclTcOpsMem at hmF; fperm hmF)

private theorem cm_plain_split_err_upd {ext : AllocMap}
    {tcRaw stRaw envRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {le e1 e2 : BitVec 32} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {F_out : Mem 64 → Prop}
    (h : v2ExtFramedSplit ext tcRaw stRaw envRaw ed td
      (lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 le 0#32 ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw e1 0#32 ⋆ F_out)) :
    v2ExtFramedSplit ext tcRaw stRaw envRaw ed td
      (lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 le 0#32 ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw e2 0#32 ⋆ F_out) := fun q c hq => by
  rcases h q c hq with h1 | h2 | h3 | h4 | h5 | h6
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (cm_plain_outer_err_mem h6)))))

private theorem cm_plain_sync_alloc_step
    {rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {safety le errSlot : BitVec 32} {H : LkHeapMap} {ext : AllocMap} {ex rest : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {F_out : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]}
    (hRun : v2AdPlainRunMem rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out H ext ex
      ed td le errSlot m)
    (hOom : ∀ (H1 : LkHeapMap) (td1 : LkDecodeTcStateData) (m1 : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H1 →
      v2AdPlainRunMem rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out H1 ext ex
        ed td1 le errSlot m1 → Q (0#64, ()) m1)
    (hOk : ∀ (tcRaw : BitVec 64) (tcCap : Nat) (H1 : LkHeapMap) (td1 : LkDecodeTcStateData)
        (m1 : Mem 64),
      let ext1 := AllocMap.insert ext tcRaw tcCap
      let F_ctx := lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 le 0#32 ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out
      tcRaw ≠ 0#64 → tcRaw + 8#64 ≠ 0#64 → 120 ≤ tcCap → tcRaw.toNat + tcCap < 2 ^ 64 →
      ext tcRaw = none →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H1 →
      sfSafeEnvInv (H1, ext1) envRaw ed → sfSafeTcInv (H1, ext1) stRaw envRaw td1 →
      td1.envVer = lkTcEnvVerTag envRaw ed.ver → v2EnvRecArityOk (H1, ext1) ed →
      td1.ngIdx.toNat ≤ 0xFFFFFFFF →
      v2HeapInv H1 (bagAdd (v2BagOfOptPtr 1#64) (bagAdd td1.bag (bagAdd ed.bag (bagAdd ex rest)))) →
      v2ExtFramedSplit ext1 tcRaw stRaw envRaw ed td1 F_ctx →
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext1 ⋆
       sfTcMem tcRaw stRaw 1#64 0#64 0#64 safety 0#32 0#64 0#64 64#64 128#64
         0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
       td1.mem (H1, ext1) stRaw rt 0#64 envRaw ⋆ ed.mem (H1, ext1) envRaw ⋆
       region (tcRaw + 120#64) (tcCap - 120) ⋆ F_ctx) m1 → Q (tcRaw, ()) m1) :
    lkSfV2AllocTcSpec (lkSfSyncCtxEnvSpec v2TcClearCachesSpec) c0MheapMallocSpec lkTcInitSpec
      (ctxRaw, envRaw, 0#64, safety, ()) m Q (fun _ _ _ _ => False) := by
  rcases hRun with ⟨hrtNe, hCtxNe, hOps48, hEnv, hTc, hAr, hNg, hInv, hSplit, hm⟩
  let F_ctx := lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 le 0#32 ⋆
    lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out
  have hFr0 : LkExtFramed ext (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ ed.mem (H, ext) envRaw ⋆
      F_ctx) := v2ExtFramed_of_split hSplit
  have hInvOrd : v2HeapInv H (bagAdd td.bag (bagAdd ed.bag (bagAdd ex rest))) :=
    v2HeapInv_weaken (fun q => by dsimp only [bagAdd]; omega) hInv
  dsimp only [lkSfV2AllocTcSpec]; rw [ite_eq_right hCtxNe]
  refine ⟨stRaw, _, by unfold lkSfCtxMem at hm; fperm hm, ?_⟩
  rw [ite_eq_right hTc.1]
  have hSyncK : ∀ (H1 : LkHeapMap) (td1 : LkDecodeTcStateData) (m1 : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd ex rest)))) H H1 →
      v2TcCacheBufs td1 = v2TcCacheBufs td → td1.ngIdx.toNat ≤ 0xFFFFFFFF →
      td1.envVer = lkTcEnvVerTag envRaw ed.ver →
      sfSafeEnvInv (H1, ext) envRaw ed → sfSafeTcInv (H1, ext) stRaw envRaw td1 →
      v2EnvRecArityOk (H1, ext) ed →
      v2HeapInv H1 (bagAdd td1.bag (bagAdd ed.bag (bagAdd ex rest))) →
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
       td1.mem (H1, ext) stRaw rt 0#64 envRaw ⋆ ed.mem (H1, ext) envRaw ⋆ F_ctx) m1 →
      ∃ (rt' : BitVec 64) (R1 : Mem 64 → Prop), (cell64 stRaw rt' ⋆ R1) m1 ∧
        lkCps c0MheapMallocSpec (rt', 120#64, ()) (fun (raw, ()) m2 =>
          if raw = 0#64 then Q (0#64, ()) m2
          else ∃ (hooks mrd fuel : BitVec 64) (R2 : Mem 64 → Prop),
            (cell64 (ctxRaw + 8#64) hooks ⋆ cell64 (ctxRaw + 16#64) mrd ⋆
             cell64 (ctxRaw + 24#64) fuel ⋆ R2) m2 ∧
            lkCps lkTcInitSpec (raw, stRaw, safety, lkSfV2ClampMrd mrd,
              lkSfV2ClampFuel fuel, hooks, ()) (fun () m3 => Q (raw, ()) m3) m2) m1 := by
    intro H1 td1 m1 hle1 hBuf1 hNg1 hVer1 hEnv1 hTc1 hAr1 hInv1 hm1
    have hSplit1 : v2ExtFramedSplit ext 0#64 stRaw envRaw ed td1 F_ctx := by
      intro q c hq; rw [hBuf1]; exact hSplit q c hq
    have hle1R : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H1 :=
      hle1.anti (fun _ => heapReach_mono_roots fun q hq => by
        dsimp only [rcSupp, bagAdd] at hq ⊢; omega)
    refine ⟨rt, _, by unfold LkDecodeTcStateData.mem at hm1; fperm hm1, ?_⟩
    refine lkTwoZoneExt_malloc_buf (by fperm hm1) fun tcRaw m2 hres => ?_
    rcases hres with ⟨rfl, hm2⟩ |
      ⟨tcCap, htcNe, _, hcapGe, _, _, _, htcFit, hextNone, _, hm2⟩
    · dsimp only; rw [ite_eq_left rfl]
      exact hOom H1 td1 m2 hle1R
        ⟨hrtNe, hCtxNe, hOps48, hEnv1, hTc1, hAr1, hNg1,
         v2HeapInv_weaken (fun q => by dsimp only [bagAdd]; omega) hInv1, hSplit1,
         by dsimp only [F_ctx] at hm2; fperm hm2⟩
    · dsimp only; rw [ite_eq_right htcNe]
      have hcap120 : 120 ≤ tcCap := by simpa using hcapGe
      have htc8Ne : tcRaw + 8#64 ≠ 0#64 := fun h => by
        have h1 := congrArg BitVec.toNat h
        rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
          Nat.mod_eq_of_lt (by omega)] at h1; simp at h1
      have hRegSp : (region tcRaw 120 ⋆ region (tcRaw + 120#64) (tcCap - 120) ⋆
          (LkTwoZoneExtInv rt H1 LkPersistMap.empty (AllocMap.insert ext tcRaw tcCap) ⋆
           td1.mem (H1, ext) stRaw rt 0#64 envRaw ⋆ ed.mem (H1, ext) envRaw ⋆ F_ctx)) m2 := by
        have h0 : (region tcRaw tcCap ⋆
            (LkTwoZoneExtInv rt H1 LkPersistMap.empty (AllocMap.insert ext tcRaw tcCap) ⋆
             td1.mem (H1, ext) stRaw rt 0#64 envRaw ⋆ ed.mem (H1, ext) envRaw ⋆ F_ctx)) m2 := by
          fperm hm2
        rw [← region_merge_eq (a := tcRaw) (n1 := 120) (n2 := tcCap - 120) (n := tcCap)
          (by omega) (by omega)] at h0
        fperm h0
      refine ⟨0#64, 64#64, 128#64, _, by dsimp only [F_ctx] at hRegSp; unfold lkSfCtxMem at hRegSp
                                         fperm hRegSp, ?_⟩
      rw [show lkSfV2ClampMrd 64#64 = 64#64 by decide,
          show lkSfV2ClampFuel 128#64 = 128#64 by decide]
      dsimp only [lkCps, lkTcInitSpec]
      refine ⟨0#64, _, by unfold LkDecodeTcStateData.mem at hRegSp; fperm hRegSp, fun m3 hm3 => ?_⟩
      rw [ite_eq_right (by decide : (64#64 : BitVec 64) ≠ 0#64),
          ite_eq_right (by decide : (128#64 : BitVec 64) ≠ 0#64)] at hm3
      let ext1 := AllocMap.insert ext tcRaw tcCap
      have hExtSub : ∀ q c, ext q = some c → ext1 q = some c := fun q c hq => by
        dsimp only [ext1]; rw [AllocMap.insert_ne _ (fun heq => by rw [heq, hextNone] at hq
                                                                   cases hq)]
        exact hq
      have hSplit1' : v2ExtFramedSplit ext1 tcRaw stRaw envRaw ed td1 F_ctx := fun q c hq => by
        by_cases hqt : q = tcRaw
        · exact Or.inl ⟨htcNe, hqt⟩
        · dsimp only [ext1] at hq; rw [AllocMap.insert_ne _ hqt] at hq
          rcases hSplit1 q c hq with ⟨h0, _⟩ | hr
          · exact absurd rfl h0
          · exact Or.inr hr
      have hInv1' : v2HeapInv H1 (bagAdd (v2BagOfOptPtr 1#64)
          (bagAdd td1.bag (bagAdd ed.bag (bagAdd ex rest)))) := by
        have hEq : bagAdd (v2BagOfOptPtr 1#64) (bagAdd td1.bag (bagAdd ed.bag (bagAdd ex rest))) =
            rcAdd1 (bagAdd td1.bag (bagAdd ed.bag (bagAdd ex rest))) 1#64 := by
          funext q; unfold bagAdd v2BagOfOptPtr bagSingle rcAdd1
          rw [ite_eq_right (by decide : (1#64 : BitVec 64) ≠ 0#64)]
          by_cases hq : q = 1#64 <;> simp [hq] <;> omega
        rw [hEq]; exact v2HeapInv_add_scalar hInv1 (Or.inr (by decide))
      have hm3' : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext1 ⋆
          sfTcMem tcRaw stRaw 1#64 0#64 0#64 safety 0#32 0#64 0#64 64#64 128#64
            0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
          td1.mem (H1, ext1) stRaw rt 0#64 envRaw ⋆ ed.mem (H1, ext1) envRaw ⋆
          region (tcRaw + 120#64) (tcCap - 120) ⋆ F_ctx) m3 := by
        have hm3Pack : (td1.mem (H1, ext) stRaw rt 0#64 envRaw ⋆
            (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext1 ⋆
             lkTypeCheckerMem tcRaw stRaw 1#64 0#64 0#64 safety 0#32 0#64 0#64 64#64 128#64
               0#32 0#32 0#64 0#64 0#64 0#64 134217728#64 ⋆
             ed.mem (H1, ext) envRaw ⋆ region (tcRaw + 120#64) (tcCap - 120) ⋆ F_ctx)) m3 := by
          unfold LkDecodeTcStateData.mem; dsimp only [F_ctx]; fperm hm3
        have hTdM := sep_mono (P := td1.mem (H1, ext) stRaw rt 0#64 envRaw)
          (fun _ hx => cm_td_mem_mono (HB := H1) (fun _ _ _ _ hp => hExtSub _ _ hp) hx) hm3Pack
        have hEdM := sep_mono (P := ed.mem (H1, ext) envRaw)
          (fun _ hx => cm_env_mem_mono (HB := H1) (fun _ _ hp => hExtSub _ _ hp) hx) (by fperm hTdM)
        unfold lkTypeCheckerMem lkLocalCtxMem lkKernelDiagMem at hEdM
        unfold sfTcMem FullWpL1Env2.sfLocalCtxMem sfKernelDiagMem
        rw [show (134217728#64 : BitVec 64) = 128#64 * 1024#64 * 1024#64 by decide] at hEdM
        fperm hEdM
      exact hOk tcRaw tcCap H1 td1 m3 htcNe htc8Ne hcap120 htcFit hextNone hle1R
        hEnv1 hTc1 hVer1 hAr1 hNg1 hInv1' hSplit1' hm3'
  have hEnvSep : ∃ Re, (cell64 (stRaw + 16#64) envRaw ⋆ cell64 (stRaw + 208#64) td.envVer ⋆
      cell64 (envRaw + 40#64) ed.ver ⋆ Re) m := by
    obtain ⟨mT, mER, hu1, hd1, hTm, hER⟩ := sep_iff.mp (by fperm hm :
      (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ (ed.mem (H, ext) envRaw ⋆ _)) m)
    obtain ⟨mE, mR, hu2, hd2, hEm, _⟩ := sep_iff.mp hER
    unfold LkDecodeEnvData.mem at hEm
    by_cases hes : ed.es = 0#64
    · rw [ite_eq_left hes] at hEm
      have t := sep_iff.mpr ⟨mT, mER, hu1, hd1, hTm,
        sep_iff.mpr ⟨mE, mR, hu2, hd2, hEm.2.2, rfl⟩⟩
      unfold LkDecodeTcStateData.mem lkEnvFullMem lkEnvStructMem at t; exact ⟨_, by fperm t⟩
    · rw [ite_eq_right hes, (hEnv.2.2 hes).2.2.2.2.2.1] at hEm
      have t := sep_iff.mpr ⟨mT, mER, hu1, hd1, hTm,
        sep_iff.mpr ⟨mE, mR, hu2, hd2, hEm.2.2, rfl⟩⟩
      unfold LkDecodeTcStateData.mem lkEnvFullMem lkEnvStructMem at t; exact ⟨_, by fperm t⟩
  obtain ⟨Re, hRe⟩ := hEnvSep
  refine ⟨envRaw, td.envVer, ed.ver, Re, by rw [ite_eq_right hEnv.1]; exact hRe, ?_⟩
  have hMixEq : lkSfMixEnvVer envRaw ed.ver = lkTcEnvVerTag envRaw ed.ver := rfl
  rw [hMixEq, ite_eq_right (fun h : envRaw ≠ envRaw => h rfl)]
  by_cases hv : td.envVer ≠ lkTcEnvVerTag envRaw ed.ver
  · rw [ite_eq_left hv]
    refine ⟨rt, 0#64, envRaw, H, ext, bagAdd ed.bag (bagAdd ex rest), td,
      ed.mem (H, ext) envRaw ⋆ F_ctx, hTc, hInvOrd,
      (fun q c hq m1 hm1 => hFr0 q c hq m1 (by fperm hm1)), by dsimp only [F_ctx]; fperm hm,
      fun H1 td1 m1 hle1 _ hBuf1 hNg1 _ ⟨hTc1, hInv1, _⟩ hm1 => ?_⟩
    have hEnvM1 : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
        td1.mem (H1, ext) stRaw rt 0#64 envRaw ⋆ ed.mem (H1, ext) envRaw ⋆ F_ctx) m1 := by
      have h1 := sep_mono (fun _ => cm_env_mem_mono (HA := H) (HB := H1) (fun _ _ hp => hp))
        (by fperm hm1)
      fperm h1
    have hEnv1 : sfSafeEnvInv (H1, ext) envRaw ed :=
      sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv
        (lkDecodePreservesOn_of_heapLeOn
          (hle1.anti fun p hp => heapReach_mono_roots
            (fun q hq => by unfold rcSupp at hq ⊢; unfold bagAdd; omega) hp)
          (fun _ _ _ h => h)) hInv1.1.1
    have hAr1 : v2EnvRecArityOk (H1, ext) ed := cm_envRecArityOk_mono hEnv hAr hInv1.1.1 hle1
    refine ⟨td1.envVer, _, by unfold LkDecodeTcStateData.mem at hEnvM1; fperm hEnvM1,
      fun m2 hm2 => ?_⟩
    let td2 : LkDecodeTcStateData := { td1 with envVer := lkTcEnvVerTag envRaw ed.ver }
    exact hSyncK H1 td2 m2 hle1 hBuf1 (by rw [hNg1]; exact hNg) rfl hEnv1 hTc1 hAr1 hInv1
      (by unfold LkDecodeTcStateData.mem; dsimp only [td2]; fperm hm2)
  · rw [ite_eq_right hv]
    exact hSyncK H td m (LkHeapLeOn.refl _ H) rfl hNg (Classical.not_not.mp hv) hEnv hTc hAr
      hInvOrd (by dsimp only [F_ctx]; fperm hm)

private theorem cm_plain_write_free_step
    {rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tcRaw lh' ln' lp' lps' rd' mrd' fuel'
      de1' de2' dnm' hooks' nms' r : BitVec 64}
    {ds' er' err' pad' le errSlot errNew : BitVec 32} {tcCap : Nat}
    {H' : LkHeapMap} {ext1' : AllocMap} {ex rest : Bag}
    {ed : LkDecodeEnvData} {td' : LkDecodeTcStateData} {F_out : Mem 64 → Prop} {m' : Mem 64}
    {Q : Mem 64 → Prop}
    (hrtNe : rt ≠ 0#64) (hCtxNe : ctxRaw ≠ 0#64) (hOps48 : opsRaw + 48#64 ≠ 0#64)
    (htcNe : tcRaw ≠ 0#64) (hcap120 : 120 ≤ tcCap) (htcFit : tcRaw.toNat + tcCap < 2 ^ 64)
    (htcIn : ext1' tcRaw = some tcCap)
    (hEnv' : sfSafeEnvInv (H', ext1') envRaw ed)
    (hTc' : sfSafeTcInv (H', ext1') stRaw envRaw td')
    (hAr' : v2EnvRecArityOk (H', ext1') ed) (hNg' : td'.ngIdx.toNat ≤ 0xFFFFFFFF)
    (hInv' : v2HeapInv H' (bagAdd (v2BagOfOptPtr r) (bagAdd (v2BagOfTcTmp lh' de1' de2' dnm')
      (bagAdd td'.bag (bagAdd ed.bag (bagAdd ex rest))))))
    (hSplit' : v2ExtFramedSplit ext1' tcRaw stRaw envRaw ed td'
      (lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 le 0#32 ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out))
    (hFr' : LkExtFramed ext1'
      (sfTcMem tcRaw stRaw lh' ln' lp' ds' er' lps' rd' mrd' fuel' err' pad'
         de1' de2' dnm' hooks' nms' ⋆
       td'.mem (H', ext1') stRaw rt 0#64 envRaw ⋆ ed.mem (H', ext1') envRaw ⋆
       region (tcRaw + 120#64) (tcCap - 120) ⋆
       (lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 le 0#32 ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out)))
    (hm' : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext1' ⋆
      sfTcMem tcRaw stRaw lh' ln' lp' ds' er' lps' rd' mrd' fuel' err' pad'
        de1' de2' dnm' hooks' nms' ⋆
      td'.mem (H', ext1') stRaw rt 0#64 envRaw ⋆ ed.mem (H', ext1') envRaw ⋆
      region (tcRaw + 120#64) (tcCap - 120) ⋆
      (lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 le 0#32 ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out)) m')
    (hQ : ∀ (H2 : LkHeapMap) (m2 : Mem 64),
      let ext2 := AllocMap.erase ext1' tcRaw
      let rest' := if r = 0#64 then rest else bagAdd (bagSingle r) rest
      LkHeapLeOn (HeapReach H' (rcSupp (bagAdd (v2BagOfOptPtr r) (bagAdd ed.bag rest)))) H' H2 →
      v2AdPlainRunMem rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest' F_out
        H2 ext2 ex ed td' le errNew m2 → Q m2) :
    sfWriteOptU32 (opsRaw + 48#64) errNew m' (fun mW =>
      lkCps (lkSfFreeTcSpec v2TcDestroySpec c0MheapFreeSpec) (tcRaw, ())
        (fun () mEnd => Q mEnd) mW) := by
  have hmErr : ((if opsRaw + 48#64 = 0#64 then emp else cell (t := i32) (opsRaw + 48#64) errSlot) ⋆
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext1' ⋆
       sfTcMem tcRaw stRaw lh' ln' lp' ds' er' lps' rd' mrd' fuel' err' pad'
         de1' de2' dnm' hooks' nms' ⋆
       td'.mem (H', ext1') stRaw rt 0#64 envRaw ⋆ ed.mem (H', ext1') envRaw ⋆
       region (tcRaw + 120#64) (tcCap - 120) ⋆
       lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 le 0#32 ⋆
       cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
       cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
       cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out)) m' := by
    rw [ite_eq_right hOps48]; unfold lkAddDeclTcOpsMem at hm'; fperm hm'
  refine sfV2AdBridge_writeOptU32_step (err := errNew) hmErr fun mW hmW => ?_
  rw [ite_eq_right hOps48] at hmW
  let F_ctxW := lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 le 0#32 ⋆
    lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errNew 0#32 ⋆ F_out
  have hSplitW : v2ExtFramedSplit ext1' tcRaw stRaw envRaw ed td' F_ctxW :=
    cm_plain_split_err_upd hSplit'
  have hFrW : LkExtFramed ext1'
      (sfTcMem tcRaw stRaw lh' ln' lp' ds' er' lps' rd' mrd' fuel' err' pad'
         de1' de2' dnm' hooks' nms' ⋆
       td'.mem (H', ext1') stRaw rt 0#64 envRaw ⋆ ed.mem (H', ext1') envRaw ⋆
       region (tcRaw + 120#64) (tcCap - 120) ⋆ F_ctxW) := by
    have h1 : LkExtFramed ext1' (cell (t := i32) (opsRaw + 48#64) errSlot ⋆
        (sfTcMem tcRaw stRaw lh' ln' lp' ds' er' lps' rd' mrd' fuel' err' pad'
           de1' de2' dnm' hooks' nms' ⋆
         td'.mem (H', ext1') stRaw rt 0#64 envRaw ⋆ ed.mem (H', ext1') envRaw ⋆
         region (tcRaw + 120#64) (tcCap - 120) ⋆
         lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 le 0#32 ⋆
         cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
         cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
         cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out)) :=
      fun q c hq mx hmx => hFr' q c hq mx (by unfold lkAddDeclTcOpsMem; fperm hmx)
    intro q c hq mx hmx
    exact v2_extFramed_cell32_upd (v2 := errNew) h1 q c hq mx
      (by dsimp only [F_ctxW] at hmx; unfold lkAddDeclTcOpsMem at hmx; fperm hmx)
  dsimp only [lkCps, lkSfFreeTcSpec]; rw [ite_eq_right htcNe]
  refine ⟨stRaw, rt, _, by unfold sfTcMem LkDecodeTcStateData.mem at hmW; fperm hmW, ?_⟩
  let R_rem := bagAdd (v2BagOfOptPtr r) (bagAdd td'.bag (bagAdd ed.bag (bagAdd ex rest)))
  have hInvOrd : v2HeapInv H' (bagAdd (v2BagOfTcTmp lh' de1' de2' dnm') R_rem) :=
    v2HeapInv_weaken (fun q => by dsimp only [R_rem, bagAdd]; omega) hInv'
  refine ⟨rt, stRaw, lh', ln', lp', ds', er', lps', rd', mrd', fuel', err', pad',
    de1', de2', dnm', hooks', nms', H', ext1', R_rem,
    (cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envRaw ⋆
      lkNameGenMem (stRaw + 24#64) td'.ngPfx td'.ngIdx ⋆
      td'.c0.mem (H', ext1') (stRaw + 40#64) ⋆ td'.c1.mem (H', ext1') (stRaw + 64#64) ⋆
      td'.c2.mem (H', ext1') (stRaw + 88#64) ⋆ td'.c3.mem (H', ext1') (stRaw + 112#64) ⋆
      td'.c4.mem (H', ext1') (stRaw + 136#64) ⋆ td'.s0.mem (H', ext1') (stRaw + 160#64) ⋆
      td'.s1.mem (H', ext1') (stRaw + 184#64) ⋆ cell64 (stRaw + 208#64) td'.envVer) ⋆
      ed.mem (H', ext1') envRaw ⋆ region (tcRaw + 120#64) (tcCap - 120) ⋆ F_ctxW,
    hInvOrd,
    (fun q c hq mx hmx => hFrW q c hq mx (by unfold LkDecodeTcStateData.mem; fperm hmx)),
    by dsimp only [F_ctxW]; unfold lkAddDeclTcOpsMem; unfold LkDecodeTcStateData.mem at hmW
       fperm hmW,
    fun H2 m2 hle2 _ hInv2 hm2 => ?_⟩
  have hSplit2 : v2ExtFramedSplit (AllocMap.erase ext1' tcRaw) 0#64 stRaw envRaw ed td' F_ctxW :=
    v2ExtFramedSplit_erase_tc hSplitW
  have hTdEsMem : ∀ {d : LkDecodeTcStateData} {H0 : LkHeapMap} {ext0 : AllocMap} {mT : Mem 64},
      d.mem (H0, ext0) stRaw rt 0#64 envRaw mT →
      ∀ q, (q = d.c0.es ∨ q = d.c1.es ∨ q = d.c2.es ∨ q = d.c3.es ∨
            q = d.c4.es ∨ q = d.s0.es ∨ q = d.s1.es) → q ≠ 0#64 → q ∈ mT := by
    intro d H0 ext0 mT hmT q hq hne
    have hMap : ∀ (dm : LkDecodeExprMapData) (mp : BitVec 64) (R : Mem 64 → Prop),
        (dm.mem (H0, ext0) mp ⋆ R) mT → dm.es ≠ 0#64 → dm.es ∈ mT := fun dm mp R hdm h0 =>
      sep_mem_of_left hdm fun mD hmD => by
        unfold LkDecodeExprMapData.mem at hmD; rw [ite_eq_right h0] at hmD
        cases ht : dm.tokEs with
        | none => rw [ht] at hmD; exact False.elim hmD
        | some c0 =>
          rw [ht] at hmD; obtain ⟨hslen, _, hraw, hsp⟩ := hmD
          exact sep_mem_of_left (by fperm hsp :
            ((lkExprMapSlotsMem dm.es dm.slots ⋆
              lkDecodeModel.rawSlack dm.es (dm.cap.toNat * 24) c0) ⋆ _) mD) fun mS hS => by
            cases hs : dm.slots with
            | nil =>
              have hc0 : dm.cap.toNat = 0 := by rw [← hslen, hs]; rfl
              rw [hs, hc0] at hS; simp only [lkExprMapSlotsMem, Nat.zero_mul] at hS
              dsimp only [lkDecodeModel, lkDecodeRawSlack] at hS
              simp only [BitVec.add_zero, Nat.sub_zero, emp_sep] at hS
              exact region_mem_base (by have := hraw.2.2.2.1; omega) hS
            | cons s tl =>
              rw [hs] at hS; unfold lkExprMapSlotsMem LkExprMapSlot.atPtr at hS
              exact sep_mem_of_left (by fperm hS : (cell64 dm.es s.key ⋆ _) mS)
                (fun _ => cm_cell64_mem_base)
    have hPset : ∀ (dp : LkDecodeExprPsetData) (sp : BitVec 64) (R : Mem 64 → Prop),
        (dp.mem (H0, ext0) sp ⋆ R) mT → dp.es ≠ 0#64 → dp.es ∈ mT := fun dp sp R hdp h0 =>
      sep_mem_of_left hdp fun mD hmD => by
        unfold LkDecodeExprPsetData.mem at hmD; rw [ite_eq_right h0] at hmD
        cases ht : dp.tokEs with
        | none => rw [ht] at hmD; exact False.elim hmD
        | some c0 =>
          rw [ht] at hmD; obtain ⟨hslen, _, hraw, hsp⟩ := hmD
          exact sep_mem_of_left (by fperm hsp :
            ((lkExprPsetSlotsMem dp.es dp.slots ⋆
              lkDecodeModel.rawSlack dp.es (dp.cap.toNat * 32) c0) ⋆ _) mD) fun mS hS => by
            cases hs : dp.slots with
            | nil =>
              have hc0 : dp.cap.toNat = 0 := by rw [← hslen, hs]; rfl
              rw [hs, hc0] at hS; simp only [lkExprPsetSlotsMem, Nat.zero_mul] at hS
              dsimp only [lkDecodeModel, lkDecodeRawSlack] at hS
              simp only [BitVec.add_zero, Nat.sub_zero, emp_sep] at hS
              exact region_mem_base (by have := hraw.2.2.2.1; omega) hS
            | cons s tl =>
              rw [hs] at hS; unfold lkExprPsetSlotsMem LkExprPsetSlot.atPtr at hS
              exact sep_mem_of_left (by fperm hS : (cell64 dp.es s.a ⋆ _) mS)
                (fun _ => cm_cell64_mem_base)
    unfold LkDecodeTcStateData.mem at hmT
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hMap _ _ _ (by fperm hmT) hne
    · exact hMap _ _ _ (by fperm hmT) hne
    · exact hMap _ _ _ (by fperm hmT) hne
    · exact hMap _ _ _ (by fperm hmT) hne
    · exact hMap _ _ _ (by fperm hmT) hne
    · exact hPset _ _ _ (by fperm hmT) hne
    · exact hPset _ _ _ (by fperm hmT) hne
  have hEdEsMem : ∀ {H0 : LkHeapMap} {ext0 : AllocMap} {mE : Mem 64},
      ed.mem (H0, ext0) envRaw mE → ed.es ≠ 0#64 → ed.es ∈ mE := by
    intro H0 ext0 mE hmE hne
    unfold LkDecodeEnvData.mem at hmE; rw [ite_eq_right hne] at hmE
    cases ht : ed.tokEs with
    | none => rw [ht] at hmE; exact False.elim hmE
    | some c0 =>
      rw [ht] at hmE; obtain ⟨hslen, hraw, hsp⟩ := hmE
      exact sep_mem_of_left (by fperm hsp :
        ((lkEnvSlots ed.es ed.slots ⋆
          lkDecodeModel.rawSlack ed.es (ed.cap.toNat * 32) c0) ⋆ _) mE) fun mS hS => by
        cases hs : ed.slots with
        | nil =>
          have hc0 : ed.cap.toNat = 0 := by rw [← hslen, hs]; rfl
          rw [hs, hc0] at hS; simp only [lkEnvSlots, Nat.zero_mul] at hS
          dsimp only [lkDecodeModel, lkDecodeRawSlack] at hS
          simp only [BitVec.add_zero, Nat.sub_zero, emp_sep] at hS
          exact region_mem_base (by have := hraw.2.2.2.1; omega) hS
        | cons s tl =>
          rw [hs] at hS; unfold lkEnvSlots LkEnvSlot.atPtr at hS
          exact sep_mem_of_left (by fperm hS : (cell64 ed.es s.name ⋆ _) mS)
            (fun _ => cm_cell64_mem_base)
  have hEdBaseMem : ∀ {H0 : LkHeapMap} {ext0 : AllocMap} {mE : Mem 64},
      ed.mem (H0, ext0) envRaw mE → envRaw ∈ mE := by
    intro H0 ext0 mE hmE; unfold LkDecodeEnvData.mem at hmE
    by_cases hes : ed.es = 0#64
    · rw [ite_eq_left hes] at hmE
      exact sep_mem_of_left
        (by unfold lkEnvFullMem lkEnvStructMem at hmE; fperm hmE.2.2 : (cell64 envRaw _ ⋆ _) mE)
        (fun _ => cm_cell64_mem_base)
    · rw [ite_eq_right hes] at hmE
      cases ht : ed.tokEs with
      | none => rw [ht] at hmE; exact False.elim hmE
      | some _ =>
        rw [ht] at hmE
        exact sep_mem_of_left
          (by unfold lkEnvFullMem lkEnvStructMem at hmE; fperm hmE.2.2 : (cell64 envRaw _ ⋆ _) mE)
          (fun _ => cm_cell64_mem_base)
  have hFr2Old : LkExtFramed (AllocMap.erase ext1' tcRaw)
      (td'.mem (H', ext1') stRaw rt 0#64 envRaw ⋆ ed.mem (H', ext1') envRaw ⋆ F_ctxW) := by
    intro q c hq mx hmx
    rcases hSplit2 q c hq with ⟨h0, _⟩ | rfl | rfl | ⟨hne, rfl⟩ | hbuf | hF
    · exact absurd rfl h0
    · exact sep_mem_of_left (by unfold LkDecodeTcStateData.mem at hmx; fperm hmx :
        (cell64 q rt ⋆ _) mx) (fun _ => cm_cell64_mem_base)
    · exact sep_mem_of_left (by fperm hmx : (ed.mem (H', ext1') q ⋆ _) mx) (fun _ => hEdBaseMem)
    · exact sep_mem_of_left (by fperm hmx : (ed.mem (H', ext1') envRaw ⋆ _) mx)
        (fun _ hmE => hEdEsMem hmE hne)
    · exact sep_mem_of_left (by fperm hmx : (td'.mem (H', ext1') stRaw rt 0#64 envRaw ⋆ _) mx)
        (fun _ hmT => v2_cacheBufs_mem_td hbuf hmT)
    · exact sep_mem_of_left (by fperm hmx : (F_ctxW ⋆ _) mx) hF
  have hRegTc : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext1' ⋆ region tcRaw tcCap ⋆
      (td'.mem (H', ext1') stRaw rt 0#64 envRaw ⋆ ed.mem (H', ext1') envRaw ⋆ F_ctxW)) m2 := by
    have hm2Pack : (sfTcMem tcRaw stRaw 1#64 0#64 lp' ds' er' 0#64 rd' mrd' fuel'
        0#32 pad' 0#64 0#64 0#64 0#64 nms' ⋆
        (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext1' ⋆
         region (tcRaw + 120#64) (tcCap - 120) ⋆
         td'.mem (H', ext1') stRaw rt 0#64 envRaw ⋆ ed.mem (H', ext1') envRaw ⋆ F_ctxW)) m2 := by
      unfold LkDecodeTcStateData.mem; fperm hm2
    have h1 := sep_mono (P := sfTcMem tcRaw stRaw 1#64 0#64 lp' ds' er' 0#64 rd' mrd' fuel'
        0#32 pad' 0#64 0#64 0#64 0#64 nms') (fun _ => cm_tcMem_to_region120) hm2Pack
    have h2 : ((region tcRaw 120 ⋆ region (tcRaw + 120#64) (tcCap - 120)) ⋆
        (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext1' ⋆
         td'.mem (H', ext1') stRaw rt 0#64 envRaw ⋆ ed.mem (H', ext1') envRaw ⋆ F_ctxW)) m2 := by
      fperm h1
    rw [region_merge_eq (n := tcCap) (by omega) (by omega)] at h2; fperm h2
  have hTdEsNeTc : ∀ q, (q = td'.c0.es ∨ q = td'.c1.es ∨ q = td'.c2.es ∨ q = td'.c3.es ∨
      q = td'.c4.es ∨ q = td'.s0.es ∨ q = td'.s1.es) → q ≠ 0#64 → q ≠ tcRaw := fun q hq hne heq =>
    sep_disjoint_mem_ne (by fperm hRegTc :
      (region tcRaw tcCap ⋆ (td'.mem (H', ext1') stRaw rt 0#64 envRaw ⋆
        (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext1' ⋆ ed.mem (H', ext1') envRaw ⋆ F_ctxW))) m2)
      (fun _ hr => region_mem_base (by omega) hr)
      (fun _ hr => sep_mem_of_left hr fun _ hmT => heq ▸ hTdEsMem hmT q hq hne) rfl
  have hEdEsNeTc : ed.es ≠ 0#64 → ed.es ≠ tcRaw := fun hne heq =>
    sep_disjoint_mem_ne (by fperm hRegTc :
      (region tcRaw tcCap ⋆ (ed.mem (H', ext1') envRaw ⋆
        (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext1' ⋆
         td'.mem (H', ext1') stRaw rt 0#64 envRaw ⋆ F_ctxW))) m2)
      (fun _ hr => region_mem_base (by omega) hr)
      (fun _ hr => sep_mem_of_left hr fun _ hmE => heq ▸ hEdEsMem hmE hne) rfl
  refine lkTwoZoneExt_free_buf htcNe (by omega) htcIn hFr2Old hRegTc fun m3 hm3 => ?_
  let ext2 := AllocMap.erase ext1' tcRaw
  have hle2R : LkHeapLeOn (HeapReach H' (rcSupp (bagAdd (v2BagOfOptPtr r) (bagAdd ed.bag rest))))
      H' H2 :=
    hle2.anti (fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [rcSupp, R_rem, bagAdd] at hq ⊢; omega)
  have hEnv2 : sfSafeEnvInv (H2, ext2) envRaw ed :=
    sfSafeEnvInv_preserve (KeepRaw := fun _ => False) hEnv'
      (lkDecodePreservesOn_of_heapLeOn
        (hle2.anti fun _ => heapReach_mono_roots fun q hq => by
          dsimp only [rcSupp, R_rem, bagAdd] at hq ⊢; omega)
        (fun _ _ h _ => False.elim h)) hInv2.1.1
  have hTc2 : sfSafeTcInv (H2, ext2) stRaw envRaw td' :=
    sfSafeTcInv_preserve hTc'
      (lkDecodePreservesOn_of_heapLeOn
        (hle2.anti fun _ => heapReach_mono_roots fun q hq => by
          dsimp only [rcSupp, R_rem, bagAdd] at hq ⊢; omega)
        (fun _ _ h _ => False.elim h))
  have hAr2 : v2EnvRecArityOk (H2, ext2) ed :=
    cm_envRecArityOk_mono (R := bagEmpty) hEnv' hAr' hInv2.1.1
      (hle2.anti fun _ => heapReach_mono_roots fun q hq => by
        dsimp only [rcSupp, R_rem, bagAdd, bagEmpty] at hq ⊢; omega)
  have hInv2' : v2HeapInv H2 (bagAdd ex (bagAdd ed.bag (bagAdd td'.bag
      (if r = 0#64 then rest else bagAdd (bagSingle r) rest)))) :=
    v2HeapInv_weaken (fun q => by
      by_cases hr : r = 0#64
      · simp only [hr, ↓reduceIte, R_rem, bagAdd, v2BagOfOptPtr, bagEmpty]; omega
      · simp only [hr, ↓reduceIte, R_rem, bagAdd, v2BagOfOptPtr]; omega) hInv2
  have hm3' : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆
      td'.mem (H2, ext2) stRaw rt 0#64 envRaw ⋆ ed.mem (H2, ext2) envRaw ⋆ F_ctxW) m3 := by
    have h1 := sep_mono (P := td'.mem (H', ext1') stRaw rt 0#64 envRaw)
      (fun _ hx => cm_td_mem_mono (HB := H2) (extB := ext2) (fun q c hq hne hpe => by
        dsimp only [ext2]; rw [AllocMap.erase_ne _ (hTdEsNeTc q hq hne)]; exact hpe) hx)
      (by fperm hm3)
    have h2 := sep_mono (P := ed.mem (H', ext1') envRaw)
      (fun _ hx => cm_env_mem_mono (HB := H2) (extB := ext2) (fun c hne hpe => by
        dsimp only [ext2]; rw [AllocMap.erase_ne _ (hEdEsNeTc hne)]; exact hpe) hx)
      (by fperm h1)
    fperm h2
  exact hQ H2 m3 hle2R ⟨hrtNe, hCtxNe, hOps48, hEnv2, hTc2, hAr2, hNg', hInv2', hSplit2,
    by dsimp only [F_ctxW] at hm3'; fperm hm3'⟩

private theorem cm_plain_write_oom_step
    {rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {le errSlot : BitVec 32} {H1 : LkHeapMap} {ext : AllocMap} {ex rest : Bag}
    {ed : LkDecodeEnvData} {td1 : LkDecodeTcStateData} {F_out : Mem 64 → Prop} {m1 : Mem 64}
    {Q : Mem 64 → Prop}
    (hRun : v2AdPlainRunMem rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out H1 ext
      ex ed td1 le errSlot m1)
    (hQ : ∀ m2, v2AdPlainRunMem rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out H1
      ext ex ed td1 le 15#32 m2 → Q m2) :
    sfWriteOptU32 (opsRaw + 48#64) 15#32 m1 Q := by
  rcases hRun with ⟨hrtNe, hCtxNe, hOps48, hEnv, hTc, hAr, hNg, hInv, hSplit, hm⟩
  have hmErr : ((if opsRaw + 48#64 = 0#64 then emp else cell (t := i32) (opsRaw + 48#64) errSlot) ⋆
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
       td1.mem (H1, ext) stRaw rt 0#64 envRaw ⋆ ed.mem (H1, ext) envRaw ⋆
       lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 le 0#32 ⋆
       cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
       cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
       cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out)) m1 := by
    rw [ite_eq_right hOps48]; unfold lkAddDeclTcOpsMem at hm; fperm hm
  refine sfV2AdBridge_writeOptU32_step (err := 15#32) hmErr fun m2 hm2 => ?_
  rw [ite_eq_right hOps48] at hm2
  exact hQ m2 ⟨hrtNe, hCtxNe, hOps48, hEnv, hTc, hAr, hNg, hInv, cm_plain_split_err_upd hSplit,
    by unfold lkAddDeclTcOpsMem; fperm hm2⟩

private theorem cm_plain_enter_tc_isProp_Γ1b
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ1b : CodeSpecEnv)
    (hB : minFloor + tcMemSafeDagConst 0 * (128 + 1) * stepCost ≤ maxB)
    {rt envRaw stRaw tcRaw ty : BitVec 64} {safety : BitVec 32} {tyE : LkExpr}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {rest : Bag} {F_slack F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hrtNe : rt ≠ 0#64) (htcNe : tcRaw ≠ 0#64) (htc8Ne : tcRaw + 8#64 ≠ 0#64)
    (hEnv : sfSafeEnvInv (H, ext) envRaw ed) (hTc : sfSafeTcInv (H, ext) stRaw envRaw td)
    (hVer : td.envVer = lkTcEnvVerTag envRaw ed.ver) (hAr : v2EnvRecArityOk (H, ext) ed)
    (hNg : td.ngIdx.toNat ≤ 0xFFFFFFFF)
    (hInv : v2HeapInv H (bagAdd (v2BagOfOptPtr 1#64) (bagAdd td.bag (bagAdd ed.bag rest))))
    (hSplit : v2ExtFramedSplit ext tcRaw stRaw envRaw ed td F)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      sfTcMem tcRaw stRaw 1#64 0#64 0#64 safety 0#32 0#64 0#64 64#64 128#64
        0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
      td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ ed.mem (H, ext) envRaw ⋆ F_slack ⋆ F) m)
    (hty : LiveExprIn H ty tyE) (hRty : HeapReach H (fun q => 0 < bagAdd ed.bag rest q) ty)
    (hQ : ∀ (res : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap)
        (lh' ln' lp' : BitVec 64) (ds' er' : BitVec 32) (lps' rd' mrd' fuel' : BitVec 64)
        (err' pad' : BitVec 32) (de1' de2' dnm' hooks' nms' : BitVec 64)
        (td' : LkDecodeTcStateData) (m' : Mem 64),
      LkDecodePreservesReach (H, ext) (H', ext') (bagAdd ed.bag rest)
        (fun q => q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
          ∀ mF, F mF → q ∈ mF) →
      sfSafeEnvInv (H', ext') envRaw ed → sfSafeTcInv (H', ext') stRaw envRaw td' →
      v2EnvRecArityOk (H', ext') ed → td'.ngIdx.toNat ≤ 0xFFFFFFFF →
      v2HeapInv H' (bagAdd (v2BagOfOptPtr 0#64) (bagAdd (v2BagOfTcTmp lh' de1' de2' dnm')
        (bagAdd td'.bag (bagAdd ed.bag rest)))) →
      v2ExtFramedSplit ext' tcRaw stRaw envRaw ed td' F →
      LkExtFramed ext'
        (sfTcMem tcRaw stRaw lh' ln' lp' ds' er' lps' rd' mrd' fuel' err' pad'
           de1' de2' dnm' hooks' nms' ⋆
         td'.mem (H', ext') stRaw rt 0#64 envRaw ⋆ ed.mem (H', ext') envRaw ⋆ F_slack ⋆ F) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
       sfTcMem tcRaw stRaw lh' ln' lp' ds' er' lps' rd' mrd' fuel' err' pad'
         de1' de2' dnm' hooks' nms' ⋆
       td'.mem (H', ext') stRaw rt 0#64 envRaw ⋆ ed.mem (H', ext') envRaw ⋆ F_slack ⋆ F) m' →
      Q (res, ()) m') :
    semL2 (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
      "lk_tc_is_prop" [i64, i64] [i32] (tcRaw, ty, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨lkenv, cfg, rawBase, extInv, htc, hst, hrt, hpl, henv, hvr, hhk, _, _, hM, hRenv, hlk,
    hPin, hExtMono, hExtFr, hInvC⟩ :=
    v2PlainTc5_enter_rawExt (lctxNodes := []) hrtNe htc8Ne hEnv hTc hVer hAr hNg
      LiveLctxChainMemSafe.nil hInv hSplit hm
  have h7 := sfMpzBoundLe_budgetApi_7entries_Γ1b_rawExt api ro cfg rawBase extInv
    (fun hle h => hExtMono hle h) (fun h => hExtFr h)
    cm_botΨ_mono (cm_botΨ_le Ψ1b) (fun h => absurd hhk h) (fl := 128) (hM ▸ hB)
  let R_all := bagAdd (v2BagOfOptPtr 1#64) (bagAdd td.bag (bagAdd ed.bag rest))
  let H_sub := lkHeapReachPart H (rcSupp R_all)
  have hLePart : LkHeapLeOn (HeapReach H (rcSupp R_all)) H H_sub := fun p o hp hH =>
    ⟨o, (by unfold H_sub lkHeapReachPart; rw [ite_eq_left hp]; exact hH), rfl, rfl, rfl, rfl⟩
  have hReachLift : HeapReach H (rcSupp R_all) ty :=
    heapReach_mono_roots (fun q hq => by simp only [rcSupp, R_all, bagAdd] at hq ⊢; omega) hRty
  have hReachMask : RcReachMs cfg.R_env (fun _ => 0) (lkHeapMaskTwoZone H_sub) ty := by
    rw [rcReachMs_mask_iff]
    have hr' : HeapReach H (rcSupp (rcFull cfg.R_env (fun _ => 0))) ty :=
      heapReach_mono_roots (fun q hq => by simp only [rcSupp, rcFull, hRenv]; omega) hRty
    exact UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _)
      (hLePart.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, rcFull, hRenv, R_all, bagAdd] at hq ⊢; omega) hp)
      (fun _ hq => TwoZoneReach.root hq) _ hr'
  have hTyLift : LiveExprIn (lkHeapMaskTwoZone H_sub) ty tyE :=
    liveExprIn_mask_iff.mpr (liveExprIn_mono_on hLePart (heapClosed_reach _ _) hReachLift hty)
  have hExit : v2Mr128CacheExitBridge rt 0#64 := v2Mr128CacheExitBridge_holds rt 0#64
  exact htc ▸ h7.2.2.1 (by decide : (128#64 : BitVec 64).toNat ≤ 128) hInvC hTyLift hReachMask
    fun res Hc' m' hStep hInvC' _ => by
      obtain ⟨H', ext', lh', ln', lp', ds', er', lps', rd', mrd', fuel', err', pad',
        de1', de2', dnm', hooks', nms', td', _, hPres, _, hEnv', hTc', hAr', hNg', hInv', hSp',
        hFr', hm'⟩ :=
        hExit (r := 0#64) hrtNe htcNe htc8Ne (by decide : (128#64 : BitVec 64).toNat ≤ 128)
          hEnv hTc hVer hAr hNg LiveLctxChainMemSafe.nil hInv hSplit
          htc hst hrt hpl henv hvr hhk hM hRenv hlk hPin hInvC hStep
          (by simpa using hInvC')
      exact hQ res H' ext' lh' ln' lp' ds' er' lps' rd' mrd' fuel' err' pad' de1' de2' dnm'
        hooks' nms' td' m' hPres hEnv' hTc' hAr' hNg' hInv' hSp' hFr' hm'

private def cm_plain_adPre (rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc : BitVec 64)
    (safety le errSlot : BitVec 32) (ex rest : Bag) (ed : LkDecodeEnvData) (F_out : Mem 64 → Prop)
    (tcCap : Nat) (H1 : LkHeapMap) (ext1 : AllocMap) (td1 : LkDecodeTcStateData)
    (m0 : Mem 64) : Prop :=
  let F_ctx := lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 le 0#32 ⋆
    lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out
  tc ≠ 0#64 ∧ tc + 8#64 ≠ 0#64 ∧ 120 ≤ tcCap ∧ tc.toNat + tcCap < 2 ^ 64 ∧
  ext1 tc = some tcCap ∧ sfSafeEnvInv (H1, ext1) envRaw ed ∧
  sfSafeTcInv (H1, ext1) stRaw envRaw td1 ∧ td1.envVer = lkTcEnvVerTag envRaw ed.ver ∧
  v2EnvRecArityOk (H1, ext1) ed ∧ td1.ngIdx.toNat ≤ 0xFFFFFFFF ∧
  v2HeapInv H1 (bagAdd (v2BagOfOptPtr 1#64) (bagAdd td1.bag (bagAdd ed.bag (bagAdd ex rest)))) ∧
  v2ExtFramedSplit ext1 tc stRaw envRaw ed td1 F_ctx ∧
  (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext1 ⋆
   sfTcMem tc stRaw 1#64 0#64 0#64 safety 0#32 0#64 0#64 64#64 128#64
     0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
   td1.mem (H1, ext1) stRaw rt 0#64 envRaw ⋆ ed.mem (H1, ext1) envRaw ⋆
   region (tc + 120#64) (tcCap - 120) ⋆ F_ctx) m0

private def cm_plain_adPost (rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc r : BitVec 64)
    (le errSlot : BitVec 32) (ex rest : Bag) (ed : LkDecodeEnvData) (F_out : Mem 64 → Prop)
    (tcCap : Nat) (H1 : LkHeapMap) (ext1 : AllocMap) (H' : LkHeapMap) (ext' : AllocMap)
    (td' : LkDecodeTcStateData) (err' : BitVec 32) (m' : Mem 64) : Prop :=
  let F_ctx := lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 le 0#32 ⋆
    lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out
  ∃ (lh' ln' lp' : BitVec 64) (ds' er' : BitVec 32) (lps' rd' mrd' fuel' : BitVec 64)
    (pad' : BitVec 32) (de1' de2' dnm' hooks' nms' : BitVec 64),
    LkDecodePreservesReach (H1, ext1) (H', ext') (bagAdd ed.bag (bagAdd ex rest))
      (fun q => q = tc ∨ q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
        ∀ mF, F_ctx mF → q ∈ mF) ∧
    sfSafeEnvInv (H', ext') envRaw ed ∧ sfSafeTcInv (H', ext') stRaw envRaw td' ∧
    v2EnvRecArityOk (H', ext') ed ∧ td'.ngIdx.toNat ≤ 0xFFFFFFFF ∧
    v2HeapInv H' (bagAdd (v2BagOfOptPtr r) (bagAdd (v2BagOfTcTmp lh' de1' de2' dnm')
      (bagAdd td'.bag (bagAdd ed.bag (bagAdd ex rest))))) ∧
    v2ExtFramedSplit ext' tc stRaw envRaw ed td' F_ctx ∧
    LkExtFramed ext'
      (sfTcMem tc stRaw lh' ln' lp' ds' er' lps' rd' mrd' fuel' err' pad'
         de1' de2' dnm' hooks' nms' ⋆
       td'.mem (H', ext') stRaw rt 0#64 envRaw ⋆ ed.mem (H', ext') envRaw ⋆
       region (tc + 120#64) (tcCap - 120) ⋆ F_ctx) ∧
    (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
     sfTcMem tc stRaw lh' ln' lp' ds' er' lps' rd' mrd' fuel' err' pad'
       de1' de2' dnm' hooks' nms' ⋆
     td'.mem (H', ext') stRaw rt 0#64 envRaw ⋆ ed.mem (H', ext') envRaw ⋆
     region (tc + 120#64) (tcCap - 120) ⋆ F_ctx) m'

public section

/-- **Unconditional `0`-`hΓ1b`, `0`-`hCacheWfBridge` Plain-Mode (`hooks = 0#64`) ALL-4 V2 TC
Adapters Directly Over `Γ1b` (`v2AdPlain_4adapters_Γ1b_uncond`):**
discharges `lk_sf_v2_ad_check`, `lk_sf_v2_ad_ensure_sort`, `lk_sf_v2_ad_is_prop`, and
`lk_sf_v2_ad_is_def_eq` directly inside `sfV2AdTcEnv ro Ψ semL2 Γ1b` over `v2AdPlainRunMem`
(**ZERO `hΓ1b`**, **ZERO `hCacheWfBridge`**, **ZERO `hTcClrC`**!). -/
theorem v2AdPlain_4adapters_Γ1b_uncond
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ Ψ1b : CodeSpecEnv)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hB : minFloor + tcMemSafeDagConst 0 * (128 + 1) * stepCost ≤ maxB)
    {rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {F_out : Mem 64 → Prop} :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    let ΓAd := sfV2AdTcEnv ro Ψ semL2 Γ1b
    (∀ {rest : Bag} {e lp : BitVec 64} {eV : LkExpr} {lpsV : List LkName}
        {safety le errSlot : BitVec 32} {H : LkHeapMap} {ext : AllocMap} {ex : Bag}
        {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {m : Mem 64} {Q : Post [i64]},
      LiveExprIn H e eV → HeapReach H (fun q => 0 < rest q) e →
      LiveLpsIn H lp lpsV → HeapReach H (fun q => 0 < rest q) lp →
      v2AdPlainRunMem rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out H ext ex ed
        td le errSlot m →
      (∀ (r : BitVec 64) (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData)
          (errOut : BitVec 32) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
        (r ≠ 0#64 → ∃ rV : LkExpr, LiveExprIn H' r rV) →
        v2AdPlainRunMem rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          (if r = 0#64 then rest else bagAdd (bagSingle r) rest) F_out H' ext' ex ed td' le
          errOut m' → Q (r, ()) m') →
      ΓAd "lk_sf_v2_ad_check" [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, e, lp, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {rest : Bag} {se oe : BitVec 64} {seV : LkExpr} {safety le errSlot : BitVec 32}
        {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {ed : LkDecodeEnvData}
        {td : LkDecodeTcStateData} {m : Mem 64} {Q : Post [i64]},
      LiveExprIn H se seV → HeapReach H (fun q => 0 < rest q) se →
      (oe = 0#64 ∨ (∃ oeV : LkExpr, LiveExprIn H oe oeV) ∧ HeapReach H (fun q => 0 < rest q) oe) →
      v2AdPlainRunMem rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out H ext ex ed
        td le errSlot m →
      (∀ (r : BitVec 64) (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData)
          (errOut : BitVec 32) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
        (r ≠ 0#64 → ∃ uV : LkLevel, LiveExprIn H' r (.sort uV)) →
        v2AdPlainRunMem rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          (if r = 0#64 then rest else bagAdd (bagSingle r) rest) F_out H' ext' ex ed td' le
          errOut m' → Q (r, ()) m') →
      ΓAd "lk_sf_v2_ad_ensure_sort" [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, se, oe, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {rest : Bag} {ty : BitVec 64} {tyV : LkExpr} {safety le errSlot : BitVec 32}
        {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {ed : LkDecodeEnvData}
        {td : LkDecodeTcStateData} {m : Mem 64} {Q : Post [i32]},
      LiveExprIn H ty tyV → HeapReach H (fun q => 0 < rest q) ty →
      v2AdPlainRunMem rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out H ext ex ed
        td le errSlot m →
      (∀ (res : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData)
          (errOut : BitVec 32) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
        v2AdPlainRunMem rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out H' ext' ex
          ed td' le errOut m' → Q (res, ()) m') →
      ΓAd "lk_sf_v2_ad_is_prop" [i64, i64, i32, i64, i64] [i32]
        (ctxRaw, envRaw, safety, ty, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {rest : Bag} {t s : BitVec 64} {tV sV : LkExpr} {safety le errSlot : BitVec 32}
        {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {ed : LkDecodeEnvData}
        {td : LkDecodeTcStateData} {m : Mem 64} {Q : Post [i32]},
      LiveExprIn H t tV → HeapReach H (fun q => 0 < rest q) t →
      LiveExprIn H s sV → HeapReach H (fun q => 0 < rest q) s →
      v2AdPlainRunMem rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out H ext ex ed
        td le errSlot m →
      (∀ (res : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData)
          (errOut : BitVec 32) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
        v2AdPlainRunMem rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out H' ext' ex
          ed td' le errOut m' → Q (res, ()) m') →
      ΓAd "lk_sf_v2_ad_is_def_eq" [i64, i64, i32, i64, i64, i64] [i32]
        (ctxRaw, envRaw, safety, t, s, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False)) := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  have h2step : minFloor + 2 * stepCost ≤ maxB := by
    have hm : 2 * stepCost ≤ tcMemSafeDagConst 0 * (128 + 1) * stepCost :=
      Nat.mul_le_mul_right stepCost cm_dagConst_pos
    omega
  obtain ⟨hMal, hFree, hInc, hInit, _⟩ := sfV2AdBridge_extSem_has_lifecycle_Γ1b api ro Ψ1b h2step
  have hL1_1b : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ1b := cm_sfCanonΓL1_le_Γ1b ro Ψ1b
  have hClrL2 := sfL2_has_tc_state_clear_caches_v2 api hL1_1b hnd (by omega)
  have hClr : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b).Has
      "lk_tc_state_clear_caches" v2TcClearCachesSpec := fun xs m Q _ hs => by
    dsimp only [extendSemEnv]; rw [ite_eq_left cm_l2Mem_3.1]
    exact hClrL2 xs m Q (fun _ _ _ _ => False) hs
  have hDec1 : Γ1b.Has "lk_dec" lkDecExtCoreSpec := fun xs m Q X hs =>
    cm_reach_sig_lift (by decide)
      (UnivMpzBoundLeEnv.sfMpzBoundLe_lift_asm
        (UnivTcFullAssemblyWpBase.sfAssemblyCore_compiledCalleeEnv sfBotCodeSpec).hDecExt
        xs m Q X hs)
  have hLctxD1 : Γ1b.Has "lk_lctx_destroy" UnivV2SimpleIndSafeL1.lkLctxDestroyExtSpec :=
    fun xs m Q X hs => hL1_1b _ _ _ xs m Q X
      ((UnivV2SimpleIndSafeL1.sfCanonΓL1_has_v2_rec_lctx_lvl ro hnd).2.2.2.2.2.2.2.2.2.1
        xs m Q X hs)
  have hDestL2 := sfL2_has_v2_tc_destroy api hDec1 hLctxD1 hB
  have hDest : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b).Has
      "lk_tc_destroy" v2TcDestroySpec := fun xs m Q _ hs => by
    dsimp only [extendSemEnv]; rw [ite_eq_left cm_l2Mem_3.2.2]
    exact hDestL2 xs m Q (fun _ _ _ _ => False) hs
  have hTc5 := v2PlainTc5SafeEx_of_budgetApi_Γ1b api ro Ψ1b rt 0#64 hB
  have hSemExt : ∀ {nm as bs} {P : Tup Val as → Mem 64 → Post bs → Prop},
      nm ∈ lkSfTcEngineSccMod.fns.map Fn.name →
      (∀ xs m Q, P xs m Q → semL2 Γ1b nm as bs xs m Q (fun _ _ _ _ => False)) →
      (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b).Has nm
        (fun xs m Q _ => P xs m Q) :=
    fun hmem h xs m Q _ hs => by
      dsimp only [extendSemEnv]; rw [ite_eq_left hmem]; exact h xs m Q hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro rest e lp eV lpsV safety le errSlot H ext ex ed td m Q he hRe hlp hRlp hRun hCont
    let S_chk : Spec [i64, i64, i64] [i64] := fun (tc, a0, a1, ()) m0 Q0 _ =>
      ∃ tcCap H1 ext1 td1,
        cm_plain_adPre rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc safety le errSlot ex
          rest ed F_out tcCap H1 ext1 td1 m0 ∧
        LiveExprIn H1 a0 eV ∧ HeapReach H1 (fun q => 0 < bagAdd ed.bag (bagAdd ex rest) q) a0 ∧
        LiveLpsIn H1 a1 lpsV ∧ HeapReach H1 (fun q => 0 < bagAdd ed.bag (bagAdd ex rest) q) a1 ∧
        ∀ r H' ext' td' err' m',
          cm_plain_adPost rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc r le errSlot ex
            rest ed F_out tcCap H1 ext1 H' ext' td' err' m' →
          (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q0 (r, ()) m'
    have hS_chkM : Env.QuotProofs.SpecMono S_chk :=
      fun ⟨_, _, _, ⟨⟩⟩ _ _ _ _ _ ⟨c, H1, e1, t1, h1, h2, h3, h4, h5, hk⟩ hi =>
        ⟨c, H1, e1, t1, h1, h2, h3, h4, h5, fun r H' ext' td' err' m' hp hr =>
          hi _ _ (hk r H' ext' td' err' m' hp hr)⟩
    have hS_chk : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b).Has "lk_tc_check"
        S_chk := hSemExt (by decide) fun ⟨tc, a0, a1, ⟨⟩⟩ m0 Q0
      ⟨tcCap, H1, ext1, td1, ⟨htcNe, htc8Ne, _, _, _, hEnv1, hTc1, hVer1, hAr1, hNg1, hInv1, hSp1,
        hm0⟩, ha0, hra0, ha1, hra1, hk⟩ =>
      hTc5.2.2.1 ⟨hRun.1, htcNe, htc8Ne, by decide, hEnv1, hTc1, hVer1, hAr1, hNg1,
        LiveLctxChainMemSafe.nil, hInv1, hSp1, cm_plain_extFramed_of_split hEnv1 hSp1, hm0⟩
        ha0 hra0 ha1 hra1 fun r H' ext' m'
        ⟨lh', ln', lp', ds', er', lps', rd', mrd', fuel', err', pad', de1', de2', dnm', hooks',
         nms', td', hPr, _, hE', hT', hA', hN', hI', hS', hF', hm'⟩ hrE =>
        hk r H' ext' td' err' m' ⟨lh', ln', lp', ds', er', lps', rd', mrd', fuel', pad', de1',
          de2', dnm', hooks', nms', hPr, hE', hT', hA', hN', hI', hS', hF', hm'⟩ hrE
    apply sfV2AdTcEnv_has_ad_check ro Ψ semL2 Γ1b cm_clearCaches_mono c0MheapMallocSpec_mono_d2
      sfV2AdBridge_tcInit_mono cm_tcDest_mono c0MheapFreeSpec_mono_d2 hS_chkM
      hClr hMal hInit hInc hDest hFree hS_chk
    dsimp only [lkSfAdExprCbSpec]
    refine cm_plain_sync_alloc_step hRun
      (fun H1 td1 m1 hle1 hRun1 => by
        dsimp only; rw [ite_eq_left rfl]
        exact cm_plain_write_oom_step hRun1 fun m2 hRun2 =>
          hCont 0#64 H1 ext td1 15#32 m2 hle1 (fun h => absurd rfl h) (by simpa using hRun2))
      fun tcRaw tcCap H1 td1 m1 htcNe htc8Ne h120 hfit _ hle1 hEnv1 hTc1 hVer1 hAr1 hNg1 hInv1
        hSp1 hm1 => ?_
    dsimp only; rw [ite_eq_right htcNe]
    have hLift : ∀ {x : BitVec 64}, HeapReach H (fun q => 0 < rest q) x →
        HeapReach H1 (fun q => 0 < bagAdd ed.bag (bagAdd ex rest) q) x := fun hr =>
      heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, bagAdd] at hq ⊢; omega)
        (lkHeapLeOn_reach_mono hle1 (heapReach_mono_roots (fun q hq => by
          dsimp only [rcSupp, bagAdd] at hq ⊢; omega) hr))
    refine ⟨tcCap, H1, AllocMap.insert ext tcRaw tcCap, td1,
      ⟨htcNe, htc8Ne, h120, hfit, AllocMap.insert_self _ _ _, hEnv1, hTc1, hVer1, hAr1, hNg1,
       hInv1, hSp1, hm1⟩,
      liveExprIn_mono_on hle1 (heapClosed_reach _ _) (heapReach_mono_roots (fun q hq => by
        dsimp only [rcSupp, bagAdd] at hq ⊢; omega) hRe) he, hLift hRe,
      liveLpsIn_mono_on hle1 (heapClosed_reach _ _) (heapReach_mono_roots (fun q hq => by
        dsimp only [rcSupp, bagAdd] at hq ⊢; omega) hRlp) hlp, hLift hRlp,
      fun r H' ext' td' err' m' ⟨lh', ln', lp', ds', er', lps', rd', mrd', fuel', pad', de1', de2',
        dnm', hooks', nms', hPr, hE', hT', hA', hN', hI', hS', hF', hm'⟩ hrE => ?_⟩
    refine ⟨err', _, by unfold sfTcMem sfKernelDiagMem at hm'; fperm hm', ?_⟩
    have htcIn' : ext' tcRaw = some tcCap :=
      (hPr.1.2 tcRaw 120 tcCap (Or.inl rfl)
        ⟨AllocMap.insert_self _ _ _, htcNe, h120, by omega, hfit⟩).1
    refine cm_plain_write_free_step hRun.1 hRun.2.1 hRun.2.2.1 htcNe h120 hfit htcIn' hE' hT' hA'
      hN' hI' hS' hF' hm' fun H2 m2 hle2 hRun2 => ?_
    have hle1' : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd ed.bag rest))) H1 H' :=
      hPr.2.anti fun _ => heapReach_mono_roots fun q hq => by
        dsimp only [rcSupp, bagAdd] at hq ⊢; omega
    have hle2' : LkHeapLeOn (HeapReach H' (rcSupp (bagAdd ed.bag rest))) H' H2 :=
      hle2.anti fun _ => heapReach_mono_roots fun q hq => by
        dsimp only [rcSupp, bagAdd] at hq ⊢; omega
    refine hCont r H2 (AllocMap.erase ext' tcRaw) td' _ m2
      (lkHeapLeOn_reach_trans (lkHeapLeOn_reach_trans hle1 hle1') hle2') (fun hr => ?_) hRun2
    obtain ⟨rE, hrE'⟩ := hrE hr
    exact ⟨rE, liveExprIn_mono_on hle2 (heapClosed_reach _ _) (TwoZoneReach.root (by
      dsimp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hr]
      have := bagSingle_pos r; omega)) hrE'⟩
  · intro rest se oe seV safety le errSlot H ext ex ed td m Q hse hRse hoe hRun hCont
    let S_es : Spec [i64, i64, i64] [i64] := fun (tc, a0, a1, ()) m0 Q0 _ =>
      ∃ tcCap H1 ext1 td1,
        cm_plain_adPre rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc safety le errSlot ex
          rest ed F_out tcCap H1 ext1 td1 m0 ∧
        LiveExprIn H1 a0 seV ∧ HeapReach H1 (fun q => 0 < bagAdd ed.bag (bagAdd ex rest) q) a0 ∧
        LkLiveObjAtH H1 a1 ∧
        (a1 = 0#64 ∨ HeapReach H1 (fun q => 0 < bagAdd ed.bag (bagAdd ex rest) q) a1) ∧
        ∀ r H' ext' td' err' m',
          cm_plain_adPost rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc r le errSlot ex
            rest ed F_out tcCap H1 ext1 H' ext' td' err' m' →
          (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) → Q0 (r, ()) m'
    have hS_esM : Env.QuotProofs.SpecMono S_es :=
      fun ⟨_, _, _, ⟨⟩⟩ _ _ _ _ _ ⟨c, H1, e1, t1, h1, h2, h3, h4, h5, hk⟩ hi =>
        ⟨c, H1, e1, t1, h1, h2, h3, h4, h5, fun r H' ext' td' err' m' hp hr =>
          hi _ _ (hk r H' ext' td' err' m' hp hr)⟩
    have hS_es : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b).Has
        "lk_tc_ensure_sort" S_es := hSemExt (by decide) fun ⟨tc, a0, a1, ⟨⟩⟩ m0 Q0
      ⟨tcCap, H1, ext1, td1, ⟨htcNe, htc8Ne, _, _, _, hEnv1, hTc1, hVer1, hAr1, hNg1, hInv1, hSp1,
        hm0⟩, ha0, hra0, ha1, hra1, hk⟩ =>
      hTc5.2.2.2.1 ⟨hRun.1, htcNe, htc8Ne, by decide, hEnv1, hTc1, hVer1, hAr1, hNg1,
        LiveLctxChainMemSafe.nil, hInv1, hSp1, cm_plain_extFramed_of_split hEnv1 hSp1, hm0⟩
        ha0 hra0 ha1 hra1 fun r H' ext' m'
        ⟨lh', ln', lp', ds', er', lps', rd', mrd', fuel', err', pad', de1', de2', dnm', hooks',
         nms', td', hPr, _, hE', hT', hA', hN', hI', hS', hF', hm'⟩ hrE =>
        hk r H' ext' td' err' m' ⟨lh', ln', lp', ds', er', lps', rd', mrd', fuel', pad', de1',
          de2', dnm', hooks', nms', hPr, hE', hT', hA', hN', hI', hS', hF', hm'⟩ hrE
    apply sfV2AdTcEnv_has_ad_ensure_sort ro Ψ semL2 Γ1b cm_clearCaches_mono
      c0MheapMallocSpec_mono_d2 sfV2AdBridge_tcInit_mono cm_tcDest_mono c0MheapFreeSpec_mono_d2
      hS_esM hClr hMal hInit hInc hDest hFree hS_es
    dsimp only [lkSfAdExprCbSpec]
    refine cm_plain_sync_alloc_step hRun
      (fun H1 td1 m1 hle1 hRun1 => by
        dsimp only; rw [ite_eq_left rfl]
        exact cm_plain_write_oom_step hRun1 fun m2 hRun2 =>
          hCont 0#64 H1 ext td1 15#32 m2 hle1 (fun h => absurd rfl h) (by simpa using hRun2))
      fun tcRaw tcCap H1 td1 m1 htcNe htc8Ne h120 hfit _ hle1 hEnv1 hTc1 hVer1 hAr1 hNg1 hInv1
        hSp1 hm1 => ?_
    dsimp only; rw [ite_eq_right htcNe]
    have hLift : ∀ {x : BitVec 64}, HeapReach H (fun q => 0 < rest q) x →
        HeapReach H1 (fun q => 0 < bagAdd ed.bag (bagAdd ex rest) q) x := fun hr =>
      heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, bagAdd] at hq ⊢; omega)
        (lkHeapLeOn_reach_mono hle1 (heapReach_mono_roots (fun q hq => by
          dsimp only [rcSupp, bagAdd] at hq ⊢; omega) hr))
    have ⟨hoeObj1, hoeR1⟩ :
        LkLiveObjAtH H1 oe ∧
        (oe = 0#64 ∨ HeapReach H1 (fun q => 0 < bagAdd ed.bag (bagAdd ex rest) q) oe) := by
      rcases hoe with rfl | ⟨⟨oeV, hoeL⟩, hoeR⟩
      · exact ⟨Or.inl rfl, Or.inl rfl⟩
      · have hoe1 := liveExprIn_mono_on hle1 (heapClosed_reach _ _)
          (heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, bagAdd] at hq ⊢; omega) hoeR)
          hoeL
        exact ⟨UnivTcDefEqDeltaWpBase.liveExprIn_liveObjAtH hoe1, Or.inr (hLift hoeR)⟩
    refine ⟨tcCap, H1, AllocMap.insert ext tcRaw tcCap, td1,
      ⟨htcNe, htc8Ne, h120, hfit, AllocMap.insert_self _ _ _, hEnv1, hTc1, hVer1, hAr1, hNg1,
       hInv1, hSp1, hm1⟩,
      liveExprIn_mono_on hle1 (heapClosed_reach _ _) (heapReach_mono_roots (fun q hq => by
        dsimp only [rcSupp, bagAdd] at hq ⊢; omega) hRse) hse, hLift hRse, hoeObj1, hoeR1,
      fun r H' ext' td' err' m' ⟨lh', ln', lp', ds', er', lps', rd', mrd', fuel', pad', de1', de2',
        dnm', hooks', nms', hPr, hE', hT', hA', hN', hI', hS', hF', hm'⟩ hrE => ?_⟩
    refine ⟨err', _, by unfold sfTcMem sfKernelDiagMem at hm'; fperm hm', ?_⟩
    have htcIn' : ext' tcRaw = some tcCap :=
      (hPr.1.2 tcRaw 120 tcCap (Or.inl rfl)
        ⟨AllocMap.insert_self _ _ _, htcNe, h120, by omega, hfit⟩).1
    refine cm_plain_write_free_step hRun.1 hRun.2.1 hRun.2.2.1 htcNe h120 hfit htcIn' hE' hT' hA'
      hN' hI' hS' hF' hm' fun H2 m2 hle2 hRun2 => ?_
    have hle1' : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd ed.bag rest))) H1 H' :=
      hPr.2.anti fun _ => heapReach_mono_roots fun q hq => by
        dsimp only [rcSupp, bagAdd] at hq ⊢; omega
    have hle2' : LkHeapLeOn (HeapReach H' (rcSupp (bagAdd ed.bag rest))) H' H2 :=
      hle2.anti fun _ => heapReach_mono_roots fun q hq => by
        dsimp only [rcSupp, bagAdd] at hq ⊢; omega
    refine hCont r H2 (AllocMap.erase ext' tcRaw) td' _ m2
      (lkHeapLeOn_reach_trans (lkHeapLeOn_reach_trans hle1 hle1') hle2') (fun hr => ?_) hRun2
    obtain ⟨uE, huE'⟩ := hrE hr
    exact ⟨uE, liveExprIn_mono_on hle2 (heapClosed_reach _ _) (TwoZoneReach.root (by
      dsimp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hr]
      have := bagSingle_pos r; omega)) huE'⟩
  · intro rest ty tyV safety le errSlot H ext ex ed td m Q hty hRty hRun hCont
    let S_ip : Spec [i64, i64] [i32] := fun (tc, a0, ()) m0 Q0 _ =>
      ∃ tcCap H1 ext1 td1,
        cm_plain_adPre rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc safety le errSlot ex
          rest ed F_out tcCap H1 ext1 td1 m0 ∧
        LiveExprIn H1 a0 tyV ∧ HeapReach H1 (fun q => 0 < bagAdd ed.bag (bagAdd ex rest) q) a0 ∧
        ∀ res H' ext' td' err' m',
          cm_plain_adPost rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc 0#64 le errSlot ex
            rest ed F_out tcCap H1 ext1 H' ext' td' err' m' → Q0 (res, ()) m'
    have hS_ipM : Env.QuotProofs.SpecMono S_ip :=
      fun ⟨_, _, ⟨⟩⟩ _ _ _ _ _ ⟨c, H1, e1, t1, h1, h2, h3, hk⟩ hi =>
        ⟨c, H1, e1, t1, h1, h2, h3, fun res H' ext' td' err' m' hp =>
          hi _ _ (hk res H' ext' td' err' m' hp)⟩
    have hS_ip : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b).Has "lk_tc_is_prop"
        S_ip := hSemExt (by decide) fun ⟨tc, a0, ⟨⟩⟩ m0 Q0
      ⟨tcCap, H1, ext1, td1, ⟨htcNe, htc8Ne, _, _, _, hEnv1, hTc1, hVer1, hAr1, hNg1, hInv1, hSp1,
        hm0⟩, ha0, hra0, hk⟩ =>
      cm_plain_enter_tc_isProp_Γ1b api ro Ψ1b hB hRun.1 htcNe htc8Ne hEnv1 hTc1 hVer1 hAr1 hNg1
        hInv1 hSp1 hm0 ha0 hra0 fun res H' ext' lh' ln' lp' ds' er' lps' rd' mrd' fuel' err' pad'
        de1' de2' dnm' hooks' nms' td' m' hPr hE' hT' hA' hN' hI' hS' hF' hm' =>
        hk res H' ext' td' err' m' ⟨lh', ln', lp', ds', er', lps', rd', mrd', fuel', pad', de1',
          de2', dnm', hooks', nms', hPr, hE', hT', hA', hN', hI', hS', hF', hm'⟩
    apply sfV2AdTcEnv_has_ad_is_prop ro Ψ semL2 Γ1b cm_clearCaches_mono
      c0MheapMallocSpec_mono_d2 sfV2AdBridge_tcInit_mono cm_tcDest_mono c0MheapFreeSpec_mono_d2
      hS_ipM hClr hMal hInit hInc hDest hFree hS_ip
    dsimp only [lkSfAdIsPropSpec]
    refine cm_plain_sync_alloc_step hRun
      (fun H1 td1 m1 hle1 hRun1 => by
        dsimp only; rw [ite_eq_left rfl]
        exact cm_plain_write_oom_step hRun1 fun m2 hRun2 =>
          hCont 0#32 H1 ext td1 15#32 m2 hle1 hRun2)
      fun tcRaw tcCap H1 td1 m1 htcNe htc8Ne h120 hfit _ hle1 hEnv1 hTc1 hVer1 hAr1 hNg1 hInv1
        hSp1 hm1 => ?_
    dsimp only; rw [ite_eq_right htcNe]
    have hLift : ∀ {x : BitVec 64}, HeapReach H (fun q => 0 < rest q) x →
        HeapReach H1 (fun q => 0 < bagAdd ed.bag (bagAdd ex rest) q) x := fun hr =>
      heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, bagAdd] at hq ⊢; omega)
        (lkHeapLeOn_reach_mono hle1 (heapReach_mono_roots (fun q hq => by
          dsimp only [rcSupp, bagAdd] at hq ⊢; omega) hr))
    refine ⟨tcCap, H1, AllocMap.insert ext tcRaw tcCap, td1,
      ⟨htcNe, htc8Ne, h120, hfit, AllocMap.insert_self _ _ _, hEnv1, hTc1, hVer1, hAr1, hNg1,
       hInv1, hSp1, hm1⟩,
      liveExprIn_mono_on hle1 (heapClosed_reach _ _) (heapReach_mono_roots (fun q hq => by
        dsimp only [rcSupp, bagAdd] at hq ⊢; omega) hRty) hty, hLift hRty,
      fun res H' ext' td' err' m' ⟨lh', ln', lp', ds', er', lps', rd', mrd', fuel', pad', de1',
        de2', dnm', hooks', nms', hPr, hE', hT', hA', hN', hI', hS', hF', hm'⟩ => ?_⟩
    have htcIn' : ext' tcRaw = some tcCap :=
      (hPr.1.2 tcRaw 120 tcCap (Or.inl rfl)
        ⟨AllocMap.insert_self _ _ _, htcNe, h120, by omega, hfit⟩).1
    have hle1' : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd ed.bag rest))) H1 H' :=
      hPr.2.anti fun _ => heapReach_mono_roots fun q hq => by
        dsimp only [rcSupp, bagAdd] at hq ⊢; omega
    dsimp only; by_cases hr2 : res = 2#32
    · rw [ite_eq_left hr2]
      refine ⟨err', _, by unfold sfTcMem sfKernelDiagMem at hm'; fperm hm', ?_⟩
      refine cm_plain_write_free_step (r := 0#64) hRun.1 hRun.2.1 hRun.2.2.1 htcNe h120 hfit
        htcIn' hE' hT' hA' hN' hI' hS' hF' hm' fun H2 m2 hle2 hRun2 =>
        hCont 0#32 H2 (AllocMap.erase ext' tcRaw) td' _ m2
          (lkHeapLeOn_reach_trans (lkHeapLeOn_reach_trans hle1 hle1')
            (hle2.anti fun _ => heapReach_mono_roots fun q hq => by
              dsimp only [rcSupp, bagAdd] at hq ⊢; omega))
          (by simpa using hRun2)
    · rw [ite_eq_right hr2]
      refine cm_plain_write_free_step (r := 0#64) hRun.1 hRun.2.1 hRun.2.2.1 htcNe h120 hfit
        htcIn' hE' hT' hA' hN' hI' hS' hF' hm' fun H2 m2 hle2 hRun2 =>
        hCont (if res = 1#32 then 1#32 else 0#32) H2 (AllocMap.erase ext' tcRaw) td' 0#32 m2
          (lkHeapLeOn_reach_trans (lkHeapLeOn_reach_trans hle1 hle1')
            (hle2.anti fun _ => heapReach_mono_roots fun q hq => by
              dsimp only [rcSupp, bagAdd] at hq ⊢; omega))
          (by simpa using hRun2)
  · intro rest t s tV sV safety le errSlot H ext ex ed td m Q ht hRt hs hRs hRun hCont
    let S_de : Spec [i64, i64, i64] [i32] := fun (tc, a0, a1, ()) m0 Q0 _ =>
      ∃ tcCap H1 ext1 td1,
        cm_plain_adPre rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc safety le errSlot ex
          rest ed F_out tcCap H1 ext1 td1 m0 ∧
        LiveExprIn H1 a0 tV ∧ HeapReach H1 (fun q => 0 < bagAdd ed.bag (bagAdd ex rest) q) a0 ∧
        LiveExprIn H1 a1 sV ∧ HeapReach H1 (fun q => 0 < bagAdd ed.bag (bagAdd ex rest) q) a1 ∧
        ∀ res H' ext' td' err' m',
          cm_plain_adPost rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc 0#64 le errSlot ex
            rest ed F_out tcCap H1 ext1 H' ext' td' err' m' → Q0 (res, ()) m'
    have hS_deM : Env.QuotProofs.SpecMono S_de :=
      fun ⟨_, _, _, ⟨⟩⟩ _ _ _ _ _ ⟨c, H1, e1, t1, h1, h2, h3, h4, h5, hk⟩ hi =>
        ⟨c, H1, e1, t1, h1, h2, h3, h4, h5, fun res H' ext' td' err' m' hp =>
          hi _ _ (hk res H' ext' td' err' m' hp)⟩
    have hS_de : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b).Has
        "lk_tc_is_def_eq" S_de := hSemExt (by decide) fun ⟨tc, a0, a1, ⟨⟩⟩ m0 Q0
      ⟨tcCap, H1, ext1, td1, ⟨htcNe, htc8Ne, _, _, _, hEnv1, hTc1, hVer1, hAr1, hNg1, hInv1, hSp1,
        hm0⟩, ha0, hra0, ha1, hra1, hk⟩ =>
      hTc5.2.2.2.2 ⟨hRun.1, htcNe, htc8Ne, by decide, hEnv1, hTc1, hVer1, hAr1, hNg1,
        LiveLctxChainMemSafe.nil, hInv1, hSp1, cm_plain_extFramed_of_split hEnv1 hSp1, hm0⟩
        ha0 hra0 ha1 hra1 fun res H' ext' m'
        ⟨lh', ln', lp', ds', er', lps', rd', mrd', fuel', err', pad', de1', de2', dnm', hooks',
         nms', td', hPr, _, hE', hT', hA', hN', hI', hS', hF', hm'⟩ =>
        hk res H' ext' td' err' m' ⟨lh', ln', lp', ds', er', lps', rd', mrd', fuel', pad', de1',
          de2', dnm', hooks', nms', hPr, hE', hT', hA', hN', hI', hS', hF', hm'⟩
    apply sfV2AdTcEnv_has_ad_is_def_eq ro Ψ semL2 Γ1b cm_clearCaches_mono
      c0MheapMallocSpec_mono_d2 sfV2AdBridge_tcInit_mono cm_tcDest_mono c0MheapFreeSpec_mono_d2
      hS_deM hClr hMal hInit hInc hDest hFree hS_de
    dsimp only [lkSfAdIsDefEqSpec]
    refine cm_plain_sync_alloc_step hRun
      (fun H1 td1 m1 hle1 hRun1 => by
        dsimp only; rw [ite_eq_left rfl]
        exact cm_plain_write_oom_step hRun1 fun m2 hRun2 =>
          hCont 0#32 H1 ext td1 15#32 m2 hle1 hRun2)
      fun tcRaw tcCap H1 td1 m1 htcNe htc8Ne h120 hfit _ hle1 hEnv1 hTc1 hVer1 hAr1 hNg1 hInv1
        hSp1 hm1 => ?_
    dsimp only; rw [ite_eq_right htcNe]
    have hLift : ∀ {x : BitVec 64}, HeapReach H (fun q => 0 < rest q) x →
        HeapReach H1 (fun q => 0 < bagAdd ed.bag (bagAdd ex rest) q) x := fun hr =>
      heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, bagAdd] at hq ⊢; omega)
        (lkHeapLeOn_reach_mono hle1 (heapReach_mono_roots (fun q hq => by
          dsimp only [rcSupp, bagAdd] at hq ⊢; omega) hr))
    refine ⟨tcCap, H1, AllocMap.insert ext tcRaw tcCap, td1,
      ⟨htcNe, htc8Ne, h120, hfit, AllocMap.insert_self _ _ _, hEnv1, hTc1, hVer1, hAr1, hNg1,
       hInv1, hSp1, hm1⟩,
      liveExprIn_mono_on hle1 (heapClosed_reach _ _) (heapReach_mono_roots (fun q hq => by
        dsimp only [rcSupp, bagAdd] at hq ⊢; omega) hRt) ht, hLift hRt,
      liveExprIn_mono_on hle1 (heapClosed_reach _ _) (heapReach_mono_roots (fun q hq => by
        dsimp only [rcSupp, bagAdd] at hq ⊢; omega) hRs) hs, hLift hRs,
      fun res H' ext' td' err' m' ⟨lh', ln', lp', ds', er', lps', rd', mrd', fuel', pad', de1',
        de2', dnm', hooks', nms', hPr, hE', hT', hA', hN', hI', hS', hF', hm'⟩ => ?_⟩
    have htcIn' : ext' tcRaw = some tcCap :=
      (hPr.1.2 tcRaw 120 tcCap (Or.inl rfl)
        ⟨AllocMap.insert_self _ _ _, htcNe, h120, by omega, hfit⟩).1
    have hle1' : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd ed.bag rest))) H1 H' :=
      hPr.2.anti fun _ => heapReach_mono_roots fun q hq => by
        dsimp only [rcSupp, bagAdd] at hq ⊢; omega
    dsimp only; by_cases hr2 : res = 2#32
    · rw [ite_eq_left hr2]
      refine ⟨err', _, by unfold sfTcMem sfKernelDiagMem at hm'; fperm hm', ?_⟩
      refine cm_plain_write_free_step (r := 0#64) hRun.1 hRun.2.1 hRun.2.2.1 htcNe h120 hfit
        htcIn' hE' hT' hA' hN' hI' hS' hF' hm' fun H2 m2 hle2 hRun2 =>
        hCont 0#32 H2 (AllocMap.erase ext' tcRaw) td' _ m2
          (lkHeapLeOn_reach_trans (lkHeapLeOn_reach_trans hle1 hle1')
            (hle2.anti fun _ => heapReach_mono_roots fun q hq => by
              dsimp only [rcSupp, bagAdd] at hq ⊢; omega))
          (by simpa using hRun2)
    · rw [ite_eq_right hr2]
      refine cm_plain_write_free_step (r := 0#64) hRun.1 hRun.2.1 hRun.2.2.1 htcNe h120 hfit
        htcIn' hE' hT' hA' hN' hI' hS' hF' hm' fun H2 m2 hle2 hRun2 =>
        hCont (if res = 1#32 then 1#32 else 0#32) H2 (AllocMap.erase ext' tcRaw) td' 0#32 m2
          (lkHeapLeOn_reach_trans (lkHeapLeOn_reach_trans hle1 hle1')
            (hle2.anti fun _ => heapReach_mono_roots fun q hq => by
              dsimp only [rcSupp, bagAdd] at hq ⊢; omega))
          (by simpa using hRun2)

/-! ## 3. Unconditional `0`-`hΓ1b`, `0`-`hCacheWfBridge` Mode-V Live Hit/Miss `4`-Adapters -/

/-- **Unconditional `0`-`hΓ1b`, `0`-`hCacheWfBridge` Mode-V Live Hit/Miss ALL-4 V2 TC Adapters
Directly Over `Γ1b` (`v2AdMvPlug_4adapters_Γ1b_uncond`):**
composes MR 185's `UnivV2Layer1bGlueTop.lkSfV2Ad4_budgetApi_Γ1b_v2Plug_live` (ZERO `hΓ1b`!) with
MR 184's `UnivV2CacheDriverPlug.v2AdMvPlug_cacheWfBridge_holds` (ZERO `hCacheWfBridge`!) over
`v2AdMvPlugRunMem` (**ZERO `hΓ1b`, ZERO `hCacheWfBridge`, ZERO `hCbMiss`, ZERO `hNb5Safe`**)! -/
theorem v2AdMvPlug_4adapters_Γ1b_uncond
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ_inner Ψ_tc Ψ1b Ψ_ad : CodeSpecEnv) (Γbase : Env) {Γ₀_in : Env}
    (hxb : EnvXFree Γbase) (hΨM : ∀ p a b, Env.QuotProofs.SpecMono (Ψ_inner p a b))
    (hΨM1 : ∀ p a b, Env.QuotProofs.SpecMono (Ψ_tc p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hΓ₀_in : Env.le (sfMpzBoundLeCompiledEnv Ψ_inner) Γ₀_in)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_inner p a b xs m Q X)
    (hIp : Γbase.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTg : Γbase.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGt : Γbase.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGd : Γbase.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hEn : Γbase.Has "lk_ro_extract_nat_lit" lkRoExtractNatLitSpec)
    (hNu : Γbase.Has "lk_ro_nat_to_u64" lkRoNatToU64SafeSpec)
    (hSl : Γbase.Has "lk_ro_sized_bytes_len" lkRoSizedBytesLenSafeSpec)
    (hSc : Γbase.Has "lk_ro_sized_bytes_copy" lkRoSizedBytesCopySafeSpec)
    (hRec : Γbase.Has "lk_ro_recognize_wp_trigger" lkRoRecognizeWpTriggerSafeSpec)
    (hNe : Γbase.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hS3 : Γbase.Has "lk_sf_check_expr_std3" lkSfCheckExprStd3Mr128Spec)
    (hPi : Γbase.Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec)
    (hFp : Γbase.Has "lk_env_const_proof_fastpath"
      (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
        (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec))
    (hMal : Γbase.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γbase.Has "c0_mheap_free" c0MheapFreeSpec)
    (hInit : Γbase.Has "lk_tc_init" lkTcInitSpec)
    (hTd : Γbase.Has "lk_tc_destroy" lkTcDestroyExtCoreSpec)
    (hChk : Γbase.Has "lk_tc_check"
      (fun xs m Q _ => semL2 Γ₀_in "lk_tc_check" [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ =>
        False)))
    (hDeq : Γbase.Has "lk_tc_is_def_eq"
      (fun xs m Q _ => semL2 Γ₀_in "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ =>
        False)))
    (hCkM : Env.QuotProofs.SpecMono
      (fun xs m Q _ => semL2 Γ₀_in "lk_tc_check" [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ =>
        False)))
    (hDqM : Env.QuotProofs.SpecMono
      (fun xs m Q _ => semL2 Γ₀_in "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ =>
        False)))
    (hIsSc : Γbase.Has "lk_is_scalar" lkIsScalarSpec)
    (hInc : Γbase.Has "lk_inc" lkIncSpec) (hDec : Γbase.Has "lk_dec" lkDecExtCoreSpec)
    (hNat : Γbase.Has "lk_nat_from_u64" lkNatFromU64Spec)
    (hNil : Γbase.Has "lk_list_nil" lkSfListNilSpec)
    (hApp : Γbase.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hMc : Γbase.Has "lk_expr_mk_const" lkExprMkConstExtSpec)
    (hMkLit : Γbase.Has "lk_cpp0_mk_nat_lit_expr"
      (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec))
    (hMkRes : Γbase.Has "lk_cpp0_mk_res_ok_pair_expr"
      (lkCpp0MkResOkPairGenSpec
        (lkCpp0MkProdNatNatGenSpec (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)
          lkIncSpec lkDecExtCoreSpec lkExprMkAppExtSpec)
        lkIncSpec lkExprMkAppExtSpec))
    (hMkProd : Γbase.Has "lk_cpp0_mk_prod_nat_nat_expr"
      (lkCpp0MkProdNatNatGenSpec (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)
        lkIncSpec lkDecExtCoreSpec lkExprMkAppExtSpec))
    {rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
     nbTbl pins np rsl ev roH pm cw csH sbaH zbaH u64H : BitVec 64}
    {lkenv : LkEnv} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {shWords : List (BitVec 64)} {R_env rest : Bag} {rawBase rawOuter : AllocMap}
    {F_outer : Mem 64 → Prop}
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hCb0 : pCb ≠ 0#64)
    (hCb : ∀ xs m Q X,
      sfV2AccelCbEnv ro Ψ_inner Γbase "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m Q X →
      Ψ_tc pCb [i64, i64, i64, i64] [i64] xs m Q X)
    (hRoGnd : ∀ e0, mvM.resOkHead = some e0 → lkDataIsGround e0.data = true)
    (hPmGnd : ∀ e0, mvM.prodMkHead = some e0 → lkDataIsGround e0.data = true)
    (hJitExec : ∀ (H0 : LkHeapMap) (R0 : BitVec 64 → Nat) (ext0 : AllocMap) (F0 : Mem 64 → Prop)
        (pN0 iN0 sL0 : BitVec 64) (nP0 nI0 : Nat) (m1 : Mem 64) (Qj : Post [i32]),
      LkAlgHeapInvLe 0 H0 R0 → LkHeapMpzBoundWfOnReach H0 (rcSupp R0) →
      LkExtFramed ext0 (cell64 (blk + 296#64 + 64#64) 0#64 ⋆
        cell64 (blk + 296#64 + 72#64) 0#64 ⋆ F0) →
      LiveNatIn H0 pN0 nP0 → LiveNatIn H0 iN0 nI0 →
      HeapReach H0 (rcSupp R0) pN0 → HeapReach H0 (rcSupp R0) iN0 →
      (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆
        cell64 (blk + 296#64 + 64#64) 0#64 ⋆ cell64 (blk + 296#64 + 72#64) 0#64 ⋆ F0) m1 →
      (∀ (ok : BitVec 32) (rcN bufN : BitVec 64) (H1 : LkHeapMap) (ex1 : Bag) (m2 : Mem 64),
        LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
        let R1 := bagAdd ex1 (bagAdd (if rcN = 0#64 then bagEmpty else rcUnit rcN)
                    (bagAdd (if bufN = 0#64 then bagEmpty else rcUnit bufN) R0))
        LkAlgHeapInvLe 0 H1 R1 → LkHeapMpzBoundWfOnReach H1 (rcSupp R1) →
        (ok ≠ 0#32 → rcN ≠ 0#64 → bufN ≠ 0#64 →
          (∃ nR, LiveNatIn H1 rcN nR) ∧ (∃ nO, LiveNatIn H1 bufN nO)) →
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext0 ⋆
          cell64 (blk + 296#64 + 64#64) rcN ⋆ cell64 (blk + 296#64 + 72#64) bufN ⋆ F0) m2 →
        Qj (ok, ()) m2) →
      Ψ_inner pExec [i64, i64, i64, i64, i64, i64] [i32]
        (rt, pN0, iN0, sL0, blk + 296#64 + 64#64, blk + 296#64 + 72#64, ()) m1 Qj
        (fun _ _ _ _ => False))
    (hΨAd : ∀ {g as bs p xs m Q X},
      ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
       (g = "lk_sf_v2_ad_is_prop" ∧ p = pIP) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        g as bs xs m Q (fun _ _ _ _ => False) →
      Ψ_ad p as bs xs m Q X) :
    let run := v2AdMvPlugRunMem ro rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      pCb pExec nbTbl pins np rsl ev roH pm cw csH sbaH zbaH u64H lkenv pes mvM shWords R_env
    (∀ {R_ad : Bag} {e lp : BitVec 64} {eV : LkExpr} {lpsV : List LkName}
        {safety le errSlot : BitVec 32} {H : LkHeapMap} {ext : AllocMap} {ex : Bag}
        {td mvTc : LkDecodeTcStateData} {m : Mem 64} {Q : Post [i64]},
      LiveExprIn H e eV → HeapReach H (rcSupp (rcFull R_env R_ad)) e →
      LiveLpsIn H lp lpsV → HeapReach H (rcSupp R_env) lp →
      run R_ad rest rawBase rawOuter F_outer H ext ex td mvTc le errSlot m →
      (∀ (r : BitVec 64) (H' : LkHeapMap) (ext' : AllocMap) (ex' : Bag)
          (td' mvTc' : LkDecodeTcStateData) (errOut : BitVec 32) (m' : Mem 64),
        LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp R_env))
          (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
        (r ≠ 0#64 → ∃ rV : LkExpr, LiveExprIn H' r rV) →
        run (if r = 0#64 then R_ad else rcAdd1 R_ad r) rest rawBase rawOuter F_outer H' ext' ex'
          td' mvTc' le errOut m' → Q (r, ()) m') →
      Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, e, lp, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {R_ad : Bag} {se oe : BitVec 64} {seV : LkExpr} {safety le errSlot : BitVec 32}
        {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {td mvTc : LkDecodeTcStateData}
        {m : Mem 64} {Q : Post [i64]},
      LiveExprIn H se seV → HeapReach H (rcSupp (rcFull R_env R_ad)) se →
      (oe = 0#64 ∨ (∃ oeV : LkExpr, LiveExprIn H oe oeV) ∧
        HeapReach H (rcSupp (rcFull R_env R_ad)) oe) →
      run R_ad rest rawBase rawOuter F_outer H ext ex td mvTc le errSlot m →
      (∀ (r : BitVec 64) (H' : LkHeapMap) (ext' : AllocMap) (ex' : Bag)
          (td' mvTc' : LkDecodeTcStateData) (errOut : BitVec 32) (m' : Mem 64),
        LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp R_env))
          (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
        (r ≠ 0#64 → ∃ uV : LkLevel, LiveExprIn H' r (.sort uV)) →
        run (if r = 0#64 then R_ad else rcAdd1 R_ad r) rest rawBase rawOuter F_outer H' ext' ex'
          td' mvTc' le errOut m' → Q (r, ()) m') →
      Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, se, oe, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {R_ad : Bag} {ty : BitVec 64} {tyV : LkExpr} {safety le errSlot : BitVec 32}
        {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {td mvTc : LkDecodeTcStateData}
        {m : Mem 64} {Q : Post [i32]},
      LiveExprIn H ty tyV → HeapReach H (rcSupp (rcFull R_env R_ad)) ty →
      run R_ad rest rawBase rawOuter F_outer H ext ex td mvTc le errSlot m →
      (∀ (res : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ex' : Bag)
          (td' mvTc' : LkDecodeTcStateData) (errOut : BitVec 32) (m' : Mem 64),
        (res = 0#32 ∨ res = 1#32) →
        LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp R_env))
          (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
        run R_ad rest rawBase rawOuter F_outer H' ext' ex' td' mvTc' le errOut m' →
        Q (res, ()) m') →
      Ψ_ad pIP [i64, i64, i32, i64, i64] [i32]
        (ctxRaw, envRaw, safety, ty, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {R_ad : Bag} {t s : BitVec 64} {tV sV : LkExpr} {safety le errSlot : BitVec 32}
        {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {td mvTc : LkDecodeTcStateData}
        {m : Mem 64} {Q : Post [i32]},
      LiveExprIn H t tV → HeapReach H (rcSupp (rcFull R_env R_ad)) t →
      LiveExprIn H s sV → HeapReach H (rcSupp (rcFull R_env R_ad)) s →
      run R_ad rest rawBase rawOuter F_outer H ext ex td mvTc le errSlot m →
      (∀ (res : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ex' : Bag)
          (td' mvTc' : LkDecodeTcStateData) (errOut : BitVec 32) (m' : Mem 64),
        (res = 0#32 ∨ res = 1#32) →
        LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp R_env))
          (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
        run R_ad rest rawBase rawOuter F_outer H' ext' ex' td' mvTc' le errOut m' →
        Q (res, ()) m') →
      Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32]
        (ctxRaw, envRaw, safety, t, s, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False)) := by
  let hPlugOf := fun (le : BitVec 32)
      (hRawOrig : ∀ q c, rawBase q = some c → q = stRaw ∨ ∀ Hx mE,
        lkEnvLiveMemVerCov Hx R_env envRaw envVer lkenv mE → q ∈ mE) =>
    lkSfV2Ad4_budgetApi_Γ1b_v2Plug_live (M := 0) (rt := rt) (pool := 0#64) (envP := envRaw)
      (envVer := envVer) (stRaw := stRaw) (ctxRaw := ctxRaw) (hooks := blk + 400#64) (mrd := 64#64)
      (fuel := 128#64) (pAccelCb := pCb) (actx := blk + 608#64) (tcSt := blk)
      (hkCfg := blk + 216#64) (mvTrig := blk + 248#64) (mctx := blk + 296#64)
      (nbTrig := blk + 448#64) (nbCtx := blk + 504#64) (pins := pins) (np := np) (tbl := nbTbl)
      (singH := blk + 624#64) (rsl := rsl) (ev := ev) (roH := roH) (pm := pm) (cw := cw)
      (csH := csH) (sbaH := sbaH) (zbaH := zbaH) (u64H := u64H) (pExec := pExec) (le := le)
      (pad := 0#32) (lkenv := lkenv) (R_env := R_env) (pes := pes) (mvM := mvM) (shWords := shWords)
      (rest := rest) (rawBase := rawBase) (rawOuter := rawOuter) (F_outer := F_outer)
      api ro Ψ_inner Ψ_tc Ψ1b Γbase hxb hΨM hΨM1 hΨLe hΓ₀_in hΨNb hIp hTg hGt hGd hEn hNu hSl hSc
      hRec hNe hS3 hPi hFp hMal hFree hInit hTd hChk hDeq hCkM hDqM hIsSc hInc hDec hNat hNil hApp
      hMc hMkLit hMkRes hMkProd hB hCb0 hCb hRoGnd hPmGnd hJitExec hRawOrig
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R_ad e lp eV lpsV safety le errSlot H ext ex td mvTc m Q he hRe hlp hRlp hRun hCont
    have hOps48 : opsRaw + 48#64 ≠ 0#64 := hRun.2.2.2.2.1
    obtain ⟨H_ad, hRawOrig, hPre, hExL, hLpL, hExit⟩ := v2AdMvPlug_cacheWfBridge_holds hRun
    obtain ⟨he', hRe'⟩ := hExL e eV he hRe
    obtain ⟨hlp', hRlp'⟩ := hLpL lp lpsV hlp hRlp
    refine hΨAd (Or.inl ⟨rfl, rfl⟩) ?_
    exact (hPlugOf le hRawOrig).1 (by rwa [ite_eq_right hOps48]) he' hRe' hlp' hRlp'
      fun r errOut H' m' hStep hRes hm' => by
        rw [ite_eq_right hOps48] at hm'
        obtain ⟨H_real', ext', ex', td', mvTc', hLe, hExOut, hRun'⟩ :=
          hExit (some r) errOut H' m' hStep hm'
        exact hCont r H_real' ext' ex' td' mvTc' errOut m' hLe
          (fun hr => let ⟨rE, hrE⟩ := hRes hr; ⟨rE, hExOut r rE hrE⟩) hRun'
  · intro R_ad se oe seV safety le errSlot H ext ex td mvTc m Q hse hRse hoe hRun hCont
    have hOps48 : opsRaw + 48#64 ≠ 0#64 := hRun.2.2.2.2.1
    obtain ⟨H_ad, hRawOrig, hPre, hExL, _, hExit⟩ := v2AdMvPlug_cacheWfBridge_holds hRun
    obtain ⟨hse', hRse'⟩ := hExL se seV hse hRse
    have ⟨hoeObj, hoeReach⟩ :
        LkLiveObjAtH H_ad oe ∧ (oe = 0#64 ∨ RcReachMs R_env R_ad H_ad oe) := by
      rcases hoe with rfl | ⟨⟨oeV, hoeL⟩, hoeR⟩
      · exact ⟨Or.inl rfl, Or.inl rfl⟩
      · obtain ⟨hoeL', hoeR'⟩ := hExL oe oeV hoeL hoeR
        exact ⟨UnivTcDefEqDeltaWpBase.liveExprIn_liveObjAtH hoeL', Or.inr hoeR'⟩
    refine hΨAd (Or.inr (Or.inl ⟨rfl, rfl⟩)) ?_
    exact (hPlugOf le hRawOrig).2.1 (by rwa [ite_eq_right hOps48]) hse' hRse' hoeObj hoeReach
      fun r errOut H' m' hStep hRes hm' => by
        rw [ite_eq_right hOps48] at hm'
        obtain ⟨H_real', ext', ex', td', mvTc', hLe, hExOut, hRun'⟩ :=
          hExit (some r) errOut H' m' hStep hm'
        exact hCont r H_real' ext' ex' td' mvTc' errOut m' hLe
          (fun hr => let ⟨uE, huE⟩ := hRes hr; ⟨uE, hExOut r (.sort uE) huE⟩) hRun'
  · intro R_ad ty tyV safety le errSlot H ext ex td mvTc m Q hty hRty hRun hCont
    have hOps48 : opsRaw + 48#64 ≠ 0#64 := hRun.2.2.2.2.1
    obtain ⟨H_ad, hRawOrig, hPre, hExL, _, hExit⟩ := v2AdMvPlug_cacheWfBridge_holds hRun
    obtain ⟨hty', hRty'⟩ := hExL ty tyV hty hRty
    refine hΨAd (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) ?_
    exact (hPlugOf le hRawOrig).2.2.1 (by rwa [ite_eq_right hOps48]) hty' hRty'
      fun res errOut H' m' hres01 hStep hm' => by
        rw [ite_eq_right hOps48] at hm'
        obtain ⟨H_real', ext', ex', td', mvTc', hLe, _, hRun'⟩ :=
          hExit none errOut H' m' hStep hm'
        exact hCont res H_real' ext' ex' td' mvTc' errOut m' hres01 hLe hRun'
  · intro R_ad t s tV sV safety le errSlot H ext ex td mvTc m Q ht hRt hs hRs hRun hCont
    have hOps48 : opsRaw + 48#64 ≠ 0#64 := hRun.2.2.2.2.1
    obtain ⟨H_ad, hRawOrig, hPre, hExL, _, hExit⟩ := v2AdMvPlug_cacheWfBridge_holds hRun
    obtain ⟨ht', hRt'⟩ := hExL t tV ht hRt
    obtain ⟨hs', hRs'⟩ := hExL s sV hs hRs
    refine hΨAd (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) ?_
    exact (hPlugOf le hRawOrig).2.2.2 (by rwa [ite_eq_right hOps48]) ht' hRt' hs' hRs'
      fun res errOut H' m' hres01 hStep hm' => by
        rw [ite_eq_right hOps48] at hm'
        obtain ⟨H_real', ext', ex', td', mvTc', hLe, _, hRun'⟩ :=
          hExit none errOut H' m' hStep hm'
        exact hCont res H_real' ext' ex' td' mvTc' errOut m' hres01 hLe hRun'

/-! ## 4. Compile-Time `#eval`-Verified `0`-Hypothesis (`isForall = false`) Arch-Free Witness -/

/-- **Compile-Time `#eval`-Verified `0`-Hypothesis (`isForall = false` Raw & `Meta.whnf`)
Arch-Free Capstone Memory-Safety Witness (`0` ISA imports, `<= std3`, `0` open structures):**
jointly certifies with **ZERO hypotheses** (`isForall = false` raw & `Meta.whnf`):
1. **`86 / 86` (`100.0%`!) ZERO-EXTERN & ZERO-`hΓ1b` `v2SimpleIndL12ExternsOk_wired86_Γ1b`**
   directly over `Γ1b := foldFnEnv v2WitRo sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod v2WitRo)
   lkSfAccHookMod.fns`;
2. **`86 / 86` ZERO-`hΓ1b` `lk_sf_v2_ad_add_inductive_wired86_Γ1b_total_safe`** directly over
   `sfV2SimpleIndEnv` on `sfBudgetWitApi`;
3. **ZERO-`hΓ1b`, ZERO-`hCacheWfBridge` `v2PlainTc5SafeEx_of_budgetApi_Γ1b`** directly over `Γ1b`;
4. MR 184 `lk_sf_v2_cache_driver_plug_zero_hyp` (cache-exit bridge + `lk_tc_state_clear_caches`). -/
theorem lk_sf_v2_capstone_mem_safe_zero_hyp :
    (let Γ1b := foldFnEnv v2WitRo sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod v2WitRo)
       lkSfAccHookMod.fns
     let sem := sfBudgetWitSemL2 1024 sfBudgetWitM0PlainMaxB
     v2SimpleIndL12ExternsOk (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) sem Γ1b) ∧
     (sfV2SimpleIndEnv v2WitRo sfBotCodeSpec
       (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) sem Γ1b)).Has
       "lk_sf_v2_ad_add_inductive" (lkSfV2AdAddInductiveSpec 0x10000#64 0#64) ∧
     v2PlainTc5SafeEx (sem Γ1b) 0x10000#64 0#64) ∧
    v2Mr128CacheExitBridge 0x10000#64 0#64 := by
  have hnd := wit_lkSfRtLiveMod_nodup
  have hApi := sfBudgetWitApi (stepCost := 1024) (minFloor := 1024)
    (maxB := sfBudgetWitM0PlainMaxB) (by decide)
  have hB : 1024 + tcMemSafeDagConst 0 * (128 + 1) * 1024 ≤ sfBudgetWitM0PlainMaxB := by
    unfold tcMemSafeDagConst sfBudgetWitM0PlainMaxB; decide
  exact ⟨⟨v2SimpleIndL12ExternsOk_wired86_Γ1b hApi v2WitRo sfBotCodeSpec hnd hB,
          lk_sf_v2_ad_add_inductive_wired86_Γ1b_total_safe hApi v2WitRo sfBotCodeSpec sfBotCodeSpec
            0x10000#64 0#64 hnd hB,
          v2PlainTc5SafeEx_of_budgetApi_Γ1b hApi v2WitRo sfBotCodeSpec 0x10000#64 0#64 hB⟩,
         v2Mr128CacheExitBridge_holds 0x10000#64 0#64⟩

end

-- Compile-time zero-hypothesis (`isForall = false` raw & `Meta.whnf`) guard!
#eval show Lean.Meta.MetaM Unit from do
  let env ← Lean.getEnv
  let nm := ``lk_sf_v2_capstone_mem_safe_zero_hyp
  let some info := env.find? nm | throwError "missing headline theorem {nm}"
  if info.type.isForall then
    throwError "headline theorem {nm} must have 0 hypotheses (raw isForall = false)"
  let wh ← Lean.Meta.whnf info.type
  if wh.isForall then
    throwError "headline theorem {nm} must have 0 hypotheses (whnf isForall = false)"
  Lean.logInfo "UnivV2CapstoneMemSafe OK: 0-hyp (raw & whnf isForall = false) verified!"

#assert_std3 v2SimpleIndL12ExternsOk_wired86
#assert_std3 lk_sf_v2_ad_add_inductive_wired86_total_safe
#assert_std3 v2PlainTc5SafeEx_of_budgetApi_Γ1b
#assert_std3 v2SimpleIndL12ExternsOk_wired86_Γ1b
#assert_std3 lk_sf_v2_ad_add_inductive_wired86_Γ1b_total_safe
#assert_std3 v2IndDispatch_of_wired86_Γ1b
#assert_std3 v2AdPlain_4adapters_Γ1b_uncond
#assert_std3 v2AdMvPlug_4adapters_Γ1b_uncond
#assert_std3 lk_sf_v2_capstone_mem_safe_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneMemSafe
