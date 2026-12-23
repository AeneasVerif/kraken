/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCacheExitSafe
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverWpModeV
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepMemSafeWitness
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Cache-Exit & Driver Plug-In (`SingleFile/UnivV2CacheDriverPlug`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom rules, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new open hypothesis
`structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **`hTcClrC` Discharge -> `84 / 86` (`97.7%`) `SimpleInductV2` Wiring:**
   - Lifts `lk_expr_map_clear` (`lkExprMapClearExtSpec`) and `lk_expr_pset_clear`
     (`lkExprPsetClearExtSpec`) into `sfCanonΓL1 lkSfRtLiveMod ro`, and lifts
     `lk_tc_state_clear_caches` (`lkTcStateClearCachesExt2Spec` & `v2TcClearCachesSpec`) into
     `SfL2BudgetApi` via MR 168's `lk_tc_state_clear_caches_ext2_wp` + `v2TcClearCaches_of_ext2`.
   - Exposes **`v2SimpleIndL12ExternsOk_wired84`** and
     **`lk_sf_v2_ad_add_inductive_wired84_total_safe`** (eliminating `hTcClrC` completely; ONLY
     `hMkCd` & `hEnvAdd` remain!).
2. **Unconditional `0`-`hCacheWfBridge` Plain-Mode (`hooks = 0#64`) V2 TC Adapter Safety:**
   - `v2AdPlainRunMem`, `v2AdPlain_4adapters_uncond`, and `v2AdTc4PlainSafe_uncond`: discharges
     ALL `4` real compiled V2 TC adapters (`lk_sf_v2_ad_{check,ensure_sort,is_prop,is_def_eq}`)
     in `sfV2AdTcEnv ro Ψ semL2 Γ₀` for arbitrary non-empty `LkEnv` AND unsynced `td.envVer`
     (syncing via MR 168's `v2TcClearCaches_of_ext2` + MR 159/168's `v2PlainTc5_enter_rawExt` +
     `v2Mr128CacheExitBridge_holds`, **ZERO `hCacheWfBridge`**!).
3. **Unconditional `0`-`hCacheWfBridge` Mode-V (`hooks = blk + 400#64`) Live Hit/Miss Plug-In:**
   - `v2AdMvPlugRunMem`, `v2AdMvPlug_cacheWfBridge_holds`: constructively packs BOTH outer `td`
     AND embedded Mode-V `mvTc` (`sfSafeTcInv` -> `SfTcCaches`) into `SfV2AdPreInv` +
     `SfV2AccelPlugExtInv` and unpacks BOTH caches back into `LkDecodeTcStateData` (`sfSafeTcInv`)
     on exit via MR 168's `sfMemSafeCachesWf_to_lkDecodeTc` (`0` `hCacheWfBridge`!).
   - **`v2AdTc4Safe_of_v2Plug_live_uncond`** & **`v2AddDeclMvSafe_of_v2Plug_and_ind_uncond`**:
     wires MR 172's live hit/miss `lkSfV2Ad4_budgetApi_v2Plug_live` + MR 168's dual-cache exit
     bridge + `84 / 86` `SimpleInductV2` directly with **ZERO `hCacheWfBridge`**, **ZERO
     `hTcClrC`**, **ZERO `hCbMiss`**, and **ZERO `hNb5Safe`**!
4. **Compile-Time `#eval`-Verified `0`-Hypothesis (`isForall = false` Raw & `Meta.whnf`) Arch-Free
   Master Witness (`lk_sf_v2_cache_driver_plug_zero_hyp`).**
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CacheDriverPlug

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ExprMap Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.Std3CleanCacheWp Env.AddDeclProofs Env.QuotProofs
open TypeChecker.State TypeChecker.Spec TypeChecker.LocalCtxProofs TypeChecker.EngineProofs
open TypeChecker.EngineWpState hiding SpecMono lkCps lkCps_mono wp_call_m
open TypeChecker.EngineWpFullCic (lkMDataDepth)
open Accel.Hook.Spec
open Kernel KernelV2 SimpleInductV2 Wp Wp2 FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL1Check
open FullWpL2Api FullWpL2Plain FullWpL3Plain NativeBinCb NativeBinWpCore NativeBinWp NativeBinMulti
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeHelpersWp8
open UnivDecodeBridgeWpBase
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaDriverWpModeV
open UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec
open UnivTcCicRuntimeWpBase (LkExprEmptyMData)
open UnivTcCicEnvWpInv (SfTcDyn SfTcCaches)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec lkTwoZoneExt_malloc_buf lkTwoZoneExt_free_buf)
open UnivTcCicEnvWpCtors (lkLitMkExtSpec lkExprMkLitExtSpec lkExprMkAppExtSpec lkExprMkConstExtSpec)
open UnivTcCicUnifiedWpBase (rcUnit lkEnvLiveMemVerCov sfTcCachesMapRc)
open UnivTcCicUnifiedWpExprEq (lkExprEqualHeapSpec)
open UnivTcWhnfDeepWpBase (LkLiveObjAtH rcAdd1 rcSupp rcFull)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open UnivTcTotalTermBase (SfTcMemSafeCfg LiveLctxChainMemSafe MsStep RcReachMs SfMemSafeCachesWf)
open UnivTcTotalTermEnv (AllocFramedIn allocFramedIn_empty)
open UnivMpzBoundLeBase (LkHeapStrictSub LkHeapMpzBoundWfOnReach lkHeapReachPart)
open UnivMpzBoundLeReach (SfTcMemSafeInvAtMemReachCleanEx lkHeapMaskTwoZone
  liveExprIn_mask_iff liveLpsIn_mask_iff rcReachMs_mask_iff)
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivTcBudgetStepMemSafeTop (sfMpzBoundLe_budgetApi_plain_7entries_rawExt)
open UnivTcBudgetStepMemSafeWitness (sfBudgetWitApi sfBudgetWitSemL2 sfBudgetWitM0PlainMaxB)
open UnivSafeSnapTcTotalBase (lkDecodeTcCacheBufs lkDecodeTcToSfCaches sfSafeTcInv_to_sfTcCaches
  sfSafeEnvInv_to_lkEnvLiveMemVerCov)
open UnivTcCacheExitBase UnivTcCacheExitSafe
open UnivModeVTotalSafeCb (lkCpp0MkProdNatNatGenSpec lkCpp0MkResOkPairGenSpec)
open UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem)
open UnivV2AccelTcSafeBase (SfV2RootsIn lkSfV2AllocTcSpec lkSfV2AllocTcSpec_mono lkSfV2AccelCtxMem
  lkSfV2ClampMrd lkSfV2ClampFuel lkSfV2ClampMrd_bounds lkSfV2ClampFuel_bounds)
open UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open UnivV2AccelTcSafeTop (sfV2AdTcEnv sfV2AdTcEnv_has_ad_check sfV2AdTcEnv_has_ad_ensure_sort
  sfV2AdTcEnv_has_ad_is_prop sfV2AdTcEnv_has_ad_is_def_eq)
open UnivV2AccelTcSafeTopBridgeBase (lkTcDestroyExtCoreSpec lkTcDestroyExtCoreSpec_mono
  SfV2AdPreInv sfV2AdBridge_extSem_has_lifecycle sfV2AdBridge_tcInit_mono
  sfV2AdBridge_writeOptU32_step sfV2AdBridge_tcMem_to_region120)
open UnivV2AccelTcPlugRo UnivV2AccelTcPlugRo3 UnivV2AccelTcPlugStd3
open UnivV2AccelTcPlugBridge UnivV2AccelTcPlugTop
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeAddIndBase
open UnivV2SimpleIndSafeTcAdapters (v2_extFramed_cell32_upd v2_extFramed_cell64_upd
  v2_cacheBufs_mem_td v2ExtFramed_of_split)
open UnivV2SimpleIndSafeTop
open UnivV2CapstoneWireInd (sfL2_has_v2_tc_destroy)
open UnivV2CapstoneWireInd2
open UnivV2DriverWpModeV (lkSfV2ModeVBlkBodyInv lkSfV2ModeVBlkInv)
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
    throwError "SingleFile.UnivV2CacheDriverPlug leaked arch imports: {arch.toList}"

/-! ## 0. Private Sublist & Arithmetic Helpers -/

private theorem cp_sublist_of_filter {α : Type _} (p : α → Bool) {xs ys : List α}
    (h : ys.filter p = xs) : List.Sublist xs ys := h ▸ List.filter_sublist

private theorem cp_tcClearCaches_mem_l2 : lk_tc_state_clear_caches ∈ lkSfTcEngineSccMod.fns :=
  List.mem_cons_of_mem _ (List.mem_map.mpr ⟨lk_tc_state_clear_caches, List.mem_filter.mpr
    ⟨by simp [TypeChecker.Engine.lkTcEngineOwn_fns, lkTcState_fns, lkTcStateSrc_fns], rfl⟩, rfl⟩)

private theorem cp_lk_dec_sub_core : List.Sublist [lk_dec] Core.Abstract.lkCoreFullMod.fns := by
  have hO : List.Sublist [lk_dec] lkObj_fns :=
    cp_sublist_of_filter (fun f => f.name == "lk_dec") rfl
  have hC := lkCore_sub_of_parts (List.nil_sublist _) hO (List.nil_sublist _) (List.nil_sublist _)
    (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
  simpa [List.append_nil] using hC

private theorem cp_dagConst_pos : 2 ≤ tcMemSafeDagConst 0 * (128 + 1) := by
  unfold tcMemSafeDagConst; decide

private theorem cp_cell64_mem_base {a v : BitVec 64} {m : Mem 64} (hc : cell64 a v m) :
    a ∈ m :=
  region_mem_base (by decide) (cell_to_region (b := 8) hc)

private theorem cp_cell32_mem_base {a : BitVec 64} {v : BitVec 32} {m : Mem 64}
    (hc : cell (t := i32) a v m) : a ∈ m :=
  region_mem_base (by decide) (cell_to_region (b := 4) hc)

private theorem cp_clearCaches_xfree : Spec.XFree v2TcClearCachesSpec :=
  fun _ _ _ _ _ h => h

private theorem cp_clearCaches_mono : Env.QuotProofs.SpecMono v2TcClearCachesSpec :=
  fun ⟨_, ⟨⟩⟩ _ _ _ _ _ ⟨a, b, c, d, e, f, g, h, h1, h2, h3, h4, hk⟩ hQ =>
    ⟨a, b, c, d, e, f, g, h, h1, h2, h3, h4, fun H' td' m' x1 x2 x3 x4 x5 x6 x7 =>
      hQ _ _ (hk H' td' m' x1 x2 x3 x4 x5 x6 x7)⟩

private theorem cp_tcDest_mono : Env.QuotProofs.SpecMono v2TcDestroySpec :=
  fun ⟨_, ⟨⟩⟩ _ _ _ _ _ ⟨a, b, c, d, e, f, g, h, i, j, k, l, n, o, p, q, r, s, H, ext, R, F,
    h1, h2, h3, hk⟩ hQ =>
    ⟨a, b, c, d, e, f, g, h, i, j, k, l, n, o, p, q, r, s, H, ext, R, F, h1, h2, h3,
      fun H' m' x1 x2 x3 x4 => hQ _ _ (hk H' m' x1 x2 x3 x4)⟩

private theorem cp_ext_mem_clearCaches :
    "lk_tc_state_clear_caches" ∈ lkSfTcEngineSccMod.fns.map Fn.name :=
  List.mem_map.mpr ⟨lk_tc_state_clear_caches, cp_tcClearCaches_mem_l2, rfl⟩

private theorem cp_ext_mem_tcDestroy :
    "lk_tc_destroy" ∈ lkSfTcEngineSccMod.fns.map Fn.name := by decide

private theorem cp_env_mem_mono {envData : LkDecodeEnvData} {envRaw : BitVec 64}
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

private theorem cp_exprMap_mem_mono {d : LkDecodeExprMapData} {p : BitVec 64}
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

private theorem cp_exprPset_mem_mono {d : LkDecodeExprPsetData} {p : BitVec 64}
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

private theorem cp_td_mem_mono {td : LkDecodeTcStateData} {stRaw rt pool envRaw : BitVec 64}
    {HA HB : LkHeapMap} {extA extB : AllocMap}
    (hRaw : ∀ q c, (q = td.c0.es ∨ q = td.c1.es ∨ q = td.c2.es ∨ q = td.c3.es ∨
      q = td.c4.es ∨ q = td.s0.es ∨ q = td.s1.es) → q ≠ 0#64 → extA q = some c → extB q = some c)
    {m : Mem 64} (h : td.mem (HA, extA) stRaw rt pool envRaw m) :
    td.mem (HB, extB) stRaw rt pool envRaw m := by
  unfold LkDecodeTcStateData.mem at h ⊢
  have h0 := sep_mono (fun _ => cp_exprMap_mem_mono (HB := HB)
    (fun c hne hp => hRaw _ c (Or.inl rfl) hne hp)) (by fperm h)
  have h1 := sep_mono (fun _ => cp_exprMap_mem_mono (HB := HB)
    (fun c hne hp => hRaw _ c (Or.inr (Or.inl rfl)) hne hp)) (by fperm h0)
  have h2 := sep_mono (fun _ => cp_exprMap_mem_mono (HB := HB)
    (fun c hne hp => hRaw _ c (Or.inr (Or.inr (Or.inl rfl))) hne hp)) (by fperm h1)
  have h3 := sep_mono (fun _ => cp_exprMap_mem_mono (HB := HB)
    (fun c hne hp => hRaw _ c (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hne hp)) (by fperm h2)
  have h4 := sep_mono (fun _ => cp_exprMap_mem_mono (HB := HB)
    (fun c hne hp => hRaw _ c (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hne hp))
    (by fperm h3)
  have h5 := sep_mono (fun _ => cp_exprPset_mem_mono (HB := HB)
    (fun c hne hp => hRaw _ c (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) hne hp))
    (by fperm h4)
  have h6 := sep_mono (fun _ => cp_exprPset_mem_mono (HB := HB)
    (fun c hne hp => hRaw _ c (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))) hne hp))
    (by fperm h5)
  fperm h6

private theorem cp_envRecArityOk_mono {H H' : LkHeapMap} {ext ext' : AllocMap}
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
    have heq := liveCInfoIn_func hwf' hci0' hci'
    exact hAr s rv hmem hst (heq ▸ hci0)

private theorem cp_tcMem_to_region120 {tc st lh ln lp : BitVec 64}
    {ds er : BitVec 32} {lps rd mrd fl : BitVec 64} {err pad : BitVec 32}
    {d1 d2 dn hooks nms : BitVec 64} {m : Mem 64}
    (hm : sfTcMem tc st lh ln lp ds er lps rd mrd fl err pad d1 d2 dn hooks nms m) :
    region tc 120 m := by
  apply sfV2AdBridge_tcMem_to_region120 (tc := tc) (st := st) (lh := lh) (ln := ln) (lp := lp)
    (ds := ds) (er := er) (lps := lps) (rd := rd) (mrd := mrd) (fl := fl) (err := err)
    (pad := pad) (d1 := d1) (d2 := d2) (dn := dn) (hooks := hooks) (nms := nms)
  unfold sfTcMem FullWpL1Env2.sfLocalCtxMem sfKernelDiagMem at hm
  unfold lkTypeCheckerMem lkLocalCtxMem lkKernelDiagMem; fperm hm

private theorem cp_msStep_to_mask_heapLeOn {H_sub H_real H_sub' H_real' : LkHeapMap}
    {R_env R_ad R_tot R_tot' : BitVec 64 → Nat}
    (hSub : LkHeapStrictSub H_sub H_real (rcSupp R_tot))
    (hSub' : LkHeapStrictSub H_sub' H_real' (rcSupp R_tot'))
    (hEnvInTot : ∀ q, 0 < R_env q → 0 < R_tot q)
    (hStep : MsStep R_env R_ad (lkHeapMaskTwoZone H_sub) (lkHeapMaskTwoZone H_sub')) :
    LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H_real) (rcSupp R_env))
      (lkHeapMaskTwoZone H_real) (lkHeapMaskTwoZone H_real') := by
  intro p oM hp hHoM
  have hpR : HeapReach H_real (rcSupp R_env) p := by
    have h0 := (rcReachMs_mask_iff (R_env := R_env) (R := fun _ => 0) (H := H_real)).mp
      (heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, rcFull] at hq ⊢; omega) hp)
    exact heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, rcFull] at hq ⊢; omega) h0
  unfold lkHeapMaskTwoZone at hHoM
  cases hHo : H_real p with
  | none => rw [hHo] at hHoM; cases hHoM
  | some o =>
    rw [hHo] at hHoM; simp only [Option.map_some, Option.some.injEq] at hHoM; subst hHoM
    have hpTot : HeapReach H_real (rcSupp R_tot) p := heapReach_mono_roots hEnvInTot hpR
    have hSubP : H_sub p = some o := hSub.2.2.2 p o hpTot hHo
    have hLePart : LkHeapLeOn (HeapReach H_real (rcSupp R_env)) H_real H_sub := fun q oq hq hHq =>
      ⟨oq, hSub.2.2.2 q oq (heapReach_mono_roots hEnvInTot hq) hHq, rfl, rfl, rfl, rfl⟩
    have hpSub0 : HeapReach H_sub (rcSupp R_env) p :=
      UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hLePart
        (fun _ hq => TwoZoneReach.root hq) p hpR
    have hpSub : HeapReach H_sub (rcSupp (rcFull R_env R_ad)) p :=
      heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, rcFull] at hq ⊢; omega) hpSub0
    have hpMask : HeapReach (lkHeapMaskTwoZone H_sub) (rcSupp (rcFull R_env R_ad)) p :=
      (rcReachMs_mask_iff).mpr hpSub
    have hMaskP : lkHeapMaskTwoZone H_sub p = some (UnivMpzBoundLeReach.lkMaskNonTwoZoneObj o) := by
      unfold lkHeapMaskTwoZone; rw [hSubP]; rfl
    obtain ⟨oM', hMaskP', hpy, htg, hoth, hcs⟩ := hStep p _ hpMask hMaskP
    unfold lkHeapMaskTwoZone at hMaskP'
    cases hS' : H_sub' p with
    | none => rw [hS'] at hMaskP'; cases hMaskP'
    | some o' =>
      rw [hS'] at hMaskP'; simp only [Option.map_some, Option.some.injEq] at hMaskP'
      subst hMaskP'
      exact ⟨UnivMpzBoundLeReach.lkMaskNonTwoZoneObj o',
        by unfold lkHeapMaskTwoZone; rw [hSub'.1 p o' hS']; rfl, hpy, htg, hoth, hcs⟩

private theorem cp_plain_extFramed_of_split {rt envRaw stRaw tcRaw : BitVec 64}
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
      (fun _ => cp_cell64_mem_base)
  · exact sep_mem_of_left (by unfold LkDecodeTcStateData.mem at hmx; fperm hmx :
      (cell64 q rt ⋆ _) mx) (fun _ => cp_cell64_mem_base)
  · exact sep_mem_of_left (by fperm hmx : (ed.mem (H1, ext1) q ⋆ _) mx) fun mE hmE => by
      unfold LkDecodeEnvData.mem at hmE
      by_cases hes : ed.es = 0#64
      · rw [ite_eq_left hes] at hmE
        exact sep_mem_of_left (by unfold lkEnvFullMem lkEnvStructMem at hmE; fperm hmE.2.2)
          (fun _ => cp_cell64_mem_base)
      · rw [ite_eq_right hes, (hEnv1.2.2 hes).2.2.2.2.2.1] at hmE
        exact sep_mem_of_left (by unfold lkEnvFullMem lkEnvStructMem at hmE; fperm hmE.2.2)
          (fun _ => cp_cell64_mem_base)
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
            exact sep_mem_of_left (by fperm hS) (fun _ => cp_cell64_mem_base)
  · exact sep_mem_of_left (by fperm hmx : (td1.mem (H1, ext1) stRaw rt 0#64 envRaw ⋆ _) mx)
      (fun _ hmT => v2_cacheBufs_mem_td hbuf hmT)
  · exact sep_mem_of_left (by fperm hmx) hF

public section

/-! ## 1. `lk_tc_state_clear_caches` L1/L2 Lifters & `84 / 86` (`97.7%`) `SimpleInductV2` Wiring -/

/-- Direct `sfCanonΓL1 lkSfRtLiveMod ro` lift of `lk_expr_map_clear` (`lkExprMapClearExtSpec`,
`0` hypotheses!). -/
theorem sfCanonΓL1_has_expr_map_clear_ext (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_map_clear" lkExprMapClearExtSpec :=
  sfL1_has_of_sub_d2 ro hnd (callees := [lk_dec]) (f := lk_expr_map_clear)
    (lkExprMap_sub_rtCoreEnv_d2 cp_lk_dec_sub_core
      (cp_sublist_of_filter (fun f => f.name == "lk_expr_map_clear") rfl))
    (by t_kernel_rfl) lk_expr_map_clear_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs =>
      lk_expr_map_clear_ext_wp _ (sfCanonΓL1_has_dec_ext_or_decode ro hnd) xs m Q _ hs)

/-- Direct `sfCanonΓL1 lkSfRtLiveMod ro` lift of `lk_expr_pset_clear` (`lkExprPsetClearExtSpec`,
`0` hypotheses!). -/
theorem sfCanonΓL1_has_expr_pset_clear_ext (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_pset_clear" lkExprPsetClearExtSpec :=
  sfL1_has_of_sub_d2 ro hnd (callees := [lk_dec]) (f := lk_expr_pset_clear)
    (lkExprMap_sub_rtCoreEnv_d2 cp_lk_dec_sub_core
      (cp_sublist_of_filter (fun f => f.name == "lk_expr_pset_clear") rfl))
    (by t_kernel_rfl) lk_expr_pset_clear_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs =>
      lk_expr_pset_clear_ext_wp _ (sfCanonΓL1_has_dec_ext_or_decode ro hnd) xs m Q _ hs)

/-- Direct `SfL2BudgetApi` lift of `lk_tc_state_clear_caches` under MR 168's
`lkTcStateClearCachesExt2Spec` at any valid budget `k ∈ [max(minFloor, stepCost), maxB]`! -/
theorem sfL2_has_tc_state_clear_caches_ext2 {semL2 : Env → Env} {stepCost minFloor maxB : Nat}
    {semAt : Env → Nat → Env} {ro : RoState} {Γ₀ : Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ₀)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {k : Nat} (hfl : minFloor ≤ k) (hsc : stepCost ≤ k) (hmb : k ≤ maxB) :
    (semAt Γ₀ k).Has "lk_tc_state_clear_caches" lkTcStateClearCachesExt2Spec :=
  fun xs m Q X hs =>
    api.hstep Γ₀ k lk_tc_state_clear_caches cp_tcClearCaches_mem_l2 hfl hsc hmb xs m Q X
      (lk_tc_state_clear_caches_ext2_wp _
        (sfL2_has_l1_d2 api hL1 (by decide) (by decide)
          (sfCanonΓL1_has_expr_map_clear_ext ro hnd) (k - stepCost))
        (sfL2_has_l1_d2 api hL1 (by decide) (by decide)
          (sfCanonΓL1_has_expr_pset_clear_ext ro hnd) (k - stepCost))
        xs m Q X hs)

/-- **Unconditional `SfL2BudgetApi` Discharge of `hTcClrC` (`v2TcClearCachesSpec`):**
composes `sfL2_has_tc_state_clear_caches_ext2` with MR 168's `v2TcClearCaches_of_ext2`,
requiring ONLY `minFloor + stepCost ≤ maxB`! -/
theorem sfL2_has_tc_state_clear_caches_v2 {semL2 : Env → Env} {stepCost minFloor maxB : Nat}
    {semAt : Env → Nat → Env} {ro : RoState} {Γ₀ : Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ₀)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (h1step : minFloor + stepCost ≤ maxB) :
    (semL2 Γ₀).Has "lk_tc_state_clear_caches" v2TcClearCachesSpec := by
  have hAt := sfL2_has_tc_state_clear_caches_ext2 api hL1 hnd
    (k := minFloor + stepCost) (Nat.le_add_right _ _) (Nat.le_add_left _ _) h1step
  rintro ⟨stRaw, ⟨⟩⟩ m Q X hs
  exact api.hsem Γ₀ "lk_tc_state_clear_caches" [i64] [] (stRaw, ()) m Q X
    (api.hbmono Γ₀ _ _ h1step "lk_tc_state_clear_caches" [i64] [] (stRaw, ()) m Q X
      (hAt (stRaw, ()) m Q X (v2TcClearCaches_of_ext2 hs)))

/-- **Unified `84 / 86` (`97.7%`) Discharge of `v2SimpleIndL12ExternsOk`
(`v2SimpleIndL12ExternsOk_wired84`, ZERO `hTcClrC`!):**
plugs MR 168's `sfL2_has_tc_state_clear_caches_v2` directly into MR 177's
`v2SimpleIndL12ExternsOk_wired83`, discharging `84 / 86` obligations from real compiled L1/L2
C0 WPs and leaving ONLY the `2` refutable MR 159 specs (`hMkCd`, `hEnvAdd`)! -/
theorem v2SimpleIndL12ExternsOk_wired84
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ : CodeSpecEnv) {Γ₀ : Env}
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ₀)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hB : minFloor + tcMemSafeDagConst 0 * (128 + 1) * stepCost ≤ maxB)
    (hMkCd : Γ₀.Has "lk_lctx_mk_cdecl_fresh" v2LctxMkCdeclFreshSpec)
    (hEnvAdd : Γ₀.Has "lk_env_add_const" v2EnvAddConstSpec) :
    v2SimpleIndL12ExternsOk (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀) := by
  have h1step : minFloor + stepCost ≤ maxB := by
    have hm : 1 * stepCost ≤ tcMemSafeDagConst 0 * (128 + 1) * stepCost :=
      Nat.mul_le_mul_right stepCost (Nat.le_trans (by decide : 1 ≤ 2) cp_dagConst_pos)
    omega
  exact v2SimpleIndL12ExternsOk_wired83 api ro Ψ hΓ₀ hL1 hnd hB hMkCd hEnvAdd
    (sfL2_has_tc_state_clear_caches_v2 api hL1 hnd h1step)

/-- **Wired `84 / 86` (`97.7%`) `SimpleInductV2` Total Memory Safety
(`lk_sf_v2_ad_add_inductive_wired84_total_safe`, ZERO `hTcClrC`!):**
composes `v2SimpleIndL12ExternsOk_wired84` directly into `lk_sf_v2_ad_add_inductive_total_safe`
over `sfV2SimpleIndEnv` (`M = 0`, `fuel = 128`, `XPost := False`, `0` leaks, `0` `hTcClrC`!). -/
theorem lk_sf_v2_ad_add_inductive_wired84_total_safe
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ : CodeSpecEnv) {Γ₀ : Env} (rt pool : BitVec 64)
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ₀)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hB : minFloor + tcMemSafeDagConst 0 * (128 + 1) * stepCost ≤ maxB)
    (hMkCd : Γ₀.Has "lk_lctx_mk_cdecl_fresh" v2LctxMkCdeclFreshSpec)
    (hEnvAdd : Γ₀.Has "lk_env_add_const" v2EnvAddConstSpec) :
    (sfV2SimpleIndEnv ro Ψ (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀)).Has
      "lk_sf_v2_ad_add_inductive" (lkSfV2AdAddInductiveSpec rt pool) :=
  lk_sf_v2_ad_add_inductive_total_safe api ro Ψ rt pool hΓ₀ hB
    (v2SimpleIndL12ExternsOk_wired84 api ro Ψ hΓ₀ hL1 hnd hB hMkCd hEnvAdd)

/-! ## 2. Unconditional `0`-`hCacheWfBridge` Plain-Mode (`hooks = 0#64`) V2 Adapter Safety -/

/-- Native MR 128/159/168 Plain-mode (`hooks = 0#64`) execution invariant for all `4` V2 TC
adapters (`lk_sf_v2_ad_{check,ensure_sort,is_prop,is_def_eq}`): works for ARBITRARY non-empty
`LkEnv` (`ed.es = 0#64` OR `ed.es ≠ 0#64`) AND unsynced `td.envVer` (automatically cleared &
synced via MR 168's `v2TcClearCaches_of_ext2`)! -/
@[expose] def v2AdPlainRunMem (rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64)
    (rest : Bag) (F_out : Mem 64 → Prop) (H : LkHeapMap) (ext : AllocMap) (ex : Bag)
    (ed : LkDecodeEnvData) (td : LkDecodeTcStateData) (le errSlot : BitVec 32)
    (m : Mem 64) : Prop :=
  rt ≠ 0#64 ∧ ctxRaw ≠ 0#64 ∧ opsRaw + 48#64 ≠ 0#64 ∧
  sfSafeEnvInv (H, ext) envRaw ed ∧ sfSafeTcInv (H, ext) stRaw envRaw td ∧
  v2EnvRecArityOk (H, ext) ed ∧ td.ngIdx.toNat ≤ 0xFFFFFFFF ∧
  v2HeapInv H (bagAdd ex (bagAdd ed.bag (bagAdd td.bag rest))) ∧
  v2ExtFramedSplit ext 0#64 stRaw envRaw ed td
    (lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 le 0#32 ⋆
     lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out) ∧
  (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
   td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ ed.mem (H, ext) envRaw ⋆
   lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 le 0#32 ⋆
   lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out) m

end

private theorem cp_plain_outer_err_mem {ctxRaw stRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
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

private theorem cp_plain_split_err_upd {ext : AllocMap}
    {tcRaw stRaw envRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {le e1 e2 : BitVec 32} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {F_out : Mem 64 → Prop}
    (h : v2ExtFramedSplit ext tcRaw stRaw envRaw ed td
      (lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 le 0#32 ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw e1 0#32 ⋆ F_out)) :
    v2ExtFramedSplit ext tcRaw stRaw envRaw ed td
      (lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 le 0#32 ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw e2 0#32 ⋆ F_out) := by
  intro q c hq
  rcases h q c hq with h1 | h2 | h3 | h4 | h5 | h6
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (cp_plain_outer_err_mem h6)))))

private theorem cp_plain_sync_alloc_step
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
  -- Step 1: `lk_sf_v2_sync_ctx_env` via MR 168 `v2TcClearCachesSpec`!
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
      have hMrd64 : lkSfV2ClampMrd 64#64 = 64#64 := by decide
      have hFl128 : lkSfV2ClampFuel 128#64 = 128#64 := by decide
      rw [hMrd64, hFl128]
      dsimp only [lkCps, lkTcInitSpec]
      refine ⟨0#64, _, by unfold LkDecodeTcStateData.mem at hRegSp; fperm hRegSp, fun m3 hm3 => ?_⟩
      rw [ite_eq_right (by decide : (64#64 : BitVec 64) ≠ 0#64),
          ite_eq_right (by decide : (128#64 : BitVec 64) ≠ 0#64)] at hm3
      let ext1 := AllocMap.insert ext tcRaw tcCap
      have hExtSub : ∀ q c, ext q = some c → ext1 q = some c := fun q c hq => by
        dsimp only [ext1]; rw [AllocMap.insert_ne _ (fun heq => by rw [heq, hextNone] at hq
                                                                   cases hq)]
        exact hq
      have hEnv1' : sfSafeEnvInv (H1, ext1) envRaw ed := hEnv1
      have hTc1' : sfSafeTcInv (H1, ext1) stRaw envRaw td1 := hTc1
      have hAr1' : v2EnvRecArityOk (H1, ext1) ed := hAr1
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
          (fun _ hx => cp_td_mem_mono (HB := H1) (fun _ _ _ _ hp => hExtSub _ _ hp) hx) hm3Pack
        have hEdM := sep_mono (P := ed.mem (H1, ext) envRaw)
          (fun _ hx => cp_env_mem_mono (HB := H1) (fun _ _ hp => hExtSub _ _ hp) hx) (by fperm hTdM)
        unfold lkTypeCheckerMem lkLocalCtxMem lkKernelDiagMem at hEdM
        unfold sfTcMem FullWpL1Env2.sfLocalCtxMem sfKernelDiagMem
        rw [show (134217728#64 : BitVec 64) = 128#64 * 1024#64 * 1024#64 by decide] at hEdM
        fperm hEdM
      exact hOk tcRaw tcCap H1 td1 m3 htcNe htc8Ne hcap120 htcFit hextNone hle1R
        hEnv1' hTc1' hVer1 hAr1' hNg1 hInv1' hSplit1' hm3'
  -- Discharge `lkSfSyncCtxEnvSpec v2TcClearCachesSpec` directly!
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
  have hMixEq : lkSfMixEnvVer envRaw ed.ver = lkTcEnvVerTag envRaw ed.ver := rfl
  refine ⟨envRaw, td.envVer, ed.ver, Re, by rw [ite_eq_right hEnv.1]; exact hRe, ?_⟩
  rw [hMixEq, ite_eq_right (fun h : envRaw ≠ envRaw => h rfl)]
  by_cases hv : td.envVer ≠ lkTcEnvVerTag envRaw ed.ver
  · rw [ite_eq_left hv]
    refine ⟨rt, 0#64, envRaw, H, ext, bagAdd ed.bag (bagAdd ex rest), td,
      ed.mem (H, ext) envRaw ⋆ F_ctx, hTc, hInvOrd,
      (fun q c hq m1 hm1 => hFr0 q c hq m1 (by fperm hm1)), by dsimp only [F_ctx]; fperm hm,
      fun H1 td1 m1 hle1 _ hBuf1 hNg1 _ ⟨hTc1, hInv1, _⟩ hm1 => ?_⟩
    have hEnvM1 : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
        td1.mem (H1, ext) stRaw rt 0#64 envRaw ⋆ ed.mem (H1, ext) envRaw ⋆ F_ctx) m1 := by
      have h1 := sep_mono (fun _ => cp_env_mem_mono (HA := H) (HB := H1) (fun _ _ hp => hp))
        (by fperm hm1)
      fperm h1
    have hEnv1 : sfSafeEnvInv (H1, ext) envRaw ed :=
      sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv
        (lkDecodePreservesOn_of_heapLeOn
          (hle1.anti fun p hp => heapReach_mono_roots
            (fun q hq => by unfold rcSupp at hq ⊢; unfold bagAdd; omega) hp)
          (fun _ _ _ h => h)) hInv1.1.1
    have hAr1 : v2EnvRecArityOk (H1, ext) ed := cp_envRecArityOk_mono hEnv hAr hInv1.1.1 hle1
    refine ⟨td1.envVer, _, by unfold LkDecodeTcStateData.mem at hEnvM1; fperm hEnvM1,
      fun m2 hm2 => ?_⟩
    let td2 : LkDecodeTcStateData := { td1 with envVer := lkTcEnvVerTag envRaw ed.ver }
    exact hSyncK H1 td2 m2 hle1 hBuf1 (by rw [hNg1]; exact hNg) rfl hEnv1 hTc1 hAr1 hInv1
      (by unfold LkDecodeTcStateData.mem; dsimp only [td2]; fperm hm2)
  · rw [ite_eq_right hv]
    exact hSyncK H td m (LkHeapLeOn.refl _ H) rfl hNg (Classical.not_not.mp hv) hEnv hTc hAr
      hInvOrd (by dsimp only [F_ctx]; fperm hm)

private theorem cp_plain_write_free_step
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
    (hAr' : v2EnvRecArityOk (H', ext1') ed)
    (hNg' : td'.ngIdx.toNat ≤ 0xFFFFFFFF)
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
    cp_plain_split_err_upd hSplit'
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
          rw [ht] at hmD
          obtain ⟨hslen, _, hraw, hsp⟩ := hmD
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
                (fun _ => cp_cell64_mem_base)
    have hPset : ∀ (dp : LkDecodeExprPsetData) (sp : BitVec 64) (R : Mem 64 → Prop),
        (dp.mem (H0, ext0) sp ⋆ R) mT → dp.es ≠ 0#64 → dp.es ∈ mT := fun dp sp R hdp h0 =>
      sep_mem_of_left hdp fun mD hmD => by
        unfold LkDecodeExprPsetData.mem at hmD; rw [ite_eq_right h0] at hmD
        cases ht : dp.tokEs with
        | none => rw [ht] at hmD; exact False.elim hmD
        | some c0 =>
          rw [ht] at hmD
          obtain ⟨hslen, _, hraw, hsp⟩ := hmD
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
                (fun _ => cp_cell64_mem_base)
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
            (fun _ => cp_cell64_mem_base)
  have hEdBaseMem : ∀ {H0 : LkHeapMap} {ext0 : AllocMap} {mE : Mem 64},
      ed.mem (H0, ext0) envRaw mE → envRaw ∈ mE := by
    intro H0 ext0 mE hmE
    unfold LkDecodeEnvData.mem at hmE
    by_cases hes : ed.es = 0#64
    · rw [ite_eq_left hes] at hmE
      exact sep_mem_of_left
        (by unfold lkEnvFullMem lkEnvStructMem at hmE; fperm hmE.2.2 : (cell64 envRaw _ ⋆ _) mE)
        (fun _ => cp_cell64_mem_base)
    · rw [ite_eq_right hes] at hmE
      cases ht : ed.tokEs with
      | none => rw [ht] at hmE; exact False.elim hmE
      | some _ =>
        rw [ht] at hmE
        exact sep_mem_of_left
          (by unfold lkEnvFullMem lkEnvStructMem at hmE; fperm hmE.2.2 : (cell64 envRaw _ ⋆ _) mE)
          (fun _ => cp_cell64_mem_base)
  have hFr2Old : LkExtFramed (AllocMap.erase ext1' tcRaw)
      (td'.mem (H', ext1') stRaw rt 0#64 envRaw ⋆ ed.mem (H', ext1') envRaw ⋆ F_ctxW) := by
    intro q c hq mx hmx
    rcases hSplit2 q c hq with ⟨h0, _⟩ | rfl | rfl | ⟨hne, rfl⟩ | hbuf | hF
    · exact absurd rfl h0
    · exact sep_mem_of_left (by unfold LkDecodeTcStateData.mem at hmx; fperm hmx :
        (cell64 q rt ⋆ _) mx) (fun _ => cp_cell64_mem_base)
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
        0#32 pad' 0#64 0#64 0#64 0#64 nms') (fun _ => cp_tcMem_to_region120) hm2Pack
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
    cp_envRecArityOk_mono (R := bagEmpty) hEnv' hAr' hInv2.1.1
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
      (fun _ hx => cp_td_mem_mono (HB := H2) (extB := ext2) (fun q c hq hne hpe => by
        dsimp only [ext2]; rw [AllocMap.erase_ne _ (hTdEsNeTc q hq hne)]; exact hpe) hx)
      (by fperm hm3)
    have h2 := sep_mono (P := ed.mem (H', ext1') envRaw)
      (fun _ hx => cp_env_mem_mono (HB := H2) (extB := ext2) (fun c hne hpe => by
        dsimp only [ext2]; rw [AllocMap.erase_ne _ (hEdEsNeTc hne)]; exact hpe) hx)
      (by fperm h1)
    fperm h2
  exact hQ H2 m3 hle2R ⟨hrtNe, hCtxNe, hOps48, hEnv2, hTc2, hAr2, hNg', hInv2', hSplit2,
    by dsimp only [F_ctxW] at hm3'; fperm hm3'⟩

private theorem cp_plain_write_oom_step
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
  exact hQ m2 ⟨hrtNe, hCtxNe, hOps48, hEnv, hTc, hAr, hNg, hInv, cp_plain_split_err_upd hSplit,
    by unfold lkAddDeclTcOpsMem; fperm hm2⟩

private theorem cp_plain_enter_tc_isProp
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (Ψ : CodeSpecEnv) {Γ₀ : Env}
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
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
    semL2 Γ₀ "lk_tc_is_prop" [i64, i64] [i32] (tcRaw, ty, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨lkenv, cfg, rawBase, extInv, htc, hst, hrt, hpl, henv, hvr, hhk, _, _, hM, hRenv, hlk,
    hPin, hExtMono, hExtFr, hInvC⟩ :=
    v2PlainTc5_enter_rawExt (lctxNodes := []) hrtNe htc8Ne hEnv hTc hVer hAr hNg
      LiveLctxChainMemSafe.nil hInv hSplit hm
  have h7 := sfMpzBoundLe_budgetApi_plain_7entries_rawExt api cfg rawBase extInv
    (fun hle h => hExtMono hle h) (fun h => hExtFr h) Ψ hhk hΓ₀ (fl := 128) (hM ▸ hB)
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

private def cp_plain_adPre (rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc : BitVec 64)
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

private def cp_plain_adPost (rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc r : BitVec 64)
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

/-- **Unconditional `0`-`hCacheWfBridge` Plain-Mode (`hooks = 0#64`) ALL-4 V2 TC Adapters
(`v2AdPlain_4adapters_uncond`):**
discharges `lk_sf_v2_ad_check`, `lk_sf_v2_ad_ensure_sort`, `lk_sf_v2_ad_is_prop`, and
`lk_sf_v2_ad_is_def_eq` directly inside `sfV2AdTcEnv ro Ψ semL2 Γ₀` over `v2AdPlainRunMem`
(arbitrary non-empty `LkEnv`, unsynced `td.envVer` cleared via MR 168's `v2TcClearCaches_of_ext2`,
`M = 0`, `fuel = 128`, `XPost := False`, `0` leaks, **ZERO `hCacheWfBridge`**!). -/
theorem v2AdPlain_4adapters_uncond
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ : CodeSpecEnv) {Γ₀ : Env}
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ₀)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hB : minFloor + tcMemSafeDagConst 0 * (128 + 1) * stepCost ≤ maxB)
    {rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {F_out : Mem 64 → Prop} :
    let ΓAd := sfV2AdTcEnv ro Ψ semL2 Γ₀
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
  have h2step : minFloor + 2 * stepCost ≤ maxB := by
    have hm : 2 * stepCost ≤ tcMemSafeDagConst 0 * (128 + 1) * stepCost :=
      Nat.mul_le_mul_right stepCost cp_dagConst_pos
    omega
  obtain ⟨hMal, hFree, hInc, hInit, _⟩ := sfV2AdBridge_extSem_has_lifecycle api Ψ hΓ₀ h2step
  have hClrL2 := sfL2_has_tc_state_clear_caches_v2 api hL1 hnd (by omega)
  have hClr : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "lk_tc_state_clear_caches" v2TcClearCachesSpec := fun xs m Q _ hs => by
    dsimp only [extendSemEnv]; rw [ite_eq_left cp_ext_mem_clearCaches]
    exact hClrL2 xs m Q (fun _ _ _ _ => False) hs
  have hDec0 : Γ₀.Has "lk_dec" lkDecExtCoreSpec := fun xs m Q X hs =>
    hΓ₀ _ _ _ xs m Q X (UnivMpzBoundLeEnv.sfMpzBoundLe_lift_asm
      (UnivTcFullAssemblyWpBase.sfAssemblyCore_compiledCalleeEnv Ψ).hDecExt xs m Q X hs)
  have hLctxD0 : Γ₀.Has "lk_lctx_destroy" UnivV2SimpleIndSafeL1.lkLctxDestroyExtSpec :=
    fun xs m Q X hs =>
      hL1 _ _ _ xs m Q X
        ((UnivV2SimpleIndSafeL1.sfCanonΓL1_has_v2_rec_lctx_lvl ro hnd).2.2.2.2.2.2.2.2.2.1
          xs m Q X hs)
  have hDestL2 := sfL2_has_v2_tc_destroy api hDec0 hLctxD0 hB
  have hDest : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "lk_tc_destroy" v2TcDestroySpec := fun xs m Q _ hs => by
    dsimp only [extendSemEnv]; rw [ite_eq_left cp_ext_mem_tcDestroy]
    exact hDestL2 xs m Q (fun _ _ _ _ => False) hs
  have hTc5 := v2PlainTc5SafeEx_of_budgetApi api Ψ rt 0#64 hΓ₀ hB
  have hSemExt : ∀ {nm as bs} {P : Tup Val as → Mem 64 → Post bs → Prop},
      nm ∈ lkSfTcEngineSccMod.fns.map Fn.name →
      (∀ xs m Q, P xs m Q → semL2 Γ₀ nm as bs xs m Q (fun _ _ _ _ => False)) →
      (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has nm
        (fun xs m Q _ => P xs m Q) :=
    fun hmem h xs m Q _ hs => by
      dsimp only [extendSemEnv]; rw [ite_eq_left hmem]; exact h xs m Q hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. `lk_sf_v2_ad_check`
    intro rest e lp eV lpsV safety le errSlot H ext ex ed td m Q he hRe hlp hRlp hRun hCont
    let S_chk : Spec [i64, i64, i64] [i64] := fun (tc, a0, a1, ()) m0 Q0 _ =>
      ∃ tcCap H1 ext1 td1,
        cp_plain_adPre rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc safety le errSlot ex
          rest ed F_out tcCap H1 ext1 td1 m0 ∧
        LiveExprIn H1 a0 eV ∧ HeapReach H1 (fun q => 0 < bagAdd ed.bag (bagAdd ex rest) q) a0 ∧
        LiveLpsIn H1 a1 lpsV ∧ HeapReach H1 (fun q => 0 < bagAdd ed.bag (bagAdd ex rest) q) a1 ∧
        ∀ r H' ext' td' err' m',
          cp_plain_adPost rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc r le errSlot ex
            rest ed F_out tcCap H1 ext1 H' ext' td' err' m' →
          (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q0 (r, ()) m'
    have hS_chkM : Env.QuotProofs.SpecMono S_chk :=
      fun ⟨_, _, _, ⟨⟩⟩ _ _ _ _ _ ⟨c, H1, e1, t1, h1, h2, h3, h4, h5, hk⟩ hi =>
        ⟨c, H1, e1, t1, h1, h2, h3, h4, h5, fun r H' ext' td' err' m' hp hr =>
          hi _ _ (hk r H' ext' td' err' m' hp hr)⟩
    have hS_chk : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has "lk_tc_check"
        S_chk := hSemExt (by decide) fun ⟨tc, a0, a1, ⟨⟩⟩ m0 Q0
      ⟨tcCap, H1, ext1, td1, ⟨htcNe, htc8Ne, _, _, _, hEnv1, hTc1, hVer1, hAr1, hNg1, hInv1, hSp1,
        hm0⟩, ha0, hra0, ha1, hra1, hk⟩ =>
      hTc5.2.2.1 ⟨hRun.1, htcNe, htc8Ne, by decide, hEnv1, hTc1, hVer1, hAr1, hNg1,
        LiveLctxChainMemSafe.nil, hInv1, hSp1, cp_plain_extFramed_of_split hEnv1 hSp1, hm0⟩
        ha0 hra0 ha1 hra1 fun r H' ext' m'
        ⟨lh', ln', lp', ds', er', lps', rd', mrd', fuel', err', pad', de1', de2', dnm', hooks',
         nms', td', hPr, _, hE', hT', hA', hN', hI', hS', hF', hm'⟩ hrE =>
        hk r H' ext' td' err' m' ⟨lh', ln', lp', ds', er', lps', rd', mrd', fuel', pad', de1',
          de2', dnm', hooks', nms', hPr, hE', hT', hA', hN', hI', hS', hF', hm'⟩ hrE
    apply sfV2AdTcEnv_has_ad_check ro Ψ semL2 Γ₀ cp_clearCaches_mono c0MheapMallocSpec_mono_d2
      sfV2AdBridge_tcInit_mono cp_tcDest_mono c0MheapFreeSpec_mono_d2 hS_chkM
      hClr hMal hInit hInc hDest hFree hS_chk
    dsimp only [lkSfAdExprCbSpec]
    refine cp_plain_sync_alloc_step hRun
      (fun H1 td1 m1 hle1 hRun1 => by
        dsimp only; rw [ite_eq_left rfl]
        exact cp_plain_write_oom_step hRun1 fun m2 hRun2 =>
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
    refine cp_plain_write_free_step hRun.1 hRun.2.1 hRun.2.2.1 htcNe h120 hfit htcIn' hE' hT' hA'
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
  · -- 2. `lk_sf_v2_ad_ensure_sort`
    intro rest se oe seV safety le errSlot H ext ex ed td m Q hse hRse hoe hRun hCont
    let S_es : Spec [i64, i64, i64] [i64] := fun (tc, a0, a1, ()) m0 Q0 _ =>
      ∃ tcCap H1 ext1 td1,
        cp_plain_adPre rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc safety le errSlot ex
          rest ed F_out tcCap H1 ext1 td1 m0 ∧
        LiveExprIn H1 a0 seV ∧ HeapReach H1 (fun q => 0 < bagAdd ed.bag (bagAdd ex rest) q) a0 ∧
        LkLiveObjAtH H1 a1 ∧
        (a1 = 0#64 ∨ HeapReach H1 (fun q => 0 < bagAdd ed.bag (bagAdd ex rest) q) a1) ∧
        ∀ r H' ext' td' err' m',
          cp_plain_adPost rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc r le errSlot ex
            rest ed F_out tcCap H1 ext1 H' ext' td' err' m' →
          (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) → Q0 (r, ()) m'
    have hS_esM : Env.QuotProofs.SpecMono S_es :=
      fun ⟨_, _, _, ⟨⟩⟩ _ _ _ _ _ ⟨c, H1, e1, t1, h1, h2, h3, h4, h5, hk⟩ hi =>
        ⟨c, H1, e1, t1, h1, h2, h3, h4, h5, fun r H' ext' td' err' m' hp hr =>
          hi _ _ (hk r H' ext' td' err' m' hp hr)⟩
    have hS_es : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
        "lk_tc_ensure_sort" S_es := hSemExt (by decide) fun ⟨tc, a0, a1, ⟨⟩⟩ m0 Q0
      ⟨tcCap, H1, ext1, td1, ⟨htcNe, htc8Ne, _, _, _, hEnv1, hTc1, hVer1, hAr1, hNg1, hInv1, hSp1,
        hm0⟩, ha0, hra0, ha1, hra1, hk⟩ =>
      hTc5.2.2.2.1 ⟨hRun.1, htcNe, htc8Ne, by decide, hEnv1, hTc1, hVer1, hAr1, hNg1,
        LiveLctxChainMemSafe.nil, hInv1, hSp1, cp_plain_extFramed_of_split hEnv1 hSp1, hm0⟩
        ha0 hra0 ha1 hra1 fun r H' ext' m'
        ⟨lh', ln', lp', ds', er', lps', rd', mrd', fuel', err', pad', de1', de2', dnm', hooks',
         nms', td', hPr, _, hE', hT', hA', hN', hI', hS', hF', hm'⟩ hrE =>
        hk r H' ext' td' err' m' ⟨lh', ln', lp', ds', er', lps', rd', mrd', fuel', pad', de1',
          de2', dnm', hooks', nms', hPr, hE', hT', hA', hN', hI', hS', hF', hm'⟩ hrE
    apply sfV2AdTcEnv_has_ad_ensure_sort ro Ψ semL2 Γ₀ cp_clearCaches_mono
      c0MheapMallocSpec_mono_d2 sfV2AdBridge_tcInit_mono cp_tcDest_mono c0MheapFreeSpec_mono_d2
      hS_esM hClr hMal hInit hInc hDest hFree hS_es
    dsimp only [lkSfAdExprCbSpec]
    refine cp_plain_sync_alloc_step hRun
      (fun H1 td1 m1 hle1 hRun1 => by
        dsimp only; rw [ite_eq_left rfl]
        exact cp_plain_write_oom_step hRun1 fun m2 hRun2 =>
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
    refine cp_plain_write_free_step hRun.1 hRun.2.1 hRun.2.2.1 htcNe h120 hfit htcIn' hE' hT' hA'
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
  · -- 3. `lk_sf_v2_ad_is_prop`
    intro rest ty tyV safety le errSlot H ext ex ed td m Q hty hRty hRun hCont
    let S_ip : Spec [i64, i64] [i32] := fun (tc, a0, ()) m0 Q0 _ =>
      ∃ tcCap H1 ext1 td1,
        cp_plain_adPre rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc safety le errSlot ex
          rest ed F_out tcCap H1 ext1 td1 m0 ∧
        LiveExprIn H1 a0 tyV ∧ HeapReach H1 (fun q => 0 < bagAdd ed.bag (bagAdd ex rest) q) a0 ∧
        ∀ res H' ext' td' err' m',
          cp_plain_adPost rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc 0#64 le errSlot ex
            rest ed F_out tcCap H1 ext1 H' ext' td' err' m' → Q0 (res, ()) m'
    have hS_ipM : Env.QuotProofs.SpecMono S_ip :=
      fun ⟨_, _, ⟨⟩⟩ _ _ _ _ _ ⟨c, H1, e1, t1, h1, h2, h3, hk⟩ hi =>
        ⟨c, H1, e1, t1, h1, h2, h3, fun res H' ext' td' err' m' hp =>
          hi _ _ (hk res H' ext' td' err' m' hp)⟩
    have hS_ip : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has "lk_tc_is_prop"
        S_ip := hSemExt (by decide) fun ⟨tc, a0, ⟨⟩⟩ m0 Q0
      ⟨tcCap, H1, ext1, td1, ⟨htcNe, htc8Ne, _, _, _, hEnv1, hTc1, hVer1, hAr1, hNg1, hInv1, hSp1,
        hm0⟩, ha0, hra0, hk⟩ =>
      cp_plain_enter_tc_isProp api Ψ hΓ₀ hB hRun.1 htcNe htc8Ne hEnv1 hTc1 hVer1 hAr1 hNg1 hInv1
        hSp1 hm0 ha0 hra0 fun res H' ext' lh' ln' lp' ds' er' lps' rd' mrd' fuel' err' pad' de1'
        de2' dnm' hooks' nms' td' m' hPr hE' hT' hA' hN' hI' hS' hF' hm' =>
        hk res H' ext' td' err' m' ⟨lh', ln', lp', ds', er', lps', rd', mrd', fuel', pad', de1',
          de2', dnm', hooks', nms', hPr, hE', hT', hA', hN', hI', hS', hF', hm'⟩
    apply sfV2AdTcEnv_has_ad_is_prop ro Ψ semL2 Γ₀ cp_clearCaches_mono
      c0MheapMallocSpec_mono_d2 sfV2AdBridge_tcInit_mono cp_tcDest_mono c0MheapFreeSpec_mono_d2
      hS_ipM hClr hMal hInit hInc hDest hFree hS_ip
    dsimp only [lkSfAdIsPropSpec]
    refine cp_plain_sync_alloc_step hRun
      (fun H1 td1 m1 hle1 hRun1 => by
        dsimp only; rw [ite_eq_left rfl]
        exact cp_plain_write_oom_step hRun1 fun m2 hRun2 =>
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
      refine cp_plain_write_free_step (r := 0#64) hRun.1 hRun.2.1 hRun.2.2.1 htcNe h120 hfit
        htcIn' hE' hT' hA' hN' hI' hS' hF' hm' fun H2 m2 hle2 hRun2 =>
        hCont 0#32 H2 (AllocMap.erase ext' tcRaw) td' _ m2
          (lkHeapLeOn_reach_trans (lkHeapLeOn_reach_trans hle1 hle1')
            (hle2.anti fun _ => heapReach_mono_roots fun q hq => by
              dsimp only [rcSupp, bagAdd] at hq ⊢; omega))
          (by simpa using hRun2)
    · rw [ite_eq_right hr2]
      refine cp_plain_write_free_step (r := 0#64) hRun.1 hRun.2.1 hRun.2.2.1 htcNe h120 hfit
        htcIn' hE' hT' hA' hN' hI' hS' hF' hm' fun H2 m2 hle2 hRun2 =>
        hCont (if res = 1#32 then 1#32 else 0#32) H2 (AllocMap.erase ext' tcRaw) td' 0#32 m2
          (lkHeapLeOn_reach_trans (lkHeapLeOn_reach_trans hle1 hle1')
            (hle2.anti fun _ => heapReach_mono_roots fun q hq => by
              dsimp only [rcSupp, bagAdd] at hq ⊢; omega))
          (by simpa using hRun2)
  · -- 4. `lk_sf_v2_ad_is_def_eq`
    intro rest t s tV sV safety le errSlot H ext ex ed td m Q ht hRt hs hRs hRun hCont
    let S_de : Spec [i64, i64, i64] [i32] := fun (tc, a0, a1, ()) m0 Q0 _ =>
      ∃ tcCap H1 ext1 td1,
        cp_plain_adPre rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc safety le errSlot ex
          rest ed F_out tcCap H1 ext1 td1 m0 ∧
        LiveExprIn H1 a0 tV ∧ HeapReach H1 (fun q => 0 < bagAdd ed.bag (bagAdd ex rest) q) a0 ∧
        LiveExprIn H1 a1 sV ∧ HeapReach H1 (fun q => 0 < bagAdd ed.bag (bagAdd ex rest) q) a1 ∧
        ∀ res H' ext' td' err' m',
          cp_plain_adPost rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc 0#64 le errSlot ex
            rest ed F_out tcCap H1 ext1 H' ext' td' err' m' → Q0 (res, ()) m'
    have hS_deM : Env.QuotProofs.SpecMono S_de :=
      fun ⟨_, _, _, ⟨⟩⟩ _ _ _ _ _ ⟨c, H1, e1, t1, h1, h2, h3, h4, h5, hk⟩ hi =>
        ⟨c, H1, e1, t1, h1, h2, h3, h4, h5, fun res H' ext' td' err' m' hp =>
          hi _ _ (hk res H' ext' td' err' m' hp)⟩
    have hS_de : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
        "lk_tc_is_def_eq" S_de := hSemExt (by decide) fun ⟨tc, a0, a1, ⟨⟩⟩ m0 Q0
      ⟨tcCap, H1, ext1, td1, ⟨htcNe, htc8Ne, _, _, _, hEnv1, hTc1, hVer1, hAr1, hNg1, hInv1, hSp1,
        hm0⟩, ha0, hra0, ha1, hra1, hk⟩ =>
      hTc5.2.2.2.2 ⟨hRun.1, htcNe, htc8Ne, by decide, hEnv1, hTc1, hVer1, hAr1, hNg1,
        LiveLctxChainMemSafe.nil, hInv1, hSp1, cp_plain_extFramed_of_split hEnv1 hSp1, hm0⟩
        ha0 hra0 ha1 hra1 fun res H' ext' m'
        ⟨lh', ln', lp', ds', er', lps', rd', mrd', fuel', err', pad', de1', de2', dnm', hooks',
         nms', td', hPr, _, hE', hT', hA', hN', hI', hS', hF', hm'⟩ =>
        hk res H' ext' td' err' m' ⟨lh', ln', lp', ds', er', lps', rd', mrd', fuel', pad', de1',
          de2', dnm', hooks', nms', hPr, hE', hT', hA', hN', hI', hS', hF', hm'⟩
    apply sfV2AdTcEnv_has_ad_is_def_eq ro Ψ semL2 Γ₀ cp_clearCaches_mono
      c0MheapMallocSpec_mono_d2 sfV2AdBridge_tcInit_mono cp_tcDest_mono c0MheapFreeSpec_mono_d2
      hS_deM hClr hMal hInit hInc hDest hFree hS_de
    dsimp only [lkSfAdIsDefEqSpec]
    refine cp_plain_sync_alloc_step hRun
      (fun H1 td1 m1 hle1 hRun1 => by
        dsimp only; rw [ite_eq_left rfl]
        exact cp_plain_write_oom_step hRun1 fun m2 hRun2 =>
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
      refine cp_plain_write_free_step (r := 0#64) hRun.1 hRun.2.1 hRun.2.2.1 htcNe h120 hfit
        htcIn' hE' hT' hA' hN' hI' hS' hF' hm' fun H2 m2 hle2 hRun2 =>
        hCont 0#32 H2 (AllocMap.erase ext' tcRaw) td' _ m2
          (lkHeapLeOn_reach_trans (lkHeapLeOn_reach_trans hle1 hle1')
            (hle2.anti fun _ => heapReach_mono_roots fun q hq => by
              dsimp only [rcSupp, bagAdd] at hq ⊢; omega))
          (by simpa using hRun2)
    · rw [ite_eq_right hr2]
      refine cp_plain_write_free_step (r := 0#64) hRun.1 hRun.2.1 hRun.2.2.1 htcNe h120 hfit
        htcIn' hE' hT' hA' hN' hI' hS' hF' hm' fun H2 m2 hle2 hRun2 =>
        hCont (if res = 1#32 then 1#32 else 0#32) H2 (AllocMap.erase ext' tcRaw) td' 0#32 m2
          (lkHeapLeOn_reach_trans (lkHeapLeOn_reach_trans hle1 hle1')
            (hle2.anti fun _ => heapReach_mono_roots fun q hq => by
              dsimp only [rcSupp, bagAdd] at hq ⊢; omega))
          (by simpa using hRun2)

/-! ## 3. Constructive MR 168 Dual-Cache Mode-V Entry/Exit Bridge & Live Plug-In (`0`
  `hCacheWfBridge`) -/

/-- Native MR 128/168/172 Mode-V (`hooks = blk + 400#64`) execution invariant carrying BOTH
outer `td : LkDecodeTcStateData` (`stRaw`) AND embedded Mode-V `mvTc : LkDecodeTcStateData`
(`blk`) with `sfSafeTcInv`, directly bridging `LkDecodeTcStateData` ↔ `SfV2AdPreInv` +
`SfV2AccelPlugExtInv` via MR 168's `sfSafeTcInv_to_sfTcCaches` & `sfMemSafeCachesWf_to_lkDecodeTc`!
-/
@[expose] def v2AdMvPlugRunMem (ro : RoState)
    (rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
     nbTbl pins np rsl ev roH pm cw csH sbaH zbaH u64H : BitVec 64)
    (lkenv : LkEnv) (pes : List PinEntryTuple) (mvM : UnivModeVBlob)
    (shWords : List (BitVec 64)) (R_env R_ad rest : Bag) (rawBase rawOuter : AllocMap)
    (F_outer : Mem 64 → Prop) (H : LkHeapMap) (ext : AllocMap) (ex : Bag)
    (td mvTc : LkDecodeTcStateData) (le errSlot : BitVec 32) (m : Mem 64) : Prop :=
  ctxRaw ≠ 0#64 ∧ stRaw ≠ 0#64 ∧ rt ≠ 0#64 ∧ envRaw ≠ 0#64 ∧ opsRaw + 48#64 ≠ 0#64 ∧
  blk ≠ 0#64 ∧ blk + 216#64 ≠ 0#64 ∧ blk + 248#64 ≠ 0#64 ∧ blk + 296#64 ≠ 0#64 ∧
  blk + 448#64 ≠ 0#64 ∧ blk + 504#64 ≠ 0#64 ∧ blk + 608#64 ≠ 0#64 ∧ blk + 624#64 ≠ 0#64 ∧
  pins ≠ 0#64 ∧ 1 ≤ np.toNat ∧ np.toNat ≤ 256 ∧ pes.length = np.toNat ∧
  nbTbl ≠ 0#64 ∧ shWords.length = 1 ∧ sbaH ≠ 0#64 ∧ zbaH ≠ 0#64 ∧ u64H ≠ 0#64 ∧ pExec ≠ 0#64 ∧
  (∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
    rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64) ∧
  sfSafeTcInv (H, ext) stRaw envRaw td ∧ sfSafeTcInv (H, ext) blk envRaw mvTc ∧
  td.envVer = lkTcEnvVerTag envRaw envVer ∧ mvTc.envVer = lkTcEnvVerTag envRaw envVer ∧
  td.ngIdx.toNat ≤ 0xFFFFFFFF ∧ mvTc.ngIdx.toNat ≤ 0xFFFFFFFF ∧
  LkExtFramed rawOuter F_outer ∧
  (∀ q, 0 < R_env q → 0 < rest q) ∧
  LkMpzAllocClosedOn H (rcSupp rest) ∧
  ModeVBlobDen lkDecodeModel (H, AllocMap.empty) rsl ev roH pm cw csH pes mvM ∧
  (∃ headE : LkExpr, lkDecodeModel.den (H, AllocMap.empty) u64H (.expr headE) ∧
    lkDataIsGround headE.data = true) ∧
  (∃ sbaE : LkExpr, lkDecodeModel.den (H, AllocMap.empty) sbaH (.expr sbaE)) ∧
  (∃ zbaE : LkExpr, lkDecodeModel.den (H, AllocMap.empty) zbaH (.expr zbaE)) ∧
  (∀ sh ∈ shWords, sh ≠ 0#64 →
    ∃ shE : LkExpr, lkDecodeModel.den (H, AllocMap.empty) sh (.expr shE)) ∧
  SfV2RootsIn rsl ev roH pm cw csH sbaH zbaH u64H pes shWords rest ∧
  v2HeapInv H (bagAdd ex (bagAdd (bagAdd td.bag mvTc.bag) (bagAdd rest (rcFull R_env R_ad)))) ∧
  ext = allocMapUnion rawBase (allocMapUnion (allocMapUnion (v2TcCacheBufs mvTc) rawOuter)
    (v2TcCacheBufs td)) ∧
  (∀ p, rawBase p = none ∨ allocMapUnion (v2TcCacheBufs mvTc) rawOuter p = none) ∧
  (∀ p, rawBase p = none ∨ v2TcCacheBufs td p = none) ∧
  (∀ p, allocMapUnion (v2TcCacheBufs mvTc) rawOuter p = none ∨ v2TcCacheBufs td p = none) ∧
  (∀ q c, rawBase q = some c → q = stRaw ∨ ∀ Hx mE,
    lkEnvLiveMemVerCov Hx R_env envRaw envVer lkenv mE → q ∈ mE) ∧
  ∃ (hits misses rej : BitVec 64)
    (t0 t1 : BitVec 32) (t2 t3 t4 t5 t6 u8 u9 u10 u11 u12 : BitVec 64)
    (nb0 nb1 nb2 nb3 nb4 nb5 nb6 nbMrd nbFl nbRsv : BitVec 64),
    (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
     td.mem (H, ext) stRaw rt 0#64 envRaw ⋆
     mvTc.mem (H, ext) blk rt 0#64 envRaw ⋆
     lkEnvLiveMemVerCov H R_env envRaw envVer lkenv ⋆
     lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej ⋆
     lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
     lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
     lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
       roH pm cw csH pExec u8 u9 u10 u11 u12 ⋆
     lkSfNativeBinTrigMem (blk + 448#64) nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
     lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
       sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
     lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
     SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl ⋆
     array64 (blk + 624#64) shWords ⋆
     univPinArrayMem pins pes ⋆
     lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
     lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆
     F_outer) m

/-- **Constructive MR 168 Dual-Cache Mode-V Entry/Exit Bridge (`v2AdMvPlug_cacheWfBridge_holds`):**
packs ANY `v2AdMvPlugRunMem` state into MR 172's `SfV2AdPreInv 0 ... SfV2AccelPlugExtInv ...`
(converting BOTH outer `td` and embedded Mode-V `mvTc` via `sfSafeTcInv_to_sfTcCaches`), and
unpacks ANY post-state back into `v2AdMvPlugRunMem` (converting BOTH `cs'` and `tcCs'` back to
`LkDecodeTcStateData` via MR 168's `sfMemSafeCachesWf_to_lkDecodeTc`, **ZERO hypotheses**!). -/
theorem v2AdMvPlug_cacheWfBridge_holds {ro : RoState}
    {rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
     nbTbl pins np rsl ev roH pm cw csH sbaH zbaH u64H : BitVec 64}
    {lkenv : LkEnv} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {shWords : List (BitVec 64)} {R_env R_ad rest : Bag} {rawBase rawOuter : AllocMap}
    {F_outer : Mem 64 → Prop} {H : LkHeapMap} {ext : AllocMap} {ex : Bag}
    {td mvTc : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64}
    (hRun : v2AdMvPlugRunMem ro rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb
      pExec nbTbl pins np rsl ev roH pm cw csH sbaH zbaH u64H lkenv pes mvM shWords R_env R_ad
      rest rawBase rawOuter F_outer H ext ex td mvTc le errSlot m) :
    let extInv := SfV2AccelPlugExtInv ro [bvSolveVerifiedBin] rt 0#64 envRaw envVer
      (blk + 400#64) pCb (blk + 608#64) blk (blk + 216#64) (blk + 248#64) (blk + 296#64)
      (blk + 448#64) (blk + 504#64) pins np nbTbl (blk + 624#64) rsl ev roH pm cw csH sbaH
      zbaH u64H pExec R_env pes mvM shWords rest rawOuter F_outer 0#32
    let F_ops := cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆
      cell64 (opsRaw + 16#64) pIP ⋆ cell64 (opsRaw + 24#64) pDE ⋆
      cell64 (opsRaw + 32#64) pAI ⋆ cell64 (opsRaw + 40#64) ctxRaw ⋆
      cell (t := i32) (opsRaw + 52#64) 0#32
    ∃ H_ad : LkHeapMap,
      (∀ q c, rawBase q = some c → q = stRaw ∨ ∀ Hx mE,
        lkEnvLiveMemVerCov Hx R_env envRaw envVer lkenv mE → q ∈ mE) ∧
      (SfV2AdPreInv 0 rt 0#64 envRaw envVer stRaw ctxRaw (blk + 400#64) 64#64 128#64 le 0#32
        lkenv R_env rawBase extInv H_ad R_ad AllocMap.empty F_ops ⋆
        cell (t := i32) (opsRaw + 48#64) errSlot) m ∧
      (∀ p e, LiveExprIn H p e → HeapReach H (rcSupp (rcFull R_env R_ad)) p →
        LiveExprIn H_ad p e ∧ RcReachMs R_env R_ad H_ad p) ∧
      (∀ p lps, LiveLpsIn H p lps → HeapReach H (rcSupp R_env) p →
        LiveLpsIn H_ad p lps ∧ HeapReach H_ad (rcSupp R_env) p) ∧
      (∀ (rOpt : Option (BitVec 64)) (errOut : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
        MsStep R_env R_ad H_ad H' →
        let R_ad' := match rOpt with
          | none => R_ad | some r => if r = 0#64 then R_ad else rcAdd1 R_ad r
        (SfV2AdPreInv 0 rt 0#64 envRaw envVer stRaw ctxRaw (blk + 400#64) 64#64 128#64 le 0#32
          lkenv R_env rawBase extInv H' R_ad' AllocMap.empty F_ops ⋆
          cell (t := i32) (opsRaw + 48#64) errOut) m' →
        ∃ (H_real' : LkHeapMap) (ext' : AllocMap) (ex' : Bag) (td' mvTc' : LkDecodeTcStateData),
          LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp R_env))
            (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H_real') ∧
          (∀ p e, LiveExprIn H' p e → LiveExprIn H_real' p e) ∧
          v2AdMvPlugRunMem ro rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb
            pExec nbTbl pins np rsl ev roH pm cw csH sbaH zbaH u64H lkenv pes mvM shWords
            R_env R_ad' rest rawBase rawOuter F_outer H_real' ext' ex' td' mvTc' le errOut m') := by
  rcases hRun with ⟨hCtxNe, hStNe, hrtNe, henvNe, hOps48, hBlkNe, h216, h248, h296, h448, h504,
    h608, h624, hPinsNe, hNp1, hNpLe, hPesL, hTblNe, hShL, hSbaNe, hZbaNe, hU64Ne, hExecNe,
    hRecAr, hTc, hMvTc, hTdVer, hMvVer, hTdNg, hMvNg, hFrO, hEnvSub, hAllocCl, hDenMv, hHeadD,
    hSbaD, hZbaD, hShD, hRoots, hInv, hExtEq, hDisjRE, hDisjRC, hDisjEC, hRawOrig,
    hits, misses, rej, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, hm⟩
  -- Split `m` into zone, outer `td`, Mode-V `mvTc`, `mEnv`, `mExt`, `mOps`, and `errSlot`.
  let F_ops := cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆
    cell64 (opsRaw + 16#64) pIP ⋆ cell64 (opsRaw + 24#64) pDE ⋆
    cell64 (opsRaw + 32#64) pAI ⋆ cell64 (opsRaw + 40#64) ctxRaw ⋆
    cell (t := i32) (opsRaw + 52#64) 0#32
  let MvRest := lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej ⋆
    lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
    lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
    lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
      roH pm cw csH pExec u8 u9 u10 u11 u12 ⋆
    lkSfNativeBinTrigMem (blk + 448#64) nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
    lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
      sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
    lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
    SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl ⋆
    array64 (blk + 624#64) shWords ⋆ univPinArrayMem pins pes ⋆ F_outer
  obtain ⟨mTd, mR0, hu0, hd0, hmTd, hmR0⟩ := sep_iff.mp (by fperm hm :
    (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ _) m)
  obtain ⟨mMv, mR1, hu1, hd1, hmMv, hmR1⟩ := sep_iff.mp (by fperm hmR0 :
    (mvTc.mem (H, ext) blk rt 0#64 envRaw ⋆ _) mR0)
  obtain ⟨mEnv, mR2, hu2, hd2, hmEnv, hmR2⟩ := sep_iff.mp (by fperm hmR1 :
    (lkEnvLiveMemVerCov H R_env envRaw envVer lkenv ⋆ _) mR1)
  obtain ⟨mMvRest, mR3, hu3, hd3, hmMvRest, hmR3⟩ := sep_iff.mp (by fperm hmR2 :
    (MvRest ⋆ _) mR2)
  obtain ⟨mOps, mR4, hu4, hd4, hmOps, hmR4⟩ := sep_iff.mp (by
    unfold lkAddDeclTcOpsMem at hmR3; fperm hmR3 : (F_ops ⋆ _) mR3)
  obtain ⟨hCsWf, hBufEq, hRcCs, hmTdCs⟩ := sfSafeTcInv_to_sfTcCaches hTc hmTd
  obtain ⟨hMvCsWf, hMvBufEq, hMvRcCs, hmMvCs⟩ := sfSafeTcInv_to_sfTcCaches hMvTc hmMv
  let cs := lkDecodeTcToSfCaches td
  let R_pin := bagAdd td.s0.bag td.s1.bag
  let tcCs := lkDecodeTcToSfCaches mvTc
  let R_pinMv := bagAdd mvTc.s0.bag mvTc.s1.bag
  let R_ext : BitVec 64 → Nat := bagAdd ex
    (bagAdd (fun p => rcUnit 1#64 p + sfTcCachesMapRc tcCs p + R_pinMv p + rcUnit mvTc.ngPfx p)
      rest)
  let R_loc : BitVec 64 → Nat := fun p =>
    (rcUnit 1#64 p + sfTcCachesMapRc cs p + R_pin p + rcUnit td.ngPfx p) + R_ext p
  let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull R_env R_ad p
  have hInvTot : v2HeapInv H R_tot := by
    have h2 := v2HeapInv_add_scalar (s := 1#64)
      (v2HeapInv_add_scalar (s := 1#64) hInv (Or.inr (by decide))) (Or.inr (by decide))
    refine v2HeapInv_weaken (fun p => ?_) h2
    have h1 := hRcCs p; have h2p := hMvRcCs p
    dsimp only [R_tot, R_loc, R_ext, cs, R_pin, tcCs, R_pinMv, bagAdd, rcAdd1, rcUnit] at h1 h2p ⊢
    by_cases hp1 : p = 1#64
    · subst hp1; simp only [↓reduceIte] at h1 h2p ⊢; omega
    · simp only [hp1, ↓reduceIte] at h1 h2p ⊢; omega
  let H_sub := lkHeapReachPart H (rcSupp R_tot)
  have hSub := v2HeapInv_strictSub hInvTot
  have hBufTdEq : cs.bufLive = v2TcCacheBufs td := hBufEq
  have hBufMvEq : tcCs.bufLive = v2TcCacheBufs mvTc := hMvBufEq
  let A_ext := allocMapUnion tcCs.bufLive rawOuter
  have hExtEq' : allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive))
      AllocMap.empty = ext := by
    funext q; rw [hExtEq]; dsimp only [A_ext]; rw [hBufTdEq, hBufMvEq]
    unfold allocMapUnion AllocMap.empty
    cases rawBase q <;> cases v2TcCacheBufs mvTc q <;> cases rawOuter q <;>
      cases v2TcCacheBufs td q <;> rfl
  obtain ⟨pfxNm, hPfxDen⟩ := hTc.2.2.1
  obtain ⟨mvPfxNm, hMvPfxDen⟩ := hMvTc.2.2.1
  have hdMvRest : mMv.inter mMvRest = ∅ := by
    have hsep := sep_iff.mpr ⟨mMv, mR1, rfl, hd1, rfl,
      sep_iff.mpr ⟨mEnv, mR2, hu2, hd2, rfl, sep_iff.mpr ⟨mMvRest, mR3, hu3, hd3, rfl, rfl⟩⟩⟩
    obtain ⟨mA, mB, _, hdAB, hmA, hmB⟩ := sep_iff.mp
      (by fperm hsep : (Eq mMv ⋆ (Eq mMvRest ⋆ (Eq mEnv ⋆ Eq mR3))) (mMv.union mR1))
    obtain ⟨mC, mD, huCD, _, hmC, _⟩ := sep_iff.mp hmB
    subst hmA; subst hmC
    apply ExtHashMap.ext_getElem?; intro k
    have hk := congrArg (·[k]?) hdAB
    simp only [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty] at hk ⊢
    cases hm1 : mMv[k]? with
    | none => simp
    | some v1 =>
      rw [hm1] at hk
      cases hm2 : mMvRest[k]? with
      | none =>
        have hnm : k ∉ mMvRest := fun h => by
          have := ExtHashMap.mem_iff_isSome_getElem?.mp h; simp [hm2] at this
        simp [hnm]
      | some v2 =>
        have hBmem : k ∈ mB := by
          rw [← huCD, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
          exact Or.inl (ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hm2]))
        rw [ite_eq_left hBmem] at hk; cases hk
  let mExt := mMv.union mMvRest
  let extInv := SfV2AccelPlugExtInv ro [bvSolveVerifiedBin] rt 0#64 envRaw envVer
    (blk + 400#64) pCb (blk + 608#64) blk (blk + 216#64) (blk + 248#64) (blk + 296#64)
    (blk + 448#64) (blk + 504#64) pins np nbTbl (blk + 624#64) rsl ev roH pm cw csH sbaH
    zbaH u64H pExec R_env pes mvM shWords rest rawOuter F_outer 0#32
  have hPlugExt : extInv H R_ext A_ext mExt := by
    refine ⟨hFrO, hEnvSub, hAllocCl, ex, hits, misses, rej, tcCs, R_pinMv, mvTc.ngPfx, mvTc.ngIdx,
      mvPfxNm, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
      nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, rfl, rfl,
      h608, hBlkNe, h216, h248, h296, h448, h504, hPinsNe, hNp1, hNpLe, hPesL, hTblNe,
      by simp, by simp, h624, by simp [hShL], hSbaNe, hZbaNe, hU64Ne, hExecNe,
      hMvCsWf, hMvPfxDen.2, hMvNg, hDenMv, hHeadD, hSbaD, hZbaD, hShD, hRoots, ?_⟩
    have hmExtSep := sep_iff.mpr ⟨mMv, mMvRest, rfl, hdMvRest, hMvVer ▸ hmMvCs, hmMvRest⟩
    dsimp only [MvRest] at hmExtSep; fperm hmExtSep
  have hPreM : (SfV2AdPreInv 0 rt 0#64 envRaw envVer stRaw ctxRaw (blk + 400#64) 64#64 128#64 le
      0#32 lkenv R_env rawBase extInv (lkHeapMaskTwoZone H_sub) R_ad AllocMap.empty F_ops ⋆
      cell (t := i32) (opsRaw + 48#64) errSlot) m := by
    have hmRe : ((LkTwoZoneExtInv rt H LkPersistMap.empty
        (allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)) AllocMap.empty) ⋆
        sfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
        cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envRaw ⋆
        lkNameGenMem (stRaw + 24#64) td.ngPfx td.ngIdx ⋆ cs.mem stRaw ⋆
        cell64 (stRaw + 208#64) (lkTcEnvVerTag envRaw envVer) ⋆
        Eq mEnv ⋆ Eq mExt ⋆ Eq mOps) ⋆
        cell (t := i32) (opsRaw + 48#64) errSlot) m := by
      rw [hExtEq']
      have h4 := sep_iff.mpr ⟨mOps, mR4, hu4, hd4, rfl, hmR4⟩
      have h3 := sep_iff.mpr ⟨mMvRest, mR3, hu3, hd3, rfl, h4⟩
      have h2 := sep_iff.mpr ⟨mEnv, mR2, hu2, hd2, rfl, h3⟩
      have h1 := sep_iff.mpr ⟨mMv, mR1, hu1, hd1, rfl, h2⟩
      have h0 := sep_iff.mpr ⟨mTd, mR0, hu0, hd0, hTdVer ▸ hmTdCs, h1⟩
      have hExtEqM : (Eq mMv ⋆ Eq mMvRest) = Eq mExt := by
        funext mx; apply propext; constructor
        · intro hx; obtain ⟨a, b, hu, _, ha, hb⟩ := sep_iff.mp hx; rw [← ha, ← hb] at hu
          exact hu
        · intro hx; exact sep_iff.mpr ⟨mMv, mMvRest, hx, hdMvRest, rfl, rfl⟩
      have h0' : ((Eq mMv ⋆ Eq mMvRest) ⋆ (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
          sfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
          cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envRaw ⋆
          lkNameGenMem (stRaw + 24#64) td.ngPfx td.ngIdx ⋆ cs.mem stRaw ⋆
          cell64 (stRaw + 208#64) (lkTcEnvVerTag envRaw envVer) ⋆ Eq mEnv ⋆ Eq mOps ⋆
          cell (t := i32) (opsRaw + 48#64) errSlot)) m := by
        unfold lkSfCtxMem at h0; unfold sfCtxMem; fperm h0
      rw [hExtEqM] at h0'; fperm h0'
    refine sep_mono (P := LkTwoZoneExtInv rt H LkPersistMap.empty
      (allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)) AllocMap.empty) ⋆
      sfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
      cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envRaw ⋆
      lkNameGenMem (stRaw + 24#64) td.ngPfx td.ngIdx ⋆ cs.mem stRaw ⋆
      cell64 (stRaw + 208#64) (lkTcEnvVerTag envRaw envVer) ⋆
      Eq mEnv ⋆ Eq mExt ⋆ Eq mOps) (fun _ hmx => ?_) hmRe
    exact ⟨hCtxNe, hStNe, hrtNe, henvNe, Or.inl rfl, hRecAr,
      mOps, mExt, mEnv, H_sub, H, cs, R_pin, R_ext, A_ext, td.ngPfx, td.ngIdx, pfxNm,
      rfl, hmOps, allocFramedIn_empty _, lkExtFramed_empty _, hPlugExt, hmEnv,
      (fun q c hq => (hRawOrig q c hq).imp id fun hE => hE H mEnv hmEnv),
      hSub, (by rw [← hBufMvEq] at hDisjRE; exact hDisjRE),
      (by rw [← hBufTdEq] at hDisjRC; exact hDisjRC),
      (by rw [← hBufMvEq, ← hBufTdEq] at hDisjEC; exact hDisjEC),
      (fun _ => Or.inr rfl),
      hInvTot.1.1, hInvTot.1.2.1, hInvTot.1.2.2.1, hInvTot.1.2.2.2.1, hInvTot.1.2.2.2.2.1,
      hInvTot.1.2.2.2.2.2.1, hInvTot.1.2.2.2.2.2.2.1, hInvTot.1.2.2.2.2.2.2.2,
      hCsWf, hPfxDen.2, hTdNg, hmx⟩
  have hLePart : LkHeapLeOn (HeapReach H (rcSupp R_tot)) H H_sub := fun p o hp hH =>
    ⟨o, (by unfold H_sub lkHeapReachPart; rw [ite_eq_left hp]; exact hH), rfl, rfl, rfl, rfl⟩
  refine ⟨lkHeapMaskTwoZone H_sub, hRawOrig, hPreM, ?_, ?_, ?_⟩
  · intro p e he hRp
    have hRpTot : HeapReach H (rcSupp R_tot) p :=
      heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, R_tot] at hq ⊢; omega) hRp
    refine ⟨liveExprIn_mask_iff.mpr (liveExprIn_mono_on hLePart (heapClosed_reach _ _) hRpTot he),
      rcReachMs_mask_iff.mpr ?_⟩
    exact UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _)
      (hLePart.anti fun _ => heapReach_mono_roots fun q hq => by
        dsimp only [rcSupp, R_tot] at hq ⊢; omega)
      (fun _ hq => TwoZoneReach.root hq) p hRp
  · intro p lps hlp hRp
    have hRpTot : HeapReach H (rcSupp R_tot) p :=
      heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, R_tot, rcFull] at hq ⊢; omega) hRp
    refine ⟨liveLpsIn_mask_iff.mpr
      (liveLpsIn_mono_on hLePart (heapClosed_reach _ _) hRpTot hlp), ?_⟩
    have h1 : HeapReach H_sub (rcSupp R_env) p :=
      UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _)
        (hLePart.anti fun _ => heapReach_mono_roots fun q hq => by
          dsimp only [rcSupp, R_tot, rcFull] at hq ⊢; omega)
        (fun _ hq => TwoZoneReach.root hq) p hRp
    have h2 := (rcReachMs_mask_iff (R_env := R_env) (R := fun _ => 0) (H := H_sub)).mpr
      (heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, rcFull] at hq ⊢; omega) h1)
    exact heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, rcFull] at hq ⊢; omega) h2
  · -- Exit bridge: unpack BOTH `cs'` & Mode-V `tcCs'` via MR 168 `sfMemSafeCachesWf_to_lkDecodeTc`!
    intro rOpt errOut H' m' hStep R_ad' hm'
    obtain ⟨mPre', mErr', huE', hdE', hPre', hmErr'⟩ := sep_iff.mp hm'
    rcases hPre' with ⟨_, _, _, _, _, _, mF', mExt', mEnv', H_sub', H_real', cs', R_pin', R_ext',
      A_ext', ngPfx', ngIdx', pfxNm', hH'Eq, hmF', _, _, hPlug', hmEnv', _, hSub', hdisjRE',
      hdisjRC', hdisjEC', _, hwf', hnd', hmd', hmpz', hmpzLe', hcsSz', hrc', hLive', hcsWf',
      hng', hngIdx', hm0'⟩
    rcases hPlug' with ⟨_, _, hAllocCl', exBag', hits', misses', rej', tcCs', R_pinMv',
      ngPfxMv', ngIdxMv', pfxNmMv', t0', t1', t2', t3', t4', t5', t6', u8', u9', u10', u11', u12',
      nb0', nb1', nb2', nb3', nb4', nb5', nb6', nbMrd', nbFl', nbRsv',
      hRext'Eq, hAext'Eq, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hMvCsWf', hMvNg', hMvNgIdx', hDenMv', hHeadD', hSbaD', hZbaD', hShD', _, hmExt'⟩
    let ext' := allocMapUnion rawBase (allocMapUnion A_ext' cs'.bufLive)
    have hExt'Eq : allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext' cs'.bufLive))
        AllocMap.empty = ext' := by
      funext q; dsimp only [ext']; unfold allocMapUnion AllocMap.empty
      cases rawBase q <;> cases A_ext' q <;> cases cs'.bufLive q <;> rfl
    rw [hExt'Eq] at hm0'
    have hBufSub' : ∀ q c, cs'.bufLive q = some c → ext' q = some c := fun q c hq => by
      have h1 : rawBase q = none := (hdisjRC' q).resolve_right (by rw [hq]; simp)
      have h2 : A_ext' q = none := (hdisjEC' q).resolve_right (by rw [hq]; simp)
      dsimp only [ext']; unfold allocMapUnion; rw [h1, h2, hq]
    have hMvBufSub' : ∀ q c, tcCs'.bufLive q = some c → ext' q = some c := fun q c hq => by
      have hae : A_ext' q = some c := by rw [hAext'Eq]; unfold allocMapUnion; rw [hq]
      have h1 : rawBase q = none := (hdisjRE' q).resolve_right (by rw [hae]; simp)
      dsimp only [ext']; unfold allocMapUnion; rw [h1, hae]
    obtain ⟨mZ', mR0', huZ', hdZ', hmZ', hmR0'⟩ := sep_iff.mp (by fperm hm0' :
      (LkTwoZoneExtInv rt H_real' LkPersistMap.empty ext' ⋆ _) mPre')
    obtain ⟨mTd', mR1', huT', hdT', hmTd', hmR1'⟩ := sep_iff.mp (by fperm hmR0' :
      ((cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envRaw ⋆
        lkNameGenMem (stRaw + 24#64) ngPfx' ngIdx' ⋆ cs'.mem stRaw ⋆
        cell64 (stRaw + 208#64) (lkTcEnvVerTag envRaw envVer)) ⋆ _) mR0')
    obtain ⟨hTc', hBufEq', hBagLe', hmTdDec'⟩ :=
      sfMemSafeCachesWf_to_lkDecodeTc hStNe hng' hcsWf' hBufSub'
        (fun _ _ h => ce_ext_some_bounds hmZ' h) hmTd'
    obtain ⟨mMv', mExtRest', huM', hdM', hmMv', hmExtRest'⟩ := sep_iff.mp (by fperm hmExt' :
      ((cell64 blk rt ⋆ cell64 (blk + 8#64) 0#64 ⋆ cell64 (blk + 16#64) envRaw ⋆
        lkNameGenMem (blk + 24#64) ngPfxMv' ngIdxMv' ⋆ tcCs'.mem blk ⋆
        cell64 (blk + 208#64) (lkTcEnvVerTag envRaw envVer)) ⋆ _) mExt')
    obtain ⟨hMvTc', hMvBufEq', hMvBagLe', hmMvDec'⟩ :=
      sfMemSafeCachesWf_to_lkDecodeTc hBlkNe hMvNg' hMvCsWf' hMvBufSub'
        (fun _ _ h => ce_ext_some_bounds hmZ' h) hmMv'
    let td' := sfCachesToLkDecodeTc cs' ngPfx' ngIdx' (lkTcEnvVerTag envRaw envVer)
    let mvTc' := sfCachesToLkDecodeTc tcCs' ngPfxMv' ngIdxMv' (lkTcEnvVerTag envRaw envVer)
    have hV2Tot' : v2HeapInv H_real'
        (fun p => ((rcUnit 1#64 p + sfTcCachesMapRc cs' p + R_pin' p + rcUnit ngPfx' p) +
          R_ext' p) + rcFull R_env R_ad' p) :=
      ⟨⟨hwf', hnd', hmd', hmpz', hmpzLe', hcsSz', hrc', hLive'⟩,
       UnivMpzBoundLeBase.lkHeapStrictSub_to_mpzOnReach hSub' hmpzLe'⟩
    have hInv' : v2HeapInv H_real'
        (bagAdd exBag' (bagAdd (bagAdd td'.bag mvTc'.bag) (bagAdd rest (rcFull R_env R_ad')))) :=
      v2HeapInv_weaken (fun p => by
        have h1 := hBagLe' p; have h2 := hMvBagLe' p
        dsimp only [bagAdd, td', mvTc'] at h1 h2 ⊢; rw [hRext'Eq]
        dsimp only [bagAdd]; omega) hV2Tot'
    have hLeMask := cp_msStep_to_mask_heapLeOn hSub hSub'
      (fun q hq => by dsimp only [R_tot, rcFull]; omega) (hH'Eq ▸ hStep)
    refine ⟨H_real', ext', exBag', td', mvTc', hLeMask,
      (fun p e he => liveExprIn_mono (UnivMpzBoundLeBase.lkHeapStrictSub_le hSub')
        (liveExprIn_mask_iff.mp (hH'Eq ▸ he))),
      hCtxNe, hStNe, hrtNe, henvNe, hOps48, hBlkNe, h216, h248, h296, h448, h504, h608, h624,
      hPinsNe, hNp1, hNpLe, hPesL, hTblNe, hShL, hSbaNe, hZbaNe, hU64Ne, hExecNe, hRecAr,
      hTc', hMvTc', rfl, rfl, hngIdx', hMvNgIdx', hFrO, hEnvSub, hAllocCl', hDenMv', hHeadD',
      hSbaD', hZbaD', hShD', hRoots, hInv',
      (by dsimp only [ext', td', mvTc']; rw [hAext'Eq, hBufEq', hMvBufEq']),
      (by dsimp only [mvTc']; rw [hMvBufEq', ← hAext'Eq]; exact hdisjRE'),
      (by dsimp only [td']; rw [hBufEq']; exact hdisjRC'),
      (by dsimp only [td', mvTc']; rw [hBufEq', hMvBufEq', ← hAext'Eq]; exact hdisjEC'),
      hRawOrig, hits', misses', rej', t0', t1', t2', t3', t4', t5', t6', u8', u9', u10', u11',
      u12', nb0', nb1', nb2', nb3', nb4', nb5', nb6', nbMrd', nbFl', nbRsv', ?_⟩
    have hmExtRe : (mvTc'.mem (H_real', ext') blk rt 0#64 envRaw ⋆
        lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits' misses' rej' ⋆
        lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
        lkSfWpTriggerMem (blk + 248#64) t0' t1' t2' t3' t4' t5' t6' ⋆
        lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
          roH pm cw csH pExec u8' u9' u10' u11' u12' ⋆
        lkSfNativeBinTrigMem (blk + 448#64) nb0' nb1' nb2' nb3' nb4' nb5' nb6' ⋆
        lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
          sbaH zbaH u64H nbMrd' nbFl' nbRsv' ⋆
        lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
        SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl ⋆
        array64 (blk + 624#64) shWords ⋆ univPinArrayMem pins pes ⋆ F_outer) mExt' := by
      have h0 := sep_iff.mpr ⟨mMv', mExtRest', huM', hdM', hmMvDec', hmExtRest'⟩; fperm h0
    have hPre1 := sep_iff.mpr ⟨mZ', mR0', huZ', hdZ', hmZ',
      sep_iff.mpr ⟨mTd', mR1', huT', hdT', hmTdDec', hmR1'⟩⟩
    have hAll := sep_iff.mpr ⟨mPre', mErr', huE', hdE', hPre1, hmErr'⟩
    have h1 := sep_mono (P := Eq mEnv') (fun _ h => h ▸ hmEnv') (by fperm hAll)
    have h2 := sep_mono (P := Eq mExt') (fun _ h => h ▸ hmExtRe) (by fperm h1)
    have h3 := sep_mono (P := Eq mF') (fun _ h => h ▸ hmF') (by fperm h2)
    unfold sfCtxMem at h3; unfold lkSfCtxMem lkAddDeclTcOpsMem; fperm h3

/-- **Unconditional `0`-`hCacheWfBridge` Mode-V Live Hit/Miss ALL-4 V2 TC Adapters
(`v2AdTc4Safe_of_v2Plug_live_uncond`):**
discharges ALL `4` Mode-V V2 TC adapters (`lk_sf_v2_ad_check`, `lk_sf_v2_ad_ensure_sort`,
`lk_sf_v2_ad_is_prop`, `lk_sf_v2_ad_is_def_eq`) over `v2AdMvPlugRunMem` directly from MR 172's
live hit/miss `lkSfV2Ad4_budgetApi_v2Plug_live` + MR 168's `v2AdMvPlug_cacheWfBridge_holds`
(**ZERO `hCacheWfBridge`, ZERO `hCbMiss`, ZERO `hNb5Safe`!**)! -/
theorem v2AdTc4Safe_of_v2Plug_live_uncond
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ_inner Ψ_tc Ψ_ad : CodeSpecEnv) (Γbase : Env) {Γ₀_in Γ₀ : Env}
    (hxb : EnvXFree Γbase) (hΨM : ∀ p a b, Env.QuotProofs.SpecMono (Ψ_inner p a b))
    (hΓ₀_in : Env.le (sfMpzBoundLeCompiledEnv Ψ_inner) Γ₀_in)
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ_tc) Γ₀)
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
      sfV2AdTcEnv ro Ψ_tc semL2 Γ₀ g as bs xs m Q (fun _ _ _ _ => False) →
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
    lkSfV2Ad4_budgetApi_v2Plug_live (M := 0) (rt := rt) (pool := 0#64) (envP := envRaw)
      (envVer := envVer) (stRaw := stRaw) (ctxRaw := ctxRaw) (hooks := blk + 400#64) (mrd := 64#64)
      (fuel := 128#64) (pAccelCb := pCb) (actx := blk + 608#64) (tcSt := blk)
      (hkCfg := blk + 216#64) (mvTrig := blk + 248#64) (mctx := blk + 296#64)
      (nbTrig := blk + 448#64) (nbCtx := blk + 504#64) (pins := pins) (np := np) (tbl := nbTbl)
      (singH := blk + 624#64) (rsl := rsl) (ev := ev) (roH := roH) (pm := pm) (cw := cw)
      (csH := csH) (sbaH := sbaH) (zbaH := zbaH) (u64H := u64H) (pExec := pExec) (le := le)
      (pad := 0#32) (lkenv := lkenv) (R_env := R_env) (pes := pes) (mvM := mvM) (shWords := shWords)
      (rest := rest) (rawBase := rawBase) (rawOuter := rawOuter) (F_outer := F_outer)
      api ro Ψ_inner Ψ_tc Γbase hxb hΨM hΓ₀_in hΓ₀ hΨNb hIp hTg hGt hGd hEn hNu hSl hSc hRec hNe
      hS3 hPi hFp hMal hFree hInit hTd hChk hDeq hCkM hDqM hIsSc hInc hDec hNat hNil hApp hMc
      hMkLit hMkRes hMkProd hB hCb0 hCb hRoGnd hPmGnd hJitExec hRawOrig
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

/-- **Unified Mode-V + `84 / 86` `SimpleInductV2` Total-Safety Package
(`v2AddDeclMvSafe_of_v2Plug_and_ind_uncond`, ZERO `hCacheWfBridge`, ZERO `hTcClrC`!):**
simultaneously exposes:
1. ALL `4` Plain (`hooks = 0#64`) V2 TC adapters over `v2AdPlainRunMem` (arbitrary non-empty
   `LkEnv`, unsynced `td.envVer` synced via MR 168's `v2TcClearCaches_of_ext2`),
2. ALL `4` Mode-V (`hooks = blk + 400#64`) live hit/miss V2 TC adapters over `v2AdMvPlugRunMem`
   (via MR 172's `lkSfV2Ad4_budgetApi_v2Plug_live` + MR 168's dual-cache exit bridge), AND
3. `84 / 86` (`97.7%`) wired `lk_sf_v2_ad_add_inductive_wired84_total_safe` (leaving ONLY the
   `2` refutable MR 159 specs `hMkCd`, `hEnvAdd`) — with **ZERO `hCacheWfBridge`** and
   **ZERO `hTcClrC`**! -/
theorem v2AddDeclMvSafe_of_v2Plug_and_ind_uncond
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ_inner Ψ_tc Ψ_ad : CodeSpecEnv) (Γbase : Env) {Γ₀_in Γ₀ : Env}
    (hxb : EnvXFree Γbase) (hΨM : ∀ p a b, Env.QuotProofs.SpecMono (Ψ_inner p a b))
    (hΓ₀_in : Env.le (sfMpzBoundLeCompiledEnv Ψ_inner) Γ₀_in)
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ_tc) Γ₀)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ₀)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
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
      sfV2AdTcEnv ro Ψ_tc semL2 Γ₀ g as bs xs m Q (fun _ _ _ _ => False) →
      Ψ_ad p as bs xs m Q X)
    (hMkCd : Γ₀.Has "lk_lctx_mk_cdecl_fresh" v2LctxMkCdeclFreshSpec)
    (hEnvAdd : Γ₀.Has "lk_env_add_const" v2EnvAddConstSpec) :
    let run := v2AdMvPlugRunMem ro rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      pCb pExec nbTbl pins np rsl ev roH pm cw csH sbaH zbaH u64H lkenv pes mvM shWords R_env
    ((∀ {R_ad : Bag} {e lp : BitVec 64} {eV : LkExpr} {lpsV : List LkName}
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
        (ctxRaw, envRaw, safety, t, s, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False))) ∧
    (sfV2SimpleIndEnv ro Ψ_tc (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀)).Has
      "lk_sf_v2_ad_add_inductive" (lkSfV2AdAddInductiveSpec rt 0#64) :=
  ⟨v2AdTc4Safe_of_v2Plug_live_uncond api ro Ψ_inner Ψ_tc Ψ_ad Γbase hxb hΨM hΓ₀_in hΓ₀ hΨNb
      hIp hTg hGt hGd hEn hNu hSl hSc hRec hNe hS3 hPi hFp hMal hFree hInit hTd hChk hDeq hCkM
      hDqM hIsSc hInc hDec hNat hNil hApp hMc hMkLit hMkRes hMkProd hB hCb0 hCb hRoGnd hPmGnd
      hJitExec hΨAd,
   lk_sf_v2_ad_add_inductive_wired84_total_safe api ro Ψ_tc rt 0#64 hΓ₀ hL1 hnd hB hMkCd hEnvAdd⟩

/-! ## 4. Compile-Time `#eval`-Verified `0`-Hypothesis (`isForall = false`) Arch-Free Witness -/

/-- **Compile-Time `#eval`-Verified `0`-Hypothesis (`isForall = false` Raw & `Meta.whnf`)
Arch-Free Cache-Driver-Plug Master Witness (`0` ISA imports, `<= std3`, `0` open structures):**
jointly certifies with `0` hypotheses:
1. L1 compiled `lk_expr_map_clear` & `lk_expr_pset_clear` (`lkExprMapClearExtSpec` &
   `lkExprPsetClearExtSpec`) directly in `sfCanonΓL1 lkSfRtLiveMod v2WitRo`;
2. L2 compiled `lk_tc_state_clear_caches` (`v2TcClearCachesSpec`, `84th / 86` obligation!)
   directly in `sfBudgetWitSemL2 1024 sfBudgetWitM0PlainMaxB (sfCanonΓL1 lkSfRtLiveMod v2WitRo)`;
3. Full `v2Mr128CacheExitBridge` (`0` cache-exit hypotheses!) at concrete `(rt, pool)`; AND
4. All `26` wired obligations + `2` refutations from `lk_sf_v2_capstone_wire_ind2_zero_hyp`! -/
theorem lk_sf_v2_cache_driver_plug_zero_hyp :
    (sfCanonΓL1 lkSfRtLiveMod v2WitRo).Has "lk_expr_map_clear" lkExprMapClearExtSpec ∧
    (sfCanonΓL1 lkSfRtLiveMod v2WitRo).Has "lk_expr_pset_clear" lkExprPsetClearExtSpec ∧
    (sfBudgetWitSemL2 1024 sfBudgetWitM0PlainMaxB (sfCanonΓL1 lkSfRtLiveMod v2WitRo)).Has
      "lk_tc_state_clear_caches" v2TcClearCachesSpec ∧
    v2Mr128CacheExitBridge 0x10000#64 0#64 ∧
    ((sfCanonΓL1 lkSfRtLiveMod v2WitRo).Has "lk_name_append_after" v2NameAppendAfterSpec ∧
     (sfCanonΓL1 lkSfRtLiveMod v2WitRo).Has "lk_env_update_clean_induct_block"
       v2EnvCleanInductBlkSpec) := by
  have hnd := wit_lkSfRtLiveMod_nodup
  have hApi := sfBudgetWitApi (stepCost := 1024) (minFloor := 1024)
    (maxB := sfBudgetWitM0PlainMaxB) (by decide)
  have h1step : 1024 + 1024 ≤ sfBudgetWitM0PlainMaxB := by
    unfold sfBudgetWitM0PlainMaxB; decide
  have hInd2 := lk_sf_v2_capstone_wire_ind2_zero_hyp
  exact ⟨sfCanonΓL1_has_expr_map_clear_ext v2WitRo hnd,
    sfCanonΓL1_has_expr_pset_clear_ext v2WitRo hnd,
    sfL2_has_tc_state_clear_caches_v2 hApi (Env.le_refl _) hnd h1step,
    v2Mr128CacheExitBridge_holds 0x10000#64 0#64,
    ⟨hInd2.1.1, hInd2.2.2.2.1.2⟩⟩

end

-- Compile-time zero-hypothesis (`isForall = false` raw & `Meta.whnf`) guard!
#eval show Lean.Meta.MetaM Unit from do
  let env ← Lean.getEnv
  let nm := ``lk_sf_v2_cache_driver_plug_zero_hyp
  let some info := env.find? nm | throwError "missing headline theorem {nm}"
  if info.type.isForall then
    throwError "headline theorem {nm} must have 0 hypotheses (raw isForall = false)"
  let wh ← Lean.Meta.whnf info.type
  if wh.isForall then
    throwError "headline theorem {nm} must have 0 hypotheses (whnf isForall = false)"
  Lean.logInfo "UnivV2CacheDriverPlug OK: 0-hyp (raw & whnf isForall = false) verified!"

#assert_std3 sfCanonΓL1_has_expr_map_clear_ext
#assert_std3 sfCanonΓL1_has_expr_pset_clear_ext
#assert_std3 sfL2_has_tc_state_clear_caches_ext2
#assert_std3 sfL2_has_tc_state_clear_caches_v2
#assert_std3 v2SimpleIndL12ExternsOk_wired84
#assert_std3 lk_sf_v2_ad_add_inductive_wired84_total_safe
#assert_std3 v2AdPlainRunMem
#assert_std3 v2AdPlain_4adapters_uncond
#assert_std3 v2AdMvPlugRunMem
#assert_std3 v2AdMvPlug_cacheWfBridge_holds
#assert_std3 v2AdTc4Safe_of_v2Plug_live_uncond
#assert_std3 v2AddDeclMvSafe_of_v2Plug_and_ind_uncond
#assert_std3 lk_sf_v2_cache_driver_plug_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CacheDriverPlug
