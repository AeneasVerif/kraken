/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GrandFusionAll
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GrandFusionLoop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverLoop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepGates
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndTotalSafeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpModeV
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeDec
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Grand Fusion — Aligned Mode-V Loop Base Helpers
(`SingleFile/UnivV2GrandFusionAlignBase`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

Base memory, framing, and teardown helpers for `UnivV2GrandFusionAlignLoop`:
- `gfa_safeAtDecls`: lifts `v2CheckStd3DeclSoundSpec` + `v2EnvAddDeclNonIndSpec` onto the
  aligned `lk_sf_v2_check_decl_hooks` prefix inside `lkSfV2AdPostPreDeclsHooks`;
- `gfa_sfEnvLiveCore_to_loopInv`, `gfa_twoZoneExt_emptyEnv_to_loopInv`: bridges `SfEnvLiveCore`
  and empty `LkTwoZoneExtInv` into `SfDeclLoopInvCastB`;
- `gfa_cell64_of_region8`, `gfa_array64_of_region`, `gfa_region416_to_mvBlkMid`,
  `gfa_mvBlkMid_to_region416`, `gfa_array64_get_cell`, `gfa_mpzClosed_anti`,
  `gfa_split_tcBufs`, `gfa_decls_pos`, `gfa_blk_add_ne0`, `gfa_env_mem_erase`,
  `gfa_mvBlk_out_add_slack`, `gfa_mvBlk_out_drop_slack`, `gfa_env_es_mem`,
  `gfa_tc_not_buf_of`, `gfa_tc_base_not_buf`, `gfa_out_same_dom`, `gfa_mvBlk_init_roDisj`,
  `gfa_decls_free_st`, `gfa_decls_after_loop`: Mode-V block framing, RO-disjointness, and
  post-loop teardown helpers!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GrandFusionAlignBase

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.AddDecl Env.AddDeclProofs Env.DeclCicBridge
open Env.QuotProofs (SpecMono lkCps)
open TypeChecker.Spec
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore
open Kernel KernelV2 SimpleInductV2 Wp Wp2 KissatWitness NativeBinCb NativeBinMulti NativeBinWpCore
  NativeBinWp
open FullWpCanon FullWpDecode FullWpBadHdr FullWpL1Check FullWpL1Env FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeBridgeWpBase UnivDecodeHelpersWp UnivDecodeHelpersWp7
  UnivDecodeHelpersWp8
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaDriverWpModeV
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop
open UnivAddDeclOwned (SfEnvLiveCore lkEnvLiveMemWf sfEnvLiveCore_to_liveHeap_envWf
  lkEnvLiveMemWf_to_lkEnvLiveMem)
open UnivDeclStepTotalSafeDec (heapReach_mono_roots lkHeapLeOn_reach_trans)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_free_buf)
open UnivTcWhnfDeepWpBase (rcSupp)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivTcFullCicBase UnivTcFullCicCastEnv
open UnivSingleFileDeclLoop (SfDeclLoopInvCastB sfDeclLoopInvCastB_empty)
open UnivV2AccelTcSafeBase (lkSfV2AccelCtxMem)
open UnivV2AccelTcPlugRo (LkMpzAllocClosedOn lkMpzAllocClosedOn_mono)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_weaken)
open UnivV2SimpleIndSafeSpecs (v2TcCacheBufs v2ExtFramedSplit)
open UnivV2Std3GateWpTop (sfV2Std3GateEnv sfV2Std3GateFns)
open UnivV2DriverWpRo UnivV2DriverWpDeclStep
open UnivV2DriverWpLoop hiding lkSfV2AccelCtxMem
open UnivV2DriverBodyCloseChain
open UnivV2CapstoneSoundStepBase (lkSfV2AdPostPreDeclHooks lkSfV2AdPostPreDeclsHooks_eq_split)
open UnivV2LoopInvAlignState
open UnivV2LoopAlignPostLeavesGuard UnivV2LoopAlignPostLeavesStd3 UnivV2LoopAlignPostLeavesNonInd
open UnivV2LoopAlignDriverBase UnivV2LoopAlignDriverLoopStepBase UnivV2LoopAlignDriverLoopStep
open UnivV2LoopAlignDriverTopBase (dt_func_wpRoInd_le_of_callsOk)
open UnivV2QuotAndNonIndSoundDeclContains
open UnivV2GrandFusionAll UnivV2GrandFusionStd3Gate UnivV2GrandFusionLoop
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2GrandFusionAlignBase leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1

/-! ## 0. Private Helpers (Safe-at-Decls, `SfEnvLiveCore → SfDeclLoopInvCastB`, & Mode-V Layout) -/

private def gfaStd3L1Callees : List SigEntry :=
  [ ("lk_sf_env_find_local", [i64, i64, i64], [i64]), ("lk_is_scalar", [i64], [i32])
  , ("lk_obj_tag", [i64], [i32]), ("lk_ctor_get", [i64, i32], [i64])
  , ("lk_ctor_get_uint8", [i64, i32], [i32]), ("lk_dec", [i64, i64], [i32])
  , ("lk_decl_kind", [i64], [i32]), ("lk_decl_is_unsafe_induct", [i64], [i32])
  , ("lk_decl_induct_types", [i64], [i64]), ("lk_indtype_name", [i64], [i64])
  , ("lk_indtype_ctors", [i64], [i64]), ("lk_ctor_decl_name", [i64], [i64])
  , ("lk_sc_name_is_str1", [i64, i64, i64, i64], [i32])
  , ("lk_sc_name_is_str2", [i64, i64, i64, i64, i64, i64], [i32])
  , ("lk_sc_lvl_is_param", [i64, i64, i64], [i32]), ("lk_sc_expr_is_bvar", [i64, i64], [i32])
  , ("lk_sc_expr_is_sort_zero", [i64], [i32])
  , ("lk_sc_expr_is_const1_lvl", [i64, i64, i64, i64, i32, i64], [i32])
  , ("lk_sc_std_quot_tag", [i64], [i32]), ("lk_sc_check_canon_std3_axiom", [i64, i64], [i32]) ]

public theorem gfa_safeAtDecls (ro : RoState) (Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hL1Ro : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name"
      (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
        [lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name]
        "lk_v2_ind_mk_short_name" [i64, i64, i64] [i64]))
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" v2DeclDepthNoMDataSpec) :
    (foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclsHooks).Has "lk_sf_v2_check_decl_hooks"
      (lkSfV2CheckDeclHooksSpec ro v2DeclDepthNoMDataSpec v2CheckStd3DeclSpec
        c0MheapMallocSpec c0MheapFreeSpec (v2EnvAddDeclNonIndSpec Ψ_ad)) := by
  have hndRt := UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  have hS3W : ∀ xs m0 Q0 X0, v2CheckStd3DeclSpec xs m0 Q0 X0 →
      v2CheckStd3DeclSoundSpec xs m0 Q0 X0 := by
    rintro ⟨rt0, pl0, env0, dec0, ⟨⟩⟩ m0 Q0 X0 hs
    dsimp only [v2CheckStd3DeclSpec, v2CheckStd3DeclSoundSpec] at hs ⊢
    by_cases hbad : rt0 = 0#64 ∨ env0 = 0#64 ∨ dec0 = 0#64
    · rw [ite_eq_left hbad] at hs ⊢; exact hs
    · rw [ite_eq_right hbad] at hs ⊢
      rcases hs with ⟨H0, ext0, r0, ed0, d0, F0, h1, h2, h3, h4, h5, h6, h7⟩
      exact ⟨H0, ext0, r0, ed0, d0, F0, h1, h2, h3, h4, h5, h6,
        fun rc H' m' _ hnq hns _ hle hE hI hm' => h7 rc H' m' hnq hns hle hE hI hm'⟩
  have hFoldPrev : ∀ {Γ : Env} {fs : List Fn} {g : Sym} {as bs : List Ty} {S : Spec as bs},
      EnvXFree Γ → Γ.Has g S → g ∉ fs.map Fn.name → (foldFnEnv ro Ψ_ad Γ fs).Has g S := by
    intro Γ fs g as bs S hxf hG hnin
    induction fs generalizing Γ with
    | nil => exact fun xs m Q X hs => hxf _ _ _ _ _ _ _ _ (hG xs m Q X hs)
    | cons f fs ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at hnin
      exact ih (extendFnEnv_xFree ro Ψ_ad Γ f)
        (fun xs m Q X hs => by
          dsimp only [extendFnEnv]; rw [ite_eq_right hnin.1]
          exact hxf _ _ _ _ _ _ _ _ (hG xs m Q X hs)) hnin.2
  have hL1xFree : EnvXFree (sfCanonΓL1 lkSfRtLiveMod ro) := by
    unfold sfCanonΓL1; exact foldFnEnv_xFree _ _ _ _
  let preStd3 := lkAddDecl_fns ++ lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns ++ lkSfV2NbRoAccessor_fns
  let ΓpreStd3 := foldFnEnv ro Ψ_ad Γ0 preStd3
  have hShortPre : ΓpreStd3.Has "lk_v2_ind_mk_short_name"
      (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
        [lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name]
        "lk_v2_ind_mk_short_name" [i64, i64, i64] [i64]) :=
    hFoldPrev hxb hShortNm (by decide)
  have hS3 : (foldFnEnv ro Ψ_ad ΓpreStd3 lkSfV2Std3Src_fns).Has "lk_sf_v2_check_std3_decl"
      v2CheckStd3DeclSoundSpec := by
    let ΓL := sfCanonΓL1 lkSfRtLiveMod ro
    let ΓG := foldFnEnv ro sfBotCodeSpec ΓL lkSfV2GuardSrc_fns
    let ΓSG := foldFnEnv ro sfBotCodeSpec ΓG [lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name]
    have hStrWf : lk_v2_ind_mk_short_str.Wf :=
      lkSfV2SimpleInd_fns_wf lk_v2_ind_mk_short_str (by
        dsimp only [lkSfV2SimpleInd_fns, lkSfV2IndHelperSrc_fns]
        repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem
                     | exact List.mem_append_left _ _ | exact List.mem_append_right _ _)
    have hNmWf : lk_v2_ind_mk_short_name.Wf :=
      lkSfV2SimpleInd_fns_wf lk_v2_ind_mk_short_name (by
        dsimp only [lkSfV2SimpleInd_fns, lkSfV2IndHelperSrc_fns]
        repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem
                     | exact List.mem_append_left _ _ | exact List.mem_append_right _ _)
    have hStrLe : ∀ xs m Q X, extendFnEnv ro sfBotCodeSpec ΓG lk_v2_ind_mk_short_str
        "lk_v2_ind_mk_short_str" [i64, i64, i64] [i64] xs m Q X →
        extendFnEnv ro sfBotCodeSpec ΓL lk_v2_ind_mk_short_str
        "lk_v2_ind_mk_short_str" [i64, i64, i64] [i64] xs m Q X := by
      intro xs m Q X h; dsimp only [extendFnEnv] at h ⊢
      have hEqStr : "lk_v2_ind_mk_short_str" = lk_v2_ind_mk_short_str.name := rfl
      rw [ite_eq_left hEqStr] at h ⊢; obtain ⟨_, _, hw⟩ := h
      refine ⟨rfl, rfl, dt_func_wpRoInd_le_of_callsOk hStrWf
        (allowed := [("lk_alloc_string", [i64, i64, i64, i64], [i64])])
        (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl)) (fun g a b hm x m' P E hg => ?_)
        xs m Q _ hw⟩
      simp only [List.mem_singleton] at hm; rcases hm with ⟨rfl, rfl, rfl⟩
      dsimp only [ΓG] at hg
      rw [foldFnEnv_eq_of_not_mem (by decide : "lk_alloc_string" ∉ lkSfV2GuardSrc_fns.map Fn.name)]
        at hg
      exact hL1xFree _ _ _ _ _ _ _ _ hg
    have hNmLe : ∀ xs m Q X, ΓSG "lk_v2_ind_mk_short_name" [i64, i64, i64] [i64] xs m Q X →
        ΓpreStd3 "lk_v2_ind_mk_short_name" [i64, i64, i64] [i64] xs m Q X := by
      intro xs m Q X h; apply hShortPre xs m Q X
      dsimp only [ΓSG, foldFnEnv, extendFnEnv] at h ⊢
      have hEqNm : "lk_v2_ind_mk_short_name" = lk_v2_ind_mk_short_name.name := rfl
      rw [ite_eq_left hEqNm] at h ⊢; obtain ⟨_, _, hw⟩ := h
      refine ⟨rfl, rfl, dt_func_wpRoInd_le_of_callsOk hNmWf
        (allowed := [lk_v2_ind_mk_short_str.sig, ("lk_name_anon", [], [i64]),
          ("lk_name_mk_str", [i64, i64, i64], [i64])])
        (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl)) (fun g a b hm x m' P E hg => ?_)
        xs m Q _ hw⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact hStrLe x m' P E hg
      · dsimp only [extendFnEnv, ΓG] at hg ⊢
        rw [ite_eq_right (by decide : "lk_name_anon" ≠ lk_v2_ind_mk_short_str.name)] at hg ⊢
        rw [foldFnEnv_eq_of_not_mem (by decide : "lk_name_anon" ∉ lkSfV2GuardSrc_fns.map Fn.name)]
          at hg; exact hg
      · dsimp only [extendFnEnv, ΓG] at hg ⊢
        rw [ite_eq_right (by decide : "lk_name_mk_str" ≠ lk_v2_ind_mk_short_str.name)] at hg ⊢
        rw [foldFnEnv_eq_of_not_mem (by decide : "lk_name_mk_str" ∉ lkSfV2GuardSrc_fns.map Fn.name)]
          at hg; exact hg
    have hPreAgree : ∀ g a b,
        (g, a, b) ∈ gfaStd3L1Callees ++ [lk_v2_ind_mk_short_name.sig] →
        ∀ xs m P E, ΓSG g a b xs m P E → ΓpreStd3 g a b xs m P E := by
      intro g a b hm xs m P E hg
      rcases List.mem_append.mp hm with hmL | hmN
      · have hninG : g ∉ (lkSfV2GuardSrc_fns ++ [lk_v2_ind_mk_short_str,
            lk_v2_ind_mk_short_name]).map Fn.name := by
          intro hbad
          have hD : gfaStd3L1Callees.all (fun s =>
              !((lkSfV2GuardSrc_fns ++ [lk_v2_ind_mk_short_str,
                lk_v2_ind_mk_short_name]).map Fn.name).contains s.1) = true := by decide
          have h1 := List.all_eq_true.mp hD (g, a, b) hmL
          rw [Bool.not_eq_true', List.contains_iff_mem.mpr hbad] at h1; cases h1
        have hninP : g ∉ preStd3.map Fn.name := by
          intro hbad
          have hD : gfaStd3L1Callees.all (fun s =>
              !(preStd3.map Fn.name).contains s.1) = true := by decide
          have h1 := List.all_eq_true.mp hD (g, a, b) hmL
          rw [Bool.not_eq_true', List.contains_iff_mem.mpr hbad] at h1; cases h1
        have hEqG : ΓSG = foldFnEnv ro sfBotCodeSpec ΓL
            (lkSfV2GuardSrc_fns ++ [lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name]) := by
          dsimp only [ΓSG, ΓG]; rw [foldFnEnv_append ro sfBotCodeSpec hL1xFree]
        rw [hEqG, foldFnEnv_eq_of_not_mem hninG] at hg
        exact hFoldPrev hxb (fun x m' Q' X' h => hL1Ro _ _ _ x m' Q' X' h) hninP
          xs m P E (hL1xFree g a b xs m P _ E hg)
      · simp only [List.mem_singleton] at hmN; rcases hmN with ⟨rfl, rfl, rfl⟩
        exact hNmLe xs m P E hg
    have hStep1 : ∀ (allowed : List SigEntry) (f : Fn) (Γ1 Γ2 : Env),
        f.Wf → f.callsOk allowed [] →
        (∀ g a b, (g, a, b) ∈ allowed → ∀ xs m P E, Γ1 g a b xs m P E → Γ2 g a b xs m P E) →
        ∀ g a b, (g, a, b) ∈ f.sig :: allowed →
          ∀ xs m P E, extendFnEnv ro sfBotCodeSpec Γ1 f g a b xs m P E →
            extendFnEnv ro Ψ_ad Γ2 f g a b xs m P E := by
      intro allowed f Γ1 Γ2 hwf hc hA g a b hm xs m P E hg
      by_cases hgf : g = f.name
      · subst hgf; dsimp only [extendFnEnv] at hg ⊢; rw [ite_eq_left rfl] at hg ⊢
        obtain ⟨rfl, rfl, hw⟩ := hg
        exact ⟨rfl, rfl, dt_func_wpRoInd_le_of_callsOk hwf hc hA xs m P _ hw⟩
      · dsimp only [extendFnEnv] at hg ⊢; rw [ite_eq_right hgf] at hg ⊢
        rcases List.mem_cons.mp hm with hEq | hIn
        · exact absurd (congrArg Prod.fst hEq) hgf
        · exact hA g a b hIn xs m P _ hg
    let A0 := gfaStd3L1Callees ++ [lk_v2_ind_mk_short_name.sig]
    have h1 := hStep1 A0 lk_sf_v2_env_has_canon_eq ΓSG ΓpreStd3
      (lkSfV2Std3Src_fns_wf _ (by simp [lkSfV2Std3Src_fns]))
      (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl)) hPreAgree
    have h2 := hStep1 _ lk_sf_v2_env_has_canon_iff _ _
      (lkSfV2Std3Src_fns_wf _ (by simp [lkSfV2Std3Src_fns]))
      (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl)) h1
    have h3 := hStep1 _ lk_sf_v2_env_has_canon_nonempty _ _
      (lkSfV2Std3Src_fns_wf _ (by simp [lkSfV2Std3Src_fns]))
      (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl)) h2
    have h4 := hStep1 _ lk_sf_v2_env_has_canon_quot_types _ _
      (lkSfV2Std3Src_fns_wf _ (by simp [lkSfV2Std3Src_fns]))
      (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl)) h3
    have h5 := hStep1 _ lk_sf_v2_check_std3_decl _ _
      (lkSfV2Std3Src_fns_wf _ (by simp [lkSfV2Std3Src_fns]))
      (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl)) h4
    intro xs m Q X hs
    have hGate := sfV2Std3GateEnv_has_v2_check_std3_decl_sound ro sfBotCodeSpec hndRt xs m Q X hs
    have hGateEq : sfV2Std3GateEnv ro sfBotCodeSpec =
        foldFnEnv ro sfBotCodeSpec ΓSG lkSfV2Std3Src_fns := by
      unfold sfV2Std3GateEnv sfV2Std3GateFns; dsimp only [ΓSG, ΓG, ΓL]
      rw [foldFnEnv_append ro sfBotCodeSpec hL1xFree, foldFnEnv_append ro sfBotCodeSpec hL1xFree]
    rw [hGateEq] at hGate
    exact h5 "lk_sf_v2_check_std3_decl" [i64, i64, i64, i64] [i32] (List.mem_cons_self)
      xs m Q X hGate
  let ΓpreDH := foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks
  have hS3Pre : ΓpreDH.Has "lk_sf_v2_check_std3_decl" v2CheckStd3DeclSpec := by
    intro xs m Q X hs
    have hSp : lkSfV2AdPostPreDeclHooks = preStd3 ++ lkSfV2Std3Src_fns ++ [lk_sf_v2_accel_cb] :=
      rfl
    dsimp only [ΓpreDH]; rw [hSp, foldFnEnv_append ro Ψ_ad hxb, foldFnEnv_append ro Ψ_ad hxb]
    exact hFoldPrev (fs := [lk_sf_v2_accel_cb]) (foldFnEnv_xFree _ _ _ _) hS3 (by decide)
      xs m Q X (hS3W xs m Q X hs)
  have hAdPre : ΓpreDH.Has "lk_env_add_decl" (v2EnvAddDeclNonIndSpec Ψ_ad) := by
    have hSp : lkSfV2AdPostPreDeclHooks =
        lkAddDecl_fns ++ (lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns ++ lkSfV2NbRoAccessor_fns ++
          lkSfV2Std3Src_fns ++ [lk_sf_v2_accel_cb]) := by
      dsimp only [lkSfV2AdPostPreDeclHooks]; simp only [List.append_assoc]
    dsimp only [ΓpreDH]; rw [hSp, foldFnEnv_append ro Ψ_ad hxb]
    exact hFoldPrev (foldFnEnv_xFree _ _ _ _) (v2AdPost_has_env_add_decl_v2 ro Ψ_ad hxb hL1)
      (by decide)
  have hGdPre : ΓpreDH.Has "lk_sf_v2_decl_depth_no_mdata" v2DeclDepthNoMDataSpec :=
    hFoldPrev hxb hGd (by decide)
  have hMalPre : ΓpreDH.Has "c0_mheap_malloc" c0MheapMallocSpec :=
    hFoldPrev hxb (fun x m Q X h => hL1 _ _ _ x m Q X
      (FullWpBadHdr.sfCanonΓL1_has_mheap_malloc RoState.empty hndRt x m Q X h)) (by decide)
  have hFreePre : ΓpreDH.Has "c0_mheap_free" c0MheapFreeSpec :=
    hFoldPrev hxb (fun x m Q X h => hL1 _ _ _ x m Q X
      (FullWpBadHdr.sfCanonΓL1_has_mheap_free RoState.empty hndRt x m Q X h)) (by decide)
  have hDeclM := lkSfV2CheckDeclHooksSpec_mono (ro := ro) v2DeclDepthNoMDataSpec_mono
    v2CheckStd3DeclSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    (v2EnvAddDeclNonIndSpec_mono (Ψ := Ψ_ad))
  have hExtSelf : ∀ {Γ : Env} {f : Fn} {S : Spec f.as f.rs}, SpecMono S →
      (∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
        Func.wpRoInd ro Γ Ψ_ad f.body xs m Q (fun _ _ _ _ => False)) →
      (extendFnEnv ro Ψ_ad Γ f).Has f.name S := fun {_ f _} hM hwp xs m Q X hs => by
    dsimp only [extendFnEnv]; rw [ite_eq_left rfl]
    exact ⟨rfl, rfl, wpRoInd_mono (fun _ _ hq => hq) (fun _ _ _ _ h => False.elim h) _ _
      (hwp xs m Q (hM xs m Q Q X (fun _ _ _ _ => False) hs fun _ _ hq => hq))⟩
  rw [lkSfV2AdPostPreDeclsHooks_eq_split, foldFnEnv_append ro Ψ_ad hxb]
  refine hFoldPrev (fs := [lk_sf_v2_check_decl]) (extendFnEnv_xFree _ _ _ _) ?_ (by decide)
  exact hExtSelf hDeclM fun xs m Q hs =>
    lk_sf_v2_check_decl_hooks_wp ro ΓpreDH Ψ_ad v2DeclDepthNoMDataSpec_mono
      v2CheckStd3DeclSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
      (v2EnvAddDeclNonIndSpec_mono (Ψ := Ψ_ad))
      hGdPre hS3Pre hMalPre hFreePre hAdPre xs m Q _ hs

public theorem gfa_sfEnvLiveCore_to_loopInv {rt envRaw : BitVec 64}
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {H : LkHeapMap} {F : Mem 64 → Prop} {m : Mem 64}
    (hwf : WFStd3CastB (fun k => k ≤ 8) budSub bud env oc)
    (htr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hal : EnvFreshAligned lkenv env) (hle : Spec.VEnv.empty.LE env)
    (hCore : (SfEnvLiveCore rt H envRaw lkenv ⋆ F) m) :
    SfDeclLoopInvCastB rt envRaw budSub bud oc lkenv env H m := by
  obtain ⟨F1, h1⟩ := sfEnvLiveCore_to_liveHeap_envWf hCore
  obtain ⟨mEnv, mRest, hu, hd, hEnvWf, hRest⟩ := sep_iff.mp (by fperm h1 :
    (lkEnvLiveMemWf H envRaw lkenv ⋆ (LkLiveHeapInvCore rt H ⋆ F1)) m)
  obtain ⟨F2, hEnvLive⟩ := lkEnvLiveMemWf_to_lkEnvLiveMem (F := emp) (by rw [sep_emp]; exact hEnvWf)
  have h2 : (LkLiveHeapInvCore rt H ⋆ lkEnvLiveMem H envRaw lkenv ⋆ (F2 ⋆ F1)) m := by
    have h0 := sep_iff.mpr ⟨mEnv, mRest, hu, hd, hEnvLive, hRest⟩; fperm h0
  exact ⟨hwf, htr, hal, hle, ⟨_, by fperm h1⟩, ⟨F2 ⋆ F1, h2⟩⟩

public theorem gfa_twoZoneExt_emptyEnv_to_loopInv {rt envRaw : BitVec 64} {H : LkHeapMap}
    {ext : AllocMap} {R : Mem 64 → Prop} {m : Mem 64}
    (henvNe : envRaw ≠ 0#64) (hCs : ∀ p o, H p = some o → LkObjCsSzWf o)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      LkDecodeEnvData.empty.mem (H, ext) envRaw ⋆ R) m) :
    SfDeclLoopInvCastB rt envRaw VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False) {}
      Spec.VEnv.empty H m := by
  have hTz : ∃ Ftz,
      (LkLiveHeapInvCore rt H ⋆ LkDecodeEnvData.empty.mem (H, ext) envRaw ⋆ Ftz) m := by
    obtain ⟨mZ, mRest, hu, hd, hZ, hRest⟩ := sep_iff.mp (by fperm hm :
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
        (LkDecodeEnvData.empty.mem (H, ext) envRaw ⋆ R)) m)
    obtain ⟨Fds, hCore⟩ := lkTwoZoneExt_to_liveHeapInvCore hCs hZ
    exact ⟨Fds ⋆ R, by have hAll := sep_iff.mpr ⟨mZ, mRest, hu, hd, hCore, hRest⟩; fperm hAll⟩
  obtain ⟨Ftz, hCore⟩ := hTz
  have hEmptyEnv : ∀ mE, LkDecodeEnvData.empty.mem (H, ext) envRaw mE →
      lkEnvLiveMem H envRaw {} mE := fun mE hE => by
    unfold LkDecodeEnvData.mem at hE; simp only [LkDecodeEnvData.empty] at hE
    refine ⟨henvNe, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 256#32, 0#32, [],
      by decide, rfl, rfl, (fun h => absurd rfl h), (fun _ h => by cases h),
      (fun _ _ h => by simp [LkEnv.find?] at h), ?_⟩
    rw [ite_eq_left rfl]; unfold lkEnvFullMem at hE; fperm hE.2.2
  have hmE := sep_mono (P := LkDecodeEnvData.empty.mem (H, ext) envRaw) hEmptyEnv (by fperm hCore)
  exact sfDeclLoopInvCastB_empty (by fperm hmE)

public theorem gfa_cell64_of_region8 {a : BitVec 64} {m : Mem 64} (h : region a 8 m) :
    ∃ v : BitVec 64, cell64 a v m := by
  obtain ⟨vs, hlen, hm⟩ := sf_region_split_u64s (base := a) (n := 1) (by decide)
    (R := emp) (by rw [sep_emp]; simpa using h)
  rcases vs with _ | ⟨v, _ | _⟩ <;> try (simp at hlen)
  simp only [array64_cons, array64_nil, sep_emp] at hm; exact ⟨v, hm⟩

public theorem gfa_array64_of_region {a : BitVec 64} (n : Nat) (hfit : n * 8 ≤ 2 ^ 64)
    {m : Mem 64} (h : region a (n * 8) m) :
    ∃ vs : List (BitVec 64), vs.length = n ∧ array64 a vs m := by
  obtain ⟨vs, hlen, hm⟩ := sf_region_split_u64s (base := a) (n := n) hfit (R := emp)
    (by rw [sep_emp]; exact h)
  rw [sep_emp] at hm; exact ⟨vs, hlen, hm⟩

public theorem gfa_region416_to_mvBlkMid {blk : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region (blk + 216#64) 416 ⋆ R) m) :
    ∃ (c0 c1 c2 c3 : BitVec 64) (t0 t1 : BitVec 32) (t2 t3 t4 t5 t6 : BitVec 64)
      (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 : BitVec 64)
      (nt0 nt1 nt2 nt3 nt4 nt5 nt6 : BitVec 64)
      (nc0 nc1 nc2 nc3 nc4 nc5 nc6 nc7 nc8 nc9 nc10 nc11 nc12 : BitVec 64)
      (a0 a1 sh0 : BitVec 64),
      (lkSfHookCfgMem (blk + 216#64) c0 c1 c2 c3 ⋆
       lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
       lkSfModeVCtxMem (blk + 296#64) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 ⋆
       region (blk + 400#64) 48 ⋆
       lkSfNativeBinTrigMem (blk + 448#64) nt0 nt1 nt2 nt3 nt4 nt5 nt6 ⋆
       lkSfNativeBinCtxMem (blk + 504#64)
         nc0 nc1 nc2 nc3 nc4 nc5 nc6 nc7 nc8 nc9 nc10 nc11 nc12 ⋆
       lkSfV2AccelCtxMem (blk + 608#64) a0 a1 ⋆ array64 (blk + 624#64) [sh0] ⋆ R) m := by
  have h1 := dl_region_split (p := blk + 216#64) (n1 := 32) (n2 := 384) (n := 416)
    (by decide) (by decide) hm
  rw [show blk + 216#64 + BitVec.ofNat 64 32 = blk + 248#64 by bv_omega] at h1
  have h2 := dl_region_split (p := blk + 248#64) (n1 := 48) (n2 := 336) (n := 384)
    (by decide) (by decide) (by fperm h1)
  rw [show blk + 248#64 + BitVec.ofNat 64 48 = blk + 296#64 by bv_omega] at h2
  have h3 := dl_region_split (p := blk + 296#64) (n1 := 104) (n2 := 232) (n := 336)
    (by decide) (by decide) (by fperm h2)
  rw [show blk + 296#64 + BitVec.ofNat 64 104 = blk + 400#64 by bv_omega] at h3
  have h4 := dl_region_split (p := blk + 400#64) (n1 := 48) (n2 := 184) (n := 232)
    (by decide) (by decide) (by fperm h3)
  rw [show blk + 400#64 + BitVec.ofNat 64 48 = blk + 448#64 by bv_omega] at h4
  have h5 := dl_region_split (p := blk + 448#64) (n1 := 56) (n2 := 128) (n := 184)
    (by decide) (by decide) (by fperm h4)
  rw [show blk + 448#64 + BitVec.ofNat 64 56 = blk + 504#64 by bv_omega] at h5
  have h6 := dl_region_split (p := blk + 504#64) (n1 := 104) (n2 := 24) (n := 128)
    (by decide) (by decide) (by fperm h5)
  rw [show blk + 504#64 + BitVec.ofNat 64 104 = blk + 608#64 by bv_omega] at h6
  have h7 := dl_region_split (p := blk + 608#64) (n1 := 16) (n2 := 8) (n := 24)
    (by decide) (by decide) (by fperm h6)
  rw [show blk + 608#64 + BitVec.ofNat 64 16 = blk + 624#64 by bv_omega] at h7
  obtain ⟨mCfg, mR1, hu1, hd1, hCfg, hR1⟩ :=
    sep_iff.mp (by fperm h7 : (region (blk + 216#64) 32 ⋆ _) m)
  obtain ⟨vc, hvcL, hvc⟩ := gfa_array64_of_region 4 (by decide) hCfg
  rcases vc with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | _⟩⟩⟩⟩ <;> try (simp at hvcL)
  obtain ⟨mTrg, mR2, hu2, hd2, hTrg, hR2⟩ :=
    sep_iff.mp (by fperm hR1 : (region (blk + 248#64) 48 ⋆ _) mR1)
  have hTrgSp := dl_region_split (p := blk + 248#64) (n1 := 4) (n2 := 44) (n := 48)
    (by decide) (by decide) (R := emp) (by rw [sep_emp]; exact hTrg)
  rw [show blk + 248#64 + BitVec.ofNat 64 4 = blk + 252#64 by bv_omega] at hTrgSp
  have hTrgSp2 := dl_region_split (p := blk + 252#64) (n1 := 4) (n2 := 40) (n := 44)
    (by decide) (by decide) (by fperm hTrgSp)
  rw [show blk + 252#64 + BitVec.ofNat 64 4 = blk + 256#64 by bv_omega] at hTrgSp2
  obtain ⟨mT0, mT12, huT0, hdT0, hT0, hT12⟩ := sep_iff.mp (by fperm hTrgSp2 :
    (region (blk + 248#64) 4 ⋆ (region (blk + 252#64) 4 ⋆ region (blk + 256#64) 40)) mTrg)
  obtain ⟨mT1, mT2, huT1, hdT1, hT1, hT2⟩ := sep_iff.mp hT12
  obtain ⟨t0, ht0⟩ := region_to_cell_bits (b := 4) hT0
  obtain ⟨t1, ht1⟩ := region_to_cell_bits (b := 4) hT1
  obtain ⟨vt, hvtL, hvt⟩ := gfa_array64_of_region 5 (by decide) hT2
  rcases vt with _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | ⟨t6, _ | _⟩⟩⟩⟩⟩ <;> try (simp at hvtL)
  obtain ⟨mMc, mR3, hu3, hd3, hMc, hR3⟩ :=
    sep_iff.mp (by fperm hR2 : (region (blk + 296#64) 104 ⋆ _) mR2)
  obtain ⟨vu, hvuL, hvu⟩ := gfa_array64_of_region 13 (by decide) hMc
  rcases vu with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | ⟨u5, _ | ⟨u6, _ | ⟨u7, _ | ⟨u8,
    _ | ⟨u9, _ | ⟨u10, _ | ⟨u11, _ | ⟨u12, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (simp at hvuL)
  obtain ⟨mNt, mR4, hu4, hd4, hNt, hR4⟩ :=
    sep_iff.mp (by fperm hR3 : (region (blk + 448#64) 56 ⋆ _) mR3)
  obtain ⟨vnt, hvntL, hvnt⟩ := gfa_array64_of_region 7 (by decide) hNt
  rcases vnt with _ | ⟨nt0, _ | ⟨nt1, _ | ⟨nt2, _ | ⟨nt3, _ | ⟨nt4, _ | ⟨nt5, _ | ⟨nt6,
    _ | _⟩⟩⟩⟩⟩⟩⟩ <;> try (simp at hvntL)
  obtain ⟨mNc, mR5, hu5, hd5, hNc, hR5⟩ :=
    sep_iff.mp (by fperm hR4 : (region (blk + 504#64) 104 ⋆ _) mR4)
  obtain ⟨vnc, hvncL, hvnc⟩ := gfa_array64_of_region 13 (by decide) hNc
  rcases vnc with _ | ⟨nc0, _ | ⟨nc1, _ | ⟨nc2, _ | ⟨nc3, _ | ⟨nc4, _ | ⟨nc5, _ | ⟨nc6, _ | ⟨nc7,
    _ | ⟨nc8, _ | ⟨nc9, _ | ⟨nc10, _ | ⟨nc11, _ | ⟨nc12, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (simp at hvncL)
  obtain ⟨mAc, mR6, hu6, hd6, hAc, hR6⟩ :=
    sep_iff.mp (by fperm hR5 : (region (blk + 608#64) 16 ⋆ _) mR5)
  obtain ⟨va, hvaL, hva⟩ := gfa_array64_of_region 2 (by decide) hAc
  rcases va with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;> try (simp at hvaL)
  obtain ⟨mSh, mR7, hu7, hd7, hSh, hR7⟩ :=
    sep_iff.mp (by fperm hR6 : (region (blk + 624#64) 8 ⋆ _) mR6)
  obtain ⟨sh0, hsh0⟩ := gfa_cell64_of_region8 hSh
  refine ⟨c0, c1, c2, c3, t0, t1, t2, t3, t4, t5, t6,
    u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, nt0, nt1, nt2, nt3, nt4, nt5, nt6,
    nc0, nc1, nc2, nc3, nc4, nc5, nc6, nc7, nc8, nc9, nc10, nc11, nc12, a0, a1, sh0, ?_⟩
  have hCfg' : lkSfHookCfgMem (blk + 216#64) c0 c1 c2 c3 mCfg := by
    unfold lkSfHookCfgMem; simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc,
      BitVec.reduceAdd] at hvc ⊢; fperm hvc
  have hTrg' : lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 mTrg := by
    have h0 :=
      sep_iff.mpr ⟨mT0, mT12, huT0, hdT0, ht0, sep_iff.mpr ⟨mT1, mT2, huT1, hdT1, ht1, hvt⟩⟩
    unfold lkSfWpTriggerMem; simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc,
      BitVec.reduceAdd] at h0 ⊢; fperm h0
  have hMc' : lkSfModeVCtxMem (blk + 296#64) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 mMc := by
    unfold lkSfModeVCtxMem; simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc,
      BitVec.reduceAdd] at hvu ⊢; fperm hvu
  have hNt' : lkSfNativeBinTrigMem (blk + 448#64) nt0 nt1 nt2 nt3 nt4 nt5 nt6 mNt := by
    unfold lkSfNativeBinTrigMem; simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc,
      BitVec.reduceAdd] at hvnt ⊢; fperm hvnt
  have hNc' : lkSfNativeBinCtxMem
    (blk + 504#64) nc0 nc1 nc2 nc3 nc4 nc5 nc6 nc7 nc8 nc9 nc10 nc11 nc12 mNc := by
    unfold lkSfNativeBinCtxMem; simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc,
      BitVec.reduceAdd] at hvnc ⊢; fperm hvnc
  have hAc' : lkSfV2AccelCtxMem (blk + 608#64) a0 a1 mAc := by
    unfold lkSfV2AccelCtxMem; simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc,
      BitVec.reduceAdd] at hva ⊢; fperm hva
  have hSh' : array64 (blk + 624#64) [sh0] mSh := by
    simpa [array64_cons, array64_nil, sep_emp] using hsh0
  exact by
    have hPack := sep_iff.mpr ⟨mCfg, mR1, hu1, hd1, hCfg', sep_iff.mpr ⟨mTrg, mR2, hu2, hd2, hTrg',
      sep_iff.mpr ⟨mMc, mR3, hu3, hd3, hMc', sep_iff.mpr ⟨mNt, mR4, hu4, hd4, hNt',
        sep_iff.mpr ⟨mNc, mR5, hu5, hd5, hNc', sep_iff.mpr ⟨mAc, mR6, hu6, hd6, hAc',
          sep_iff.mpr ⟨mSh, mR7, hu7, hd7, hSh', hR7⟩⟩⟩⟩⟩⟩⟩
    fperm hPack

public theorem gfa_mvBlkMid_to_region416 {blk pCb rsl ev pins np nbTbl csH pExec : BitVec 64}
    {hits misses rej : BitVec 64} {t0 t1 : BitVec 32}
    {t2 t3 t4 t5 t6 u8 u9 u10 u11 u12 nb0 nb1 nb2 nb3 nb4 nb5 nb6 nbMrd nbFl nbRsv : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej ⋆
      lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
      lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
      lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
        0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
      lkSfNativeBinTrigMem (blk + 448#64) nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
      lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
        0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
      lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
      array64 (blk + 624#64) [csH] ⋆ R) m) :
    (region (blk + 216#64) 416 ⋆ R) m := by
  have h1 := UnivArenaDriverWpModeV.lkSfModeVBlockMid_to_region184 (by fperm hm)
  have h2 := UnivArenaDriverWpModeV.lkAccelHooksMem_to_region48 (by fperm h1)
  have hArrReg : ∀ (p : BitVec 64) (xs : List (BitVec 64)) (m1 : Mem 64),
      xs.length * 8 ≤ 2 ^ 64 → array64 p xs m1 → region p (xs.length * 8) m1 :=
        fun p xs m1 hfit ha => by
    have := sf_array64_to_region (base := p) (vs := xs) hfit (R := emp) (by rw [sep_emp]; exact ha)
    rwa [sep_emp] at this
  have h3 := sep_mono (P := lkSfNativeBinTrigMem (blk + 448#64) nb0 nb1 nb2 nb3 nb4 nb5 nb6)
    (fun m1 hx => hArrReg (blk + 448#64) [nb0, nb1, nb2, nb3, nb4, nb5, nb6] m1 (by simp)
      (by unfold lkSfNativeBinTrigMem at hx
          simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc, BitVec.reduceAdd] at hx ⊢
          fperm hx)) (by fperm h2)
  have h4 := sep_mono (P := lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64
      (blk + 448#64) (blk + 624#64) 0#64 0#64 0#64 nbMrd nbFl nbRsv)
    (fun m1 hx => hArrReg (blk + 504#64) [blk, pins, np, nbTbl, 1#64, blk + 448#64, blk + 624#64,
      0#64, 0#64, 0#64, nbMrd, nbFl, nbRsv] m1 (by simp)
      (by unfold lkSfNativeBinCtxMem at hx
          simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc, BitVec.reduceAdd] at hx ⊢
          fperm hx)) (by fperm h3)
  have h5 := sep_mono (P := lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64))
    (fun m1 hx => hArrReg (blk + 608#64) [blk + 296#64, blk + 504#64] m1 (by simp)
      (by unfold lkSfV2AccelCtxMem at hx
          simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc, BitVec.reduceAdd] at hx ⊢
          fperm hx)) (by fperm h4)
  have h6 := sep_mono (P := array64 (blk + 624#64) [csH])
    (fun m1 hx => hArrReg (blk + 624#64) [csH] m1 (by simp) hx) (by fperm h5)
  have m232 := dl_reg_join (a := blk + 216#64) (n1 := 184) (n2 := 48) (by decide)
    (by rw [show blk + 216#64 + BitVec.ofNat 64 184 = blk + 400#64 by bv_omega]; fperm h6)
  have m288 := dl_reg_join (a := blk + 216#64) (n1 := 232) (n2 := 56) (by decide)
    (by rw [show blk + 216#64 + BitVec.ofNat 64 232 = blk + 448#64 by bv_omega]; fperm m232)
  have m392 := dl_reg_join (a := blk + 216#64) (n1 := 288) (n2 := 104) (by decide)
    (by rw [show blk + 216#64 + BitVec.ofNat 64 288 = blk + 504#64 by bv_omega]; fperm m288)
  have m408 := dl_reg_join (a := blk + 216#64) (n1 := 392) (n2 := 16) (by decide)
    (by rw [show blk + 216#64 + BitVec.ofNat 64 392 = blk + 608#64 by bv_omega]; fperm m392)
  have m416 := dl_reg_join (a := blk + 216#64) (n1 := 408) (n2 := 8) (by decide)
    (by rw [show blk + 216#64 + BitVec.ofNat 64 408 = blk + 624#64 by bv_omega]; fperm m408)
  fperm m416

public theorem gfa_array64_get_cell {base : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    (hi : i < xs.length) {R : Mem 64 → Prop} {m : Mem 64} (hm : (array64 base xs ⋆ R) m) :
    ∃ R', (cell64 (base + BitVec.ofNat 64 (i * 8)) (xs[i]'hi) ⋆ R') m := by
  induction xs generalizing base i R with
  | nil => simp at hi
  | cons x tl ih =>
    cases i with
    | zero =>
      simp only [Nat.zero_mul, BitVec.add_zero, List.getElem_cons_zero]
      simp only [array64_cons] at hm; exact ⟨_, by fperm hm⟩
    | succ k =>
      simp only [array64_cons] at hm
      obtain ⟨R', hR'⟩ := ih (base := base + 8#64) (R := cell64 base x ⋆ R)
        (Nat.lt_of_succ_lt_succ hi) (by fperm hm)
      refine ⟨R', ?_⟩
      simpa [show base + 8#64 + BitVec.ofNat 64 (k * 8) = base + BitVec.ofNat 64 ((k + 1) * 8)
        by bv_omega] using hR'

public theorem gfa_mpzClosed_anti {H : LkHeapMap} {S1 S2 : BitVec 64 → Prop}
    (hSub : ∀ q, S1 q → S2 q) (hCl : LkMpzAllocClosedOn H S2) : LkMpzAllocClosedOn H S1 := by
  rcases hCl with ⟨Sok, _, hObj, hRoot⟩
  refine ⟨fun p => Sok p ∧ HeapReach H S1 p, fun _ hp => hp.2, fun p hp => ?_, fun r hr => ?_⟩
  · obtain ⟨o, hHo, hMpz, hEd⟩ := hObj p hp.1
    refine ⟨o, hHo, hMpz, fun q hq => ?_⟩
    rcases hEd q hq with rfl | hsc | hSok
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hsc)
    · exact Or.inr (Or.inr ⟨hSok, TwoZoneReach.step hp.2 hq⟩)
  · rcases hRoot r (hSub r hr) with rfl | hsc | hSok
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hsc)
    · exact Or.inr (Or.inr ⟨hSok, TwoZoneReach.root hr⟩)

public theorem gfa_split_tcBufs {ext : AllocMap} {td : LkDecodeTcStateData} {H : LkHeapMap}
    {rt stRaw envRaw : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ R) m) :
    let extRest : AllocMap := fun q => if (v2TcCacheBufs td q).isSome then none else ext q
    ext = allocMapUnion (v2TcCacheBufs td) extRest ∧
    (∀ p, v2TcCacheBufs td p = none ∨ extRest p = none) := by
  intro extRest
  have hMap : ∀ {c : LkDecodeExprMapData} {ptr : BitVec 64} {Rm : Mem 64 → Prop},
      (c.mem (H, ext) ptr ⋆ Rm) m → c.es ≠ 0#64 → ∀ cx, c.tokEs = some cx → ext c.es = some cx := by
    intro c ptr Rm hcm hne cx htok
    obtain ⟨_, _, _, _, h1, _⟩ := sep_iff.mp hcm
    unfold LkDecodeExprMapData.mem at h1; rw [ite_eq_right hne, htok] at h1; exact h1.2.2.1.1
  have hPset : ∀ {c : LkDecodeExprPsetData} {ptr : BitVec 64} {Rm : Mem 64 → Prop},
      (c.mem (H, ext) ptr ⋆ Rm) m → c.es ≠ 0#64 → ∀ cx, c.tokEs = some cx → ext c.es = some cx := by
    intro c ptr Rm hcm hne cx htok
    obtain ⟨_, _, _, _, h1, _⟩ := sep_iff.mp hcm
    unfold LkDecodeExprPsetData.mem at h1; rw [ite_eq_right hne, htok] at h1; exact h1.2.2.1.1
  unfold LkDecodeTcStateData.mem at hm
  have hSub : ∀ q c, v2TcCacheBufs td q = some c → ext q = some c := fun q c hq => by
    have hStep : ∀ (am : AllocMap) (x : BitVec 64) (tok : Option Nat),
        (∀ y cy, am y = some cy → ext y = some cy) →
        (x ≠ 0#64 → ∀ cx, tok = some cx → ext x = some cx) →
        ∀ y cy, (if x = 0#64 then am else
          match tok with
          | some v => AllocMap.insert am x v
          | none => am)
          y = some cy → ext y = some cy := fun am x tok hA hX y cy hy => by
      by_cases hx : x = 0#64
      · simp only [hx, ↓reduceIte] at hy; exact hA y cy hy
      · simp only [hx, ↓reduceIte] at hy; cases ht : tok with
        | none => simp only [ht] at hy; exact hA y cy hy
        | some vx =>
          simp only [ht] at hy; by_cases hyx : y = x
          · subst hyx; rw [AllocMap.insert_self] at hy
            have hEq := Option.some.inj hy; subst hEq; exact hX hx vx ht
          · rw [AllocMap.insert_ne _ hyx] at hy; exact hA y cy hy
    unfold v2TcCacheBufs at hq
    exact hStep _ _ _ (hStep _ _ _ (hStep _ _ _ (hStep _ _ _ (hStep _ _ _ (hStep _ _ _
      (hStep _ _ _ (fun _ _ h => by simp [AllocMap.empty] at h)
        (hMap (by fperm hm : (td.c0.mem (H, ext) (stRaw + 40#64) ⋆ _) m)))
        (hMap (by fperm hm : (td.c1.mem (H, ext) (stRaw + 64#64) ⋆ _) m)))
        (hMap (by fperm hm : (td.c2.mem (H, ext) (stRaw + 88#64) ⋆ _) m)))
        (hMap (by fperm hm : (td.c3.mem (H, ext) (stRaw + 112#64) ⋆ _) m)))
        (hMap (by fperm hm : (td.c4.mem (H, ext) (stRaw + 136#64) ⋆ _) m)))
        (hPset (by fperm hm : (td.s0.mem (H, ext) (stRaw + 160#64) ⋆ _) m)))
        (hPset (by fperm hm : (td.s1.mem (H, ext) (stRaw + 184#64) ⋆ _) m)) q c hq
  refine ⟨?_, fun p => ?_⟩
  · funext q; unfold allocMapUnion; dsimp only [extRest]
    cases hc : v2TcCacheBufs td q with
    | none => simp
    | some c => exact hSub q c hc
  · dsimp only [extRest]; cases v2TcCacheBufs td p <;> simp

public theorem gfa_decls_pos {dPtrs : List (BitVec 64)} {i : Nat} (hi : i < dPtrs.length)
    (hne : dPtrs[i]'hi ≠ 0#64) : 0 < bagOfNzList dPtrs (dPtrs[i]'hi) := by
  induction dPtrs generalizing i with
  | nil => simp at hi
  | cons x tl ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hne ⊢
      unfold bagOfNzList; rw [ite_eq_right hne]; unfold bagAdd bagSingle; simp; omega
    | succ k =>
      simp only [List.getElem_cons_succ] at hne ⊢; unfold bagOfNzList
      have h1 := ih (Nat.lt_of_succ_lt_succ hi) hne
      by_cases hx : x = 0#64
      · rwa [ite_eq_left hx]
      · rw [ite_eq_right hx]; unfold bagAdd; omega

public theorem gfa_blk_add_ne0 {blk : BitVec 64} {blkCap : Nat} (k : Nat)
    (h1 : 0 < k) (hk : k ≤ blkCap) (hfit : blk.toNat + blkCap < 2 ^ 64) :
    blk + BitVec.ofNat 64 k ≠ 0#64 := by
  intro h; have h0 := congrArg BitVec.toNat h
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at h0; simp at h0; omega

public theorem gfa_env_mem_erase {H : LkHeapMap} {ext : AllocMap} {envRaw p : BitVec 64}
    {ed : LkDecodeEnvData} {m : Mem 64} (hm : ed.mem (H, ext) envRaw m)
    (hne : ed.es ≠ 0#64 → ed.es ≠ p) : ed.mem (H, ext.erase p) envRaw m := by
  unfold LkDecodeEnvData.mem at hm ⊢
  by_cases hes : ed.es = 0#64
  · rw [ite_eq_left hes] at hm ⊢; exact hm
  · rw [ite_eq_right hes] at hm ⊢
    cases ht : ed.tokEs with
    | none => rw [ht] at hm; exact False.elim hm
    | some c =>
      rw [ht] at hm; dsimp only at hm ⊢
      refine ⟨hm.1, ⟨?_, hm.2.1.2⟩, hm.2.2⟩
      change (ext.erase p) ed.es = some c; rw [AllocMap.erase_ne _ (hne hes)]; exact hm.2.1.1

public theorem gfa_mvBlk_out_add_slack {rt blk pCb pExec nbTbl pins np rsl ev csH : BitVec 64}
    {blkCap pinCap : Nat} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {ext0 : AllocMap} {mOut mSl : Mem 64} {H : LkHeapMap} {ext : AllocMap} {hBag : Bag}
    {mH : Mem 64} (hdH : mH.inter mSl = ∅)
    (hBlk : v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext0 mOut
      (H, ext) hBag mH) :
    let ext0' : AllocMap := fun q => if q ∈ mOut then ext0 q else none
    v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext0'
      (mOut.union mSl) (H, ext) hBag (mH.union mSl) := by
  intro ext0'
  rcases hBlk with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
    a18, a19, a20, a21, a22, a23,
    mvEnv, mvTc, hits, misses, rej, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, hB0, hMv0, hmH0⟩
  have hdO : mOut.inter mSl = ∅ := by
    apply ExtHashMap.ext_getElem?; intro k
    rw [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty]
    by_cases hk : k ∈ mSl
    · rw [ite_eq_left hk]
      have hkH : k ∉ mH := fun h => by
        have h0 : k ∈ mH.inter mSl := by
          rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨h, hk⟩
        rw [hdH] at h0; exact ExtHashMap.not_mem_empty h0
      exact ExtHashMap.getElem?_eq_none fun hO => by
        obtain ⟨_, mO, huO, _, _, hOm⟩ := sep_iff.mp hmH0; subst hOm
        exact hkH (by rw [← huO, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inr hO)
    · rw [ite_eq_right hk]
  refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
    a18, a19, (fun q c _ h0 => by
      dsimp only [ext0'] at h0; split at h0
      · exact a20 q c ‹_› h0
      · cases h0),
    a21, a22, a23,
    mvEnv, mvTc, hits, misses, rej, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, hB0, hMv0, ?_⟩
  have h1 := sep_iff.mpr ⟨mH, mSl, rfl, hdH, hmH0, rfl⟩
  have h2 : (Eq mOut ⋆ Eq mSl) = Eq (mOut.union mSl) := by
    funext mx; apply propext; constructor
    · intro h; obtain ⟨a, b, hu, _, ha, hb⟩ := sep_iff.mp h; rw [← ha, ← hb] at hu; exact hu
    · intro h; exact sep_iff.mpr ⟨mOut, mSl, h, hdO, rfl, rfl⟩
  rw [← h2]; fperm h1

public theorem gfa_mvBlk_out_drop_slack {rt blk pCb pExec nbTbl pins np rsl ev csH : BitVec 64}
    {blkCap pinCap : Nat} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {ext0 : AllocMap} {mOut mSl : Mem 64} {H : LkHeapMap} {ext : AllocMap} {hBag : Bag}
    {mH2 : Mem 64} (hdO : mOut.inter mSl = ∅)
    (hBlk : v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM
      (fun q => if q ∈ mOut then ext0 q else none) (mOut.union mSl) (H, ext) hBag mH2) :
    ∃ mH', (Eq mH' ⋆ Eq mSl) mH2 ∧
      v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext0 mOut
        (H, ext) hBag mH' := by
  rcases hBlk with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
    a18, a19, a20, a21, a22, a23,
    mvEnv, mvTc, hits, misses, rej, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, hB0, hMv0, hmH0⟩
  have h2 : Eq (mOut.union mSl) = (Eq mOut ⋆ Eq mSl) := by
    funext mx; apply propext; constructor
    · intro h; exact sep_iff.mpr ⟨mOut, mSl, h, hdO, rfl, rfl⟩
    · intro h; obtain ⟨a, b, hu, _, ha, hb⟩ := sep_iff.mp h; rw [← ha, ← hb] at hu; exact hu
  rw [h2] at hmH0
  obtain ⟨mH', mS', hu', hd', hmH', hEqS⟩ := sep_iff.mp (by fperm hmH0 : (_ ⋆ Eq mSl) mH2)
  subst hEqS
  refine ⟨mH', sep_iff.mpr ⟨mH', mSl, hu', hd', rfl, rfl⟩,
    a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
    fun q c hq h0 => a20 q c (by rw [ExtHashMap.union_eq,
      ExtHashMap.mem_union_iff]; exact Or.inl hq) (by simp [hq, h0]),
    a21, a22, a23,
    mvEnv, mvTc, hits, misses, rej, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, hB0, hMv0, by fperm hmH'⟩

public theorem gfa_env_es_mem {st : DecodeSt} {envRaw : BitVec 64} {ed : LkDecodeEnvData}
    {mE : Mem 64} (hne : ed.es ≠ 0#64) (hE : ed.mem st envRaw mE) : ed.es ∈ mE := by
  unfold LkDecodeEnvData.mem at hE; rw [ite_eq_right hne] at hE
  cases ht : ed.tokEs with
  | none => rw [ht] at hE; exact False.elim hE
  | some cap =>
    rw [ht] at hE; obtain ⟨hsl, hraw, hsp⟩ := hE
    exact sep_mem_of_left (by fperm hsp :
      ((lkEnvSlots ed.es ed.slots ⋆
        lkDecodeModel.rawSlack ed.es (ed.cap.toNat * 32) cap) ⋆ _) _) fun _ hS => by
      cases hs : ed.slots with
      | nil =>
        have hc0 : ed.cap.toNat = 0 := by rw [← hsl, hs]; rfl
        rw [hs, hc0] at hS; simp only [lkEnvSlots, Nat.zero_mul] at hS
        dsimp only [lkDecodeModel, UnivDecodeBridgeWpBase.lkDecodeRawSlack] at hS
        simp only [BitVec.add_zero, Nat.sub_zero, emp_sep] at hS
        exact region_mem_base (by have := hraw.2.2.2.1; omega) hS
      | cons s _ =>
        rw [hs] at hS; unfold lkEnvSlots LkEnvSlot.atPtr at hS
        exact sep_mem_of_left (by fperm hS : (cell64 ed.es s.name ⋆ _) _)
          fun _ hc => dl_cell64_base hc

public theorem gfa_tc_not_buf_of {H' : LkHeapMap} {ext' : AllocMap} {stRaw rt envRaw : BitVec 64}
    {td' : LkDecodeTcStateData} {P : Mem 64 → Prop} {m3 : Mem 64} {q : BitVec 64}
    (hTc' : v2AlignTcInv (H', ext') stRaw envRaw td')
    (hmP : (td'.mem (H', ext') stRaw rt 0#64 envRaw ⋆ P) m3)
    (hqP : ∀ mx, P mx → q ∈ mx) : v2TcCacheBufs td' q = none := by
  cases hb : v2TcCacheBufs td' q with
  | none => rfl
  | some cb =>
    exfalso; obtain ⟨mT, mR, _, hd0, hT, hR⟩ := sep_iff.mp hmP
    have h1 := dl_tc_cacheBufs_mem hTc'.1 hb hT; have h2 := hqP mR hR
    have hm0 : q ∈ mT.inter mR := by
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨h1, h2⟩
    rw [hd0] at hm0; exact ExtHashMap.not_mem_empty hm0

public theorem gfa_tc_base_not_buf {H' : LkHeapMap} {ext' : AllocMap} {stRaw rt envRaw : BitVec 64}
    {td' : LkDecodeTcStateData} {P : Mem 64 → Prop} {m3 : Mem 64}
    (hTc' : v2AlignTcInv (H', ext') stRaw envRaw td')
    (hm : (td'.mem (H', ext') stRaw rt 0#64 envRaw ⋆ P) m3) :
    v2TcCacheBufs td' stRaw = none := by
  cases hb : v2TcCacheBufs td' stRaw with
  | none => rfl
  | some cb =>
    exfalso; obtain ⟨mT, _, _, _, hT, _⟩ := sep_iff.mp hm
    obtain ⟨hCsW, hBufEq, _, hmCs⟩ := UnivSafeSnapTcTotalBase.sfSafeTcInv_to_sfTcCaches hTc'.1 hT
    have hC := UnivTcTotalTermBase.sfMemSafeCachesWf_extFramed (st := stRaw) hCsW stRaw cb
      (by rw [hBufEq]; exact hb)
    obtain ⟨mCell, mCs, _, hd0, hCell, hCs⟩ := sep_iff.mp (by fperm hmCs :
      (cell64 stRaw rt ⋆ ((UnivSafeSnapTcTotalBase.lkDecodeTcToSfCaches td').mem stRaw ⋆ _)) mT)
    have hm0 : stRaw ∈ mCell.inter mCs := by
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
      exact ⟨dl_cell64_base hCell, sep_mem_of_left hCs hC⟩
    rw [hd0] at hm0; exact ExtHashMap.not_mem_empty hm0

public theorem gfa_out_same_dom {mvPtr rsl ev csH pins np outHits oldHits hitsOut : BitVec 64}
    {pad2 : BitVec 32} {mOutBase mOut mx : Mem 64}
    (hmOut : (lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
      (if outHits = 0#64 then emp else cell64 outHits oldHits) ⋆ Eq mOutBase) mOut)
    (hmx : (lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
      (if outHits = 0#64 then emp else cell64 outHits hitsOut) ⋆ Eq mOutBase) mx)
    {q : BitVec 64} (hq : q ∈ mOut) : q ∈ mx := by
  obtain ⟨m12, mB1, hu1, _, h12, hB1⟩ := sep_iff.mp hmOut; subst hB1
  obtain ⟨mMv1, mOh1, hu2, _, hMv1, hOh1⟩ := sep_iff.mp h12
  obtain ⟨m12', mB2, hu1', _, h12', hB2⟩ := sep_iff.mp hmx; subst hB2
  obtain ⟨mMv2, mOh2, hu2', _, hMv2, hOh2⟩ := sep_iff.mp h12'
  have hMvEq : mMv2 = mMv1 := by
    have hEqD : ∀ {p : Mem 64} (a b : Mem 64), Eq p a → Eq p b → a = b :=
      fun _ _ ha hb => ha.symm.trans hb
    have hSD : ∀ {P1 P2 : Mem 64 → Prop},
        (∀ a b, P1 a → P1 b → a = b) → (∀ a b, P2 a → P2 b → a = b) →
        ∀ a b, (P1 ⋆ P2) a → (P1 ⋆ P2) b → a = b := by
      intro P1 P2 hp1 hp2 a b ha hb
      obtain ⟨a1, a2, hua, _, ha1, ha2⟩ := sep_iff.mp ha
      obtain ⟨b1, b2, hub, _, hb1, hb2⟩ := sep_iff.mp hb
      rw [← hua, ← hub, hp1 a1 b1 ha1 hb1, hp2 a2 b2 ha2 hb2]
    unfold lkSfModeVSpecMem cell64 cell at hMv1 hMv2
    exact hSD (hSD (hSD (hSD (hSD (hSD (hSD (hSD (hSD hEqD hEqD) hEqD) hEqD) hEqD) hEqD)
      hEqD) hEqD) hEqD) hEqD mMv2 mMv1 hMv2 hMv1
  rw [← hu1, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hq
  rw [← hu1', ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
  rcases hq with hq12 | hqB
  · left; rw [← hu2, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hq12
    rw [← hu2', ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
    rcases hq12 with hqMv | hqOh
    · exact Or.inl (hMvEq ▸ hqMv)
    · right; by_cases hoh : outHits = 0#64
      · rw [ite_eq_left hoh] at hOh1 hOh2
        rw [emp_iff.mp hOh1] at hqOh; exact False.elim (ExtHashMap.not_mem_empty hqOh)
      · rw [ite_eq_right hoh] at hOh1 hOh2
        exact (UnivAddDeclIndWpBase.region_mem_iff (cell_to_region (b := 8) hOh2) q).mpr
          ((UnivAddDeclIndWpBase.region_mem_iff (cell_to_region (b := 8) hOh1) q).mp hqOh)
  · exact Or.inr hqB

public theorem gfa_decls_free_st {rt envRaw stRaw blk pCb pExec nbTbl pins np rsl ev csH :
    BitVec 64} {stCap blkCap pinCap : Nat} {pes : List PinEntryTuple}
    {mvM : UnivModeVBlob} {ext ext0 : AllocMap} {H : LkHeapMap}
    {rest : Bag} {ds : List LkDecl} {mOut : Mem 64} {Q : Post [i32]}
    (hStNone : ext stRaw = none) (hStNe : stRaw ≠ 0#64) (h216 : 216 ≤ stCap)
    (hFitSt : stRaw.toNat + stCap < 2 ^ 64)
    (hQ : ∀ (rc : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ex' hBag' : Bag)
      (ed' : LkDecodeEnvData) (mH' m' : Mem 64),
      (rc = 0#32 → SfStreamSoundDeclContainsCastB8 ds) →
      LkHeapLeOn (HeapReach H (rcSupp rest)) H H' →
      v2AlignEnvInv (H', ext') envRaw ed' →
      v2HeapInv H' (bagAdd ex' (bagAdd ed'.bag (bagAdd hBag' rest))) →
      LkMpzAllocClosedOn H' (rcSupp rest) →
      v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext0 mOut
        (H', ext') hBag' mH' →
      (∀ q c, ext' q = some c → q = envRaw ∨ (ed'.es ≠ 0#64 ∧ q = ed'.es) ∨ q ∈ mH') →
      (∀ c, ext envRaw = some c → ext' envRaw = some c) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
        ed'.mem (H', ext') envRaw ⋆ Eq mH') m' → Q (rc, ()) m') :
    ∀ (rc : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ex' hBag' : Bag)
      (ed' : LkDecodeEnvData) (mH' mX : Mem 64),
      (rc = 0#32 → SfStreamSoundDeclContainsCastB8 ds) →
      LkHeapLeOn (HeapReach H (rcSupp rest)) H H' →
      v2AlignEnvInv (H', ext') envRaw ed' →
      v2HeapInv H' (bagAdd ex' (bagAdd ed'.bag (bagAdd hBag' rest))) →
      LkMpzAllocClosedOn H' (rcSupp rest) →
      v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext0 mOut
        (H', ext') hBag' mH' →
      ext' stRaw = some stCap →
      (∀ c, ext envRaw = some c → ext' envRaw = some c) →
      (∀ q c, ext' q = some c →
        q = stRaw ∨ q = envRaw ∨ (ed'.es ≠ 0#64 ∧ q = ed'.es) ∨ q ∈ mH') →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ region stRaw 216 ⋆
        region (stRaw + 216#64) (stCap - 216) ⋆ ed'.mem (H', ext') envRaw ⋆ Eq mH') mX →
      lkCps c0MheapFreeSpec (rt, stRaw, ()) (fun () mEnd => Q (rc, ()) mEnd) mX := by
  intro rc H' ext' ex' hBag' ed' mH' mX hSnd hle' hEnv' hInv' hCl' hBlk' hStE' hEnvK' hSp' hmX
  have hmXReg : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ region stRaw stCap ⋆
      (ed'.mem (H', ext') envRaw ⋆ Eq mH')) mX := by
    have h0 := dl_reg_join (a := stRaw) (n1 := 216) (n2 := stCap - 216) (by omega) (by fperm hmX)
    rw [show 216 + (stCap - 216) = stCap by omega] at h0; fperm h0
  have hStNotH : stRaw ∉ mH' := fun hIn => by
    obtain ⟨mR, mH0, _, hd, hR, hH0⟩ := sep_iff.mp (by fperm hmXReg :
      (region stRaw stCap ⋆ (Eq mH' ⋆ _)) mX)
    have h0 : stRaw ∈ mR.inter mH0 := by
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
      exact ⟨region_mem_base (by omega) hR, sep_mem_of_left hH0 fun _ he => he ▸ hIn⟩
    rw [hd] at h0; exact ExtHashMap.not_mem_empty h0
  have hEsNeSt : ed'.es ≠ 0#64 → ed'.es ≠ stRaw := fun hne he => by
    obtain ⟨mR, mE0, _, hd, hR, hE0⟩ := sep_iff.mp (by fperm hmXReg :
      (region stRaw stCap ⋆ (ed'.mem (H', ext') envRaw ⋆ _)) mX)
    have h0 : stRaw ∈ mR.inter mE0 := by
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
      exact ⟨region_mem_base (by omega) hR,
        he ▸ sep_mem_of_left hE0 fun _ hE => gfa_env_es_mem hne hE⟩
    rw [hd] at h0; exact ExtHashMap.not_mem_empty h0
  have hFrF : LkExtFramed (ext'.erase stRaw) (ed'.mem (H', ext') envRaw ⋆ Eq mH') := by
    intro q c hq mx hmx
    have hne : q ≠ stRaw := fun he => by subst he; simp [AllocMap.erase] at hq
    have hOld : ext' q = some c := by rw [AllocMap.erase_ne _ hne] at hq; exact hq
    rcases hSp' q c hOld with rfl | rfl | ⟨hneE, rfl⟩ | hH
    · exact absurd rfl hne
    · exact sep_mem_of_left hmx fun _ h => dl_env_mem_base h
    · exact sep_mem_of_left hmx fun _ h => gfa_env_es_mem hneE h
    · exact sep_mem_of_left (by fperm hmx : (Eq mH' ⋆ _) mx) fun _ he => he ▸ hH
  refine lkTwoZoneExt_free_buf hStNe (by omega) hStE' hFrF hmXReg fun mEnd hmEnd => ?_
  have hKeepEr : ∀ q c, q ≠ stRaw → ext' q = some c → ext'.erase stRaw q = some c :=
    fun q c hne h => by rw [AllocMap.erase_ne _ hne]; exact h
  have hEnvEnd : v2AlignEnvInv (H', ext'.erase stRaw) envRaw ed' :=
    v2AlignEnvInv_mono hEnv' hInv'.1.1 (LkHeapLeOn.refl _ H')
  have hmEnd' : (LkTwoZoneExtInv rt H' LkPersistMap.empty (ext'.erase stRaw) ⋆
      ed'.mem (H', ext'.erase stRaw) envRaw ⋆ Eq mH') mEnd := by
    have hE := sep_mono (P := ed'.mem (H', ext') envRaw)
      (fun _ h => gfa_env_mem_erase h hEsNeSt) (by fperm hmEnd)
    fperm hE
  exact hQ rc H' (ext'.erase stRaw) ex' hBag' ed' mH' mEnd hSnd hle' hEnvEnd hInv' hCl'
    (dl_mvBlkMem_mono (LkHeapLeOn.refl _ H')
      (fun q c hq => hKeepEr q c (fun he => hStNotH (he ▸ hq))) hBlk')
    (fun q c hq => by
      have hne : q ≠ stRaw := fun he => by subst he; simp [AllocMap.erase] at hq
      rw [AllocMap.erase_ne _ hne] at hq
      rcases hSp' q c hq with rfl | h2 | h3 | h4
      · exact absurd rfl hne
      · exact Or.inl h2
      · exact Or.inr (Or.inl h3)
      · exact Or.inr (Or.inr h4))
    (fun c hc => by
      have hne : envRaw ≠ stRaw := fun he => by rw [he, hStNone] at hc; cases hc
      exact hKeepEr envRaw c hne (hEnvK' c hc)) hmEnd'

public theorem gfa_decls_after_loop
    {rt envRaw stRaw blk pCb pExec nbTbl pins np rsl ev csH : BitVec 64}
    {stCap blkCap pinCap : Nat} {pes : List PinEntryTuple}
    {mvM : UnivModeVBlob} {ext ext0 : AllocMap} {H : LkHeapMap}
    {rest : Bag} {ds : List LkDecl} {mOut mSlSt : Mem 64} {Q : Post [i32]}
    (h216 : 216 ≤ stCap) (hFitSt : stRaw.toNat + stCap < 2 ^ 64)
    (hmSlSt : region (stRaw + 216#64) (stCap - 216) mSlSt)
    (hdOSl : mOut.inter mSlSt = ∅)
    (hFreeSt : ∀ (rc : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ex' hBag' : Bag)
      (ed' : LkDecodeEnvData) (mH' mX : Mem 64),
      (rc = 0#32 → SfStreamSoundDeclContainsCastB8 ds) →
      LkHeapLeOn (HeapReach H (rcSupp rest)) H H' →
      v2AlignEnvInv (H', ext') envRaw ed' →
      v2HeapInv H' (bagAdd ex' (bagAdd ed'.bag (bagAdd hBag' rest))) →
      LkMpzAllocClosedOn H' (rcSupp rest) →
      v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext0 mOut
        (H', ext') hBag' mH' →
      ext' stRaw = some stCap →
      (∀ c, ext envRaw = some c → ext' envRaw = some c) →
      (∀ q c, ext' q = some c →
        q = stRaw ∨ q = envRaw ∨ (ed'.es ≠ 0#64 ∧ q = ed'.es) ∨ q ∈ mH') →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ region stRaw 216 ⋆
        region (stRaw + 216#64) (stCap - 216) ⋆ ed'.mem (H', ext') envRaw ⋆ Eq mH') mX →
      lkCps c0MheapFreeSpec (rt, stRaw, ()) (fun () mEnd => Q (rc, ()) mEnd) mX) :
    ∀ (rc : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ex' hBag' : Bag)
      (ed' : LkDecodeEnvData) (td' : LkDecodeTcStateData) (mH' m3 : Mem 64),
      (rc = 0#32 → SfStreamSoundDeclContainsCastB8 ds) →
      LkHeapLeOn (HeapReach H (rcSupp rest)) H H' →
      v2AlignEnvInv (H', ext') envRaw ed' → v2AlignTcInv (H', ext') stRaw envRaw td' →
      v2HeapInv H' (bagAdd ex' (bagAdd ed'.bag (bagAdd td'.bag (bagAdd hBag' rest)))) →
      LkMpzAllocClosedOn H' (rcSupp rest) →
      v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM
        (fun q => if q ∈ mOut then ext0 q else none) (mOut.union mSlSt)
        (H', ext') hBag' mH' →
      v2ExtFramedSplit ext' 0#64 stRaw envRaw ed' td' (Eq mH') →
      ext' stRaw = some stCap →
      (∀ c, ext envRaw = some c → ext' envRaw = some c) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
        ed'.mem (H', ext') envRaw ⋆ td'.mem (H', ext') stRaw rt 0#64 envRaw ⋆
        Eq mH') m3 →
      lkCps lkTcStateDestroyExtSpec (stRaw, ()) (fun () m4 =>
      lkCps c0MheapFreeSpec (rt, stRaw, ()) (fun () m5 => Q (rc, ()) m5) m4) m3 := by
  intro rc H' ext' ex' hBag' ed' td' mH' m3 hSnd hle' hEnv' hTc' hInv' hCl' hBlk' hSp' hStE' hEnvK'
    hm3
  obtain ⟨hExtEqD, hDisjD⟩ := gfa_split_tcBufs (by fperm hm3)
  let extRest := fun q => if (v2TcCacheBufs td' q).isSome then none else ext' q
  have hKeepD : ∀ q c, v2TcCacheBufs td' q = none → ext' q = some c → extRest q = some c :=
    fun q c hN h => by dsimp only [extRest]; rw [hN]; exact h
  have hStNotBuf : v2TcCacheBufs td' stRaw = none := gfa_tc_base_not_buf hTc' (by fperm hm3)
  have hRestSp : ∀ q c, extRest q = some c →
      q = stRaw ∨ q = envRaw ∨ (ed'.es ≠ 0#64 ∧ q = ed'.es) ∨ q ∈ mH' := by
    intro q c hq; dsimp only [extRest] at hq
    cases hb : v2TcCacheBufs td' q with
    | some _ => rw [hb] at hq; simp at hq
    | none =>
      rw [hb] at hq; simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hq
      rcases hSp' q c hq with ⟨h0, _⟩ | rfl | rfl | ⟨hne, rfl⟩ | hT | hF
      · exact absurd rfl h0
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl ⟨hne, rfl⟩))
      · rw [hb] at hT; cases hT
      · exact Or.inr (Or.inr (Or.inr (hF mH' rfl)))
  have hFrD : LkExtFramed extRest (region stRaw 216 ⋆ (ed'.mem (H', ext') envRaw ⋆ Eq mH')) := by
    intro q c hq mx hmx
    rcases hRestSp q c hq with rfl | rfl | ⟨hne, rfl⟩ | hH
    · exact sep_mem_of_left hmx fun _ hr => region_mem_base (by decide) hr
    · exact sep_mem_of_left (by fperm hmx : (ed'.mem (H', ext') q ⋆ _) mx)
        fun _ h => dl_env_mem_base h
    · exact sep_mem_of_left (by fperm hmx : (ed'.mem (H', ext') envRaw ⋆ _) mx)
        fun _ h => gfa_env_es_mem hne h
    · exact sep_mem_of_left (by fperm hmx : (Eq mH' ⋆ _) mx) fun _ he => he ▸ hH
  have hInvD : v2HeapInv H' (bagAdd td'.bag (bagAdd ex' (bagAdd ed'.bag (bagAdd hBag' rest)))) :=
    v2HeapInv_weaken (fun q => by dsimp only [bagAdd]; omega) hInv'
  refine lkTwoZoneExt_tcStateDestroy hExtEqD hDisjD hFrD hInvD (by fperm hm3)
    fun H4 m4 hle4 hInv4 hm4 => ?_
  have hleR4 : LkHeapLeOn (HeapReach H' (rcSupp rest)) H' H4 :=
    hle4.anti fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [rcSupp, bagAdd] at hq ⊢; omega
  have hleE4 : LkHeapLeOn (HeapReach H' (rcSupp ed'.bag)) H' H4 :=
    hle4.anti fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [rcSupp, bagAdd] at hq ⊢; omega
  have hleH4 : LkHeapLeOn (HeapReach H' (rcSupp hBag')) H' H4 :=
    hle4.anti fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [rcSupp, bagAdd] at hq ⊢; omega
  have hEsNotBuf : ed'.es ≠ 0#64 → v2TcCacheBufs td' ed'.es = none := fun hne =>
    gfa_tc_not_buf_of (m3 := m3) hTc' (P := ed'.mem (H', ext') envRaw ⋆
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ Eq mH')) (by fperm hm3)
      fun _ h => sep_mem_of_left h fun _ hE => gfa_env_es_mem hne hE
  have hHNotBuf : ∀ q, q ∈ mH' → v2TcCacheBufs td' q = none := fun q hq =>
    gfa_tc_not_buf_of (m3 := m3) hTc' (P := Eq mH' ⋆
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ ed'.mem (H', ext') envRaw))
      (by fperm hm3) fun _ h => sep_mem_of_left h fun _ he => he ▸ hq
  have hEnv4 : v2AlignEnvInv (H4, extRest) envRaw ed' :=
    v2AlignEnvInv_mono hEnv' hInv4.1.1 hleE4
  have hBlk4 := dl_mvBlkMem_mono hleH4 (fun q c hq => hKeepD q c (hHNotBuf q hq)) hBlk'
  obtain ⟨mH4, hmH4Sp, hBlk4'⟩ := gfa_mvBlk_out_drop_slack hdOSl hBlk4
  have hm4' : (LkTwoZoneExtInv rt H4 LkPersistMap.empty extRest ⋆ region stRaw 216 ⋆
      region (stRaw + 216#64) (stCap - 216) ⋆ ed'.mem (H4, extRest) envRaw ⋆ Eq mH4) m4 := by
    have hE := LkDecodeEnvData.preserve (st' := (H4, extRest))
      (fun _ tk hes hl => ⟨hKeepD _ tk (hEsNotBuf hes) hl.1, hl.2⟩)
      (by fperm hm4 : (ed'.mem (H', ext') envRaw ⋆ _) m4)
    have hS := sep_mono (P := Eq mH')
      (fun _ he => by
        subst he; exact sep_mono_r (fun _ (h : mSlSt = _) => by subst h; exact hmSlSt) hmH4Sp)
      (by fperm hE)
    fperm hS
  have hSp4 : ∀ q c, extRest q = some c →
      q = stRaw ∨ q = envRaw ∨ (ed'.es ≠ 0#64 ∧ q = ed'.es) ∨ q ∈ mH4 := by
    intro q c hq
    rcases hRestSp q c hq with rfl | rfl | ⟨hne, rfl⟩ | hH
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl ⟨hne, rfl⟩))
    · obtain ⟨mA, mB, hu, _, hA, hB⟩ := sep_iff.mp hmH4Sp; subst hA; subst hB
      rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hH
      rcases hH with hqH | hqSl
      · exact Or.inr (Or.inr (Or.inr hqH))
      · left
        have hmReg4 : (LkTwoZoneExtInv rt H4 LkPersistMap.empty extRest ⋆ region stRaw stCap ⋆
            (ed'.mem (H4, extRest) envRaw ⋆ Eq mH4)) m4 := by
          have h0 := dl_reg_join (a := stRaw) (n1 := 216) (n2 := stCap - 216)
            (by omega) (by fperm hm4')
          rw [show 216 + (stCap - 216) = stCap by omega] at h0; fperm h0
        obtain ⟨mSt, _, _, _, hStR, _⟩ := sep_iff.mp (by fperm hmReg4 :
          (region stRaw stCap ⋆ _) m4)
        have hqSt : q ∈ mSt := by
          have h0 := dl_region_split (p := stRaw) (n1 := 216) (n2 := stCap - 216) (n := stCap)
            (by omega) (by omega) (R := emp) (by rw [sep_emp]; exact hStR)
          rw [sep_emp] at h0
          obtain ⟨_, mSl', hu', _, _, hSl'⟩ := sep_iff.mp h0
          rw [← hu', ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; right
          exact (UnivAddDeclIndWpBase.region_mem_iff hSl' q).mpr
            ((UnivAddDeclIndWpBase.region_mem_iff hmSlSt q).mp hqSl)
        exact (dl_live_in_region_eq (by fperm hmReg4 :
          (LkTwoZoneExtInv rt H4 LkPersistMap.empty extRest ⋆
            (region stRaw stCap ⋆ (ed'.mem (H4, extRest) envRaw ⋆ Eq mH4))) m4)
          (hKeepD stRaw stCap hStNotBuf hStE') hq ⟨mSt, hStR, hqSt⟩).1
  have hEnvNotBuf : v2TcCacheBufs td' envRaw = none :=
    gfa_tc_not_buf_of (m3 := m3) hTc' (P := ed'.mem (H', ext') envRaw ⋆
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ Eq mH'))
      (by fperm hm3) fun _ h => sep_mem_of_left h fun _ hE => dl_env_mem_base hE
  exact hFreeSt rc H4 extRest ex' hBag' ed' mH4 m4 hSnd (lkHeapLeOn_reach_trans hle' hleR4)
    hEnv4 hInv4 (lkMpzAllocClosedOn_mono hleR4 hCl') hBlk4' (hKeepD stRaw stCap hStNotBuf hStE')
    (fun c hc => hKeepD envRaw c hEnvNotBuf (hEnvK' c hc)) hSp4 hm4'

public theorem gfa_mvBlk_init_roDisj {roMem : Mem 64}
    {blk mvPtr rsl ev csH pins np nbTbl jitExecFn : BitVec 64} {pad2 : BitVec 32}
    {mRest m2 m3 : Mem 64}
    (hdisj2 : m2.inter roMem = ∅)
    (hm2 : (region (blk + 216#64) 416 ⋆
      lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆ Eq mRest) m2)
    (hm3 : (lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
      lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
      lkSfWpTriggerMem (blk + 248#64) 0#32 0#32 0#64 0#64 0#64 0#64 0#64 ⋆
      lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
        0#64 0#64 0#64 csH jitExecFn 0#64 0#64 64#64 128#64 0#64 ⋆
      lkSfNativeBinTrigMem (blk + 448#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 ⋆
      lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
        0#64 0#64 0#64 64#64 128#64 0#64 ⋆
      lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
      array64 (blk + 624#64) [csH] ⋆ region (blk + 400#64) 48 ⋆ Eq mRest) m3) :
    m3.inter roMem = ∅ := by
  have hArrReg : ∀ (p : BitVec 64) (xs : List (BitVec 64)) (m1 : Mem 64),
      xs.length * 8 ≤ 2 ^ 64 → array64 p xs m1 → region p (xs.length * 8) m1 :=
        fun p xs m1 hfit ha => by
    have := sf_array64_to_region (base := p) (vs := xs) hfit (R := emp) (by rw [sep_emp]; exact ha)
    rwa [sep_emp] at this
  have h1 := UnivArenaDriverWpModeV.lkSfModeVBlockMid_to_region184 (by fperm hm3)
  have h3 := sep_mono (P := lkSfNativeBinTrigMem (blk + 448#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64)
    (fun m1 hx => hArrReg (blk + 448#64) [0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] m1 (by simp)
      (by unfold lkSfNativeBinTrigMem at hx
          simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc, BitVec.reduceAdd] at hx ⊢
          fperm hx)) (by fperm h1)
  have h4 := sep_mono (P := lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64
      (blk + 448#64) (blk + 624#64) 0#64 0#64 0#64 64#64 128#64 0#64)
    (fun m1 hx => hArrReg (blk + 504#64) [blk, pins, np, nbTbl, 1#64, blk + 448#64, blk + 624#64,
      0#64, 0#64, 0#64, 64#64, 128#64, 0#64] m1 (by simp)
      (by unfold lkSfNativeBinCtxMem at hx
          simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc, BitVec.reduceAdd] at hx ⊢
          fperm hx)) (by fperm h3)
  have h5 := sep_mono (P := lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64))
    (fun m1 hx => hArrReg (blk + 608#64) [blk + 296#64, blk + 504#64] m1 (by simp)
      (by unfold lkSfV2AccelCtxMem at hx
          simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc, BitVec.reduceAdd] at hx ⊢
          fperm hx)) (by fperm h4)
  have h6 := sep_mono (P := array64 (blk + 624#64) [csH])
    (fun m1 hx => hArrReg (blk + 624#64) [csH] m1 (by simp) hx) (by fperm h5)
  have m232 := dl_reg_join (a := blk + 216#64) (n1 := 184) (n2 := 48) (by decide)
    (by rw [show blk + 216#64 + BitVec.ofNat 64 184 = blk + 400#64 by bv_omega]; fperm h6)
  have m288 := dl_reg_join (a := blk + 216#64) (n1 := 232) (n2 := 56) (by decide)
    (by rw [show blk + 216#64 + BitVec.ofNat 64 232 = blk + 448#64 by bv_omega]; fperm m232)
  have m392 := dl_reg_join (a := blk + 216#64) (n1 := 288) (n2 := 104) (by decide)
    (by rw [show blk + 216#64 + BitVec.ofNat 64 288 = blk + 504#64 by bv_omega]; fperm m288)
  have m408 := dl_reg_join (a := blk + 216#64) (n1 := 392) (n2 := 16) (by decide)
    (by rw [show blk + 216#64 + BitVec.ofNat 64 392 = blk + 608#64 by bv_omega]; fperm m392)
  have m416 : (region (blk + 216#64) 416 ⋆
      (lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆ Eq mRest)) m3 := by
    have h := dl_reg_join (a := blk + 216#64) (n1 := 408) (n2 := 8) (by decide)
      (by rw [show blk + 216#64 + BitVec.ofNat 64 408 = blk + 624#64 by bv_omega]; fperm m408)
    fperm h
  obtain ⟨mRg2, m2b, hu2, _, hRg2, h2b⟩ := sep_iff.mp (by fperm hm2 :
    (region (blk + 216#64) 416 ⋆
      (lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆ Eq mRest)) m2)
  obtain ⟨mMv2, mR2, hu2b, _, hMv2, hR2⟩ := sep_iff.mp h2b; subst hR2
  obtain ⟨mRg3, m3b, hu3, _, hRg3, h3b⟩ := sep_iff.mp m416
  obtain ⟨mMv3, mR3, hu3b, _, hMv3, hR3⟩ := sep_iff.mp h3b; subst hR3
  have hMvEq : mMv3 = mMv2 := by
    have hEqD : ∀ {p : Mem 64} (a b : Mem 64), Eq p a → Eq p b → a = b :=
      fun _ _ ha hb => ha.symm.trans hb
    have hSD : ∀ {P1 P2 : Mem 64 → Prop},
        (∀ a b, P1 a → P1 b → a = b) → (∀ a b, P2 a → P2 b → a = b) →
        ∀ a b, (P1 ⋆ P2) a → (P1 ⋆ P2) b → a = b := by
      intro P1 P2 hp1 hp2 a b ha hb
      obtain ⟨a1, a2, hua, _, ha1, ha2⟩ := sep_iff.mp ha
      obtain ⟨b1, b2, hub, _, hb1, hb2⟩ := sep_iff.mp hb
      rw [← hua, ← hub, hp1 a1 b1 ha1 hb1, hp2 a2 b2 ha2 hb2]
    unfold lkSfModeVSpecMem cell64 cell at hMv2 hMv3
    exact hSD (hSD (hSD (hSD (hSD (hSD (hSD (hSD (hSD hEqD hEqD) hEqD) hEqD) hEqD) hEqD)
      hEqD) hEqD) hEqD) hEqD mMv3 mMv2 hMv3 hMv2
  apply ExtHashMap.ext_getElem?; intro k
  rw [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty]
  by_cases hkr : k ∈ roMem
  · rw [ite_eq_left hkr]; refine ExtHashMap.getElem?_eq_none fun hk3 => ?_
    have hk2 : k ∈ m2 := by
      rw [← hu3, ← hu3b, ExtHashMap.union_eq, ExtHashMap.union_eq, ExtHashMap.mem_union_iff,
        ExtHashMap.mem_union_iff] at hk3
      rw [← hu2, ← hu2b, ExtHashMap.union_eq, ExtHashMap.union_eq, ExtHashMap.mem_union_iff,
        ExtHashMap.mem_union_iff]
      rcases hk3 with h | h | h
      · exact Or.inl ((UnivAddDeclIndWpBase.region_mem_iff hRg2 k).mpr
          ((UnivAddDeclIndWpBase.region_mem_iff hRg3 k).mp h))
      · exact Or.inr (Or.inl (hMvEq ▸ h))
      · exact Or.inr (Or.inr h)
    have hi : k ∈ m2.inter roMem := by
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hk2, hkr⟩
    rw [hdisj2] at hi; exact ExtHashMap.not_mem_empty hi
  · rw [ite_eq_right hkr]

#assert_std3 gfa_safeAtDecls
#assert_std3 gfa_sfEnvLiveCore_to_loopInv
#assert_std3 gfa_twoZoneExt_emptyEnv_to_loopInv
#assert_std3 gfa_cell64_of_region8
#assert_std3 gfa_array64_of_region
#assert_std3 gfa_region416_to_mvBlkMid
#assert_std3 gfa_mvBlkMid_to_region416
#assert_std3 gfa_array64_get_cell
#assert_std3 gfa_mpzClosed_anti
#assert_std3 gfa_split_tcBufs
#assert_std3 gfa_decls_pos
#assert_std3 gfa_blk_add_ne0
#assert_std3 gfa_env_mem_erase
#assert_std3 gfa_mvBlk_out_add_slack
#assert_std3 gfa_mvBlk_out_drop_slack
#assert_std3 gfa_env_es_mem
#assert_std3 gfa_tc_not_buf_of
#assert_std3 gfa_tc_base_not_buf
#assert_std3 gfa_out_same_dom
#assert_std3 gfa_decls_free_st
#assert_std3 gfa_decls_after_loop
#assert_std3 gfa_mvBlk_init_roDisj

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GrandFusionAlignBase
