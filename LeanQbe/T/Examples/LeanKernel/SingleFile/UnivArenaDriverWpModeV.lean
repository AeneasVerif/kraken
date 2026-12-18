/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpPlain
public import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.WpDecode
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpBadHdr
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Clean
public import LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheWp
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.Proofs
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.EnvPinned
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.SpecEnv
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpCert
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
import LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
import LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridgeCore
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.WPGenConjLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Mock Mode-V SingleFile Arena Driver WPs, NativeBin Wiring & Concrete Witness

100% architecture-free (`0` ISA imports, `XPost := False`, `0` `sorry`/`axiom`/`unsafe`/
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`) Wave-D Track `SF-D2` Mode-V driver:
1. Layer 1/1b/3b Mode-V callee lifters (`lk_nat_beq`, `lk_name_eq`, `lk_sf_env_find_local`,
   `lk_env_clean_valid`, `lk_env_pins_cache_{hit,set}`, `lk_ro_check_pin_entry`,
   `lk_sf_verify_env_pinned`, `lk_sf_decode_mode_v_blob`, `lk_cpp0_accel_hooks_init`,
   `lk_sf_check_file_mode_v`).
2. Unified `lkSfFullMod` + `lkSfNativeBinMod` (`16` fns) & `SF-4a` `lk_sf_native_bin_cb_wp` wiring,
   plus conjunctive `SF-C1` DecodeBridge embedding (`sfCanonΓL1_has_decode_{file,mode_v}_conj`).
3. Top-level Mode-V arena driver soundness (`lk_sf_check_arena_native_modeV_{driver,ext,unified}_wp`
   and `lkSfArenaAbiModeV` `hbody_bridge`) across X64 `lkSfRtLiveMod` & SWAR `lkSfRtLiveSwarMod`.
4. Genuine positive concrete finite-`Mem 64` Mode-V witness (`nv_modeV_arena_driver_concrete_mem`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpModeV

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.MpzBridge Runtime.Spec Runtime.ProofsLeanObj Runtime.RbMap
open Core.Name Core.Spec Core.Abstract
open Env.Spec Env.ProofsEnv Env.ProofsUpstreamBase Env.WhnfCore Env.C0pp1Prelude
open Env.Std3CleanCacheC0 Env.Std3CleanCacheWp Env.DeclCicBridge
open LeanKernel.Spec Spec.Model Spec.Consistency Spec.CallSafeAdequacy
open TypeChecker.AccelHook TypeChecker.State TypeChecker.Spec TypeChecker.Proofs
open TypeChecker.EngineWpState TypeChecker.LocalCtxProofs
open Accel.Hook.EnvPinned Accel.Hook.Spec Accel.Hook.Cert
open Accel.Hook.DispatchWp Accel.Hook.DispatchWpCert Accel.Qbe3WpKernelSound
open Decode Kernel Wp Wp2 WpDecode ByteSemBridge FullWpEmbed FullWpPlain FullWpBadHdr
open FullWpCanon hiding sfCanonΓ_of_L1
open FullWpL1Env FullWpL1Env2 FullWpL1Check FullWpL1Clean FullWpL2Api FullWpL3Plain FullWpTop
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp2 UnivDecodeHelpersWp6
open UnivDecodeHelpersWp7 UnivDecodeHelpersWp9 UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivDecodeBridgeWpSpecs UnivDecodeBridgeWp UnivAddDeclIndWpBase UnivAddDeclIndWp
open UnivAddDeclCoreWpBase NativeBinCb NativeBinWpCore NativeBinWp
open UnivArenaDriverWpBase UnivArenaDriverWpPlain
open UnivHeapDen hiding LkHeapDen
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivArenaDriverWpModeV leaked arch imports: {arch.toList}"

public section

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1b sfCanonΓ2 sfCanonΓ3aPre sfCanonΓ3a
  sfCanonΓ3bPre sfCanonΓ sfCanonΓplain
private theorem list_sublist_of_filter_eq_m {α : Type _} (p : α → Bool) {xs ys : List α}
    (h : ys.filter p = xs) : List.Sublist xs ys := h ▸ List.filter_sublist
private theorem lkNameMod_sub_core_m : List.Sublist lkNameMod.fns lkCoreFullMod.fns := by
  dsimp only [lkCoreFullMod, Core.ExprEq.lkExprEqMod, Core.Expr.lkExprMod, Core.Level.lkLevelMod]
  exact List.sublist_append_left _ _ |>.trans (List.sublist_append_left _ _) |>.trans
    (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _) |>.trans
    (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _) |>.trans
    (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _)
private theorem rtCoreEnv_sub5_m {c e sc wp dec : List Fn}
    (hC : List.Sublist c lkCoreFullMod.fns) (hE : List.Sublist e lkSfEnvLocalCore_fns)
    (hS : List.Sublist sc lkStd3CleanCache_fns) (hW : List.Sublist wp lkWpHookMod.fns)
    (hD : List.Sublist dec lkSfDecodeLayer1_fns) :
    List.Sublist (c ++ e ++ sc ++ wp ++ dec) lkSfRtCoreEnv_fns := by
  dsimp only [lkSfRtCoreEnv_fns]
  have h1 := ((hC.append (List.nil_sublist Env.Decl.lkDecl_fns)).append hE).append
    (List.nil_sublist lkSfEnvLocalRt_fns)
  have h2 := ((((h1.append hS).append (List.nil_sublist lkWhnfCore_fns)).append
    (List.nil_sublist lkC0pp1Util_fns)).append (List.nil_sublist lkRbMap_fns)).append
    (List.nil_sublist lkSfBufferCore_fns)
  have h3 := ((((h2.append (List.nil_sublist Core.ExprMap.lkExprMap_fns)).append
    (List.nil_sublist TypeChecker.LocalCtx.lkLocalCtx_fns)).append
    (List.nil_sublist Env.Quot.lkQuot_fns)).append hW).append hD
  simpa only [List.append_nil, List.nil_append, List.append_assoc] using h3

/-! ## 1. Layer 1 / 1b / 3b Mode-V Callee Lifters (`0` Mocks) -/
theorem sfCanonΓL1_has_nat_beq_ro (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_nat_beq" lkNatBeqRoSpec := by
  have hMpz : List.Sublist [lk_nat_beq] lkMpz_fns :=
    list_sublist_of_filter_eq_m (·.name == "lk_nat_beq") rfl
  have hNm : List.Sublist [lk_nat_beq] lkNameMod.fns := by
    dsimp only [lkNameMod, lkMpzBridgeMod]
    exact hMpz.trans ((List.sublist_append_right _ _).trans (List.sublist_append_left _ _))
  exact sfL1_has_of_sub_d2 ro hnd (callees := []) (f := lk_nat_beq)
    (by
      have h := rtCoreEnv_sub5_m (hNm.trans lkNameMod_sub_core_m) (List.nil_sublist _)
        (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
      simpa only [List.append_nil, List.nil_append] using h)
    (by t_kernel_rfl) lk_nat_beq_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_nat_beq_ro_wp _ xs m Q _ hs)
theorem sfCanonΓL1_has_name_eq_ro (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec := by
  have hObj : List.Sublist [lk_obj_tag, lk_ctor_get] lkObj_fns :=
    list_sublist_of_filter_eq_m (fun f => f.name == "lk_obj_tag" || f.name == "lk_ctor_get") rfl
  have hMpz : List.Sublist [lk_nat_beq] lkMpz_fns :=
    list_sublist_of_filter_eq_m (·.name == "lk_nat_beq") rfl
  have hNm : List.Sublist [lk_string_eq, lk_name_hash, lk_name_eq] lkName_fns :=
    list_sublist_of_filter_eq_m (fun f =>
      f.name == "lk_string_eq" || f.name == "lk_name_hash" || f.name == "lk_name_eq") rfl
  have h1 : List.Sublist ([lk_obj_tag, lk_ctor_get] ++ [lk_nat_beq]) lkMpzBridgeMod.fns := by
    dsimp only [lkMpzBridgeMod]
    have hL := (List.nil_sublist c0MultiHeapMod.fns).append (List.nil_sublist lkMpzLimbPrims)
    simpa only [List.nil_append] using (hL.append hObj).append hMpz
  have hCore : List.Sublist
      [lk_obj_tag, lk_ctor_get, lk_nat_beq, lk_string_eq, lk_name_hash, lk_name_eq]
      lkCoreFullMod.fns := by
    have h2 : List.Sublist
        (([lk_obj_tag, lk_ctor_get] ++ [lk_nat_beq]) ++ [lk_string_eq, lk_name_hash, lk_name_eq])
        lkNameMod.fns := h1.append hNm
    simpa only [List.cons_append, List.nil_append] using h2.trans lkNameMod_sub_core_m
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_obj_tag, lk_ctor_get, lk_nat_beq, lk_string_eq, lk_name_hash])
    (f := lk_name_eq)
    (by
      have h := rtCoreEnv_sub5_m hCore (List.nil_sublist _) (List.nil_sublist _)
        (List.nil_sublist _) (List.nil_sublist _)
      simpa only [List.append_nil, List.nil_append, List.cons_append] using h)
    (by t_kernel_rfl) lk_name_eq_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => Env.ProofsUpstreamBase.lk_name_eq_wp _
      (sfCanonΓL1_has_name_hash ro hnd) (FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd)
      (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd) (sfCanonΓL1_has_string_eq ro hnd)
      (sfCanonΓL1_has_nat_beq_ro ro hnd) xs m Q _ hs)
theorem sfCanonΓL1_has_sf_env_find_local (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_env_find_local" lkSfEnvFindLocalSpec := by
  have hNm : List.Sublist [lk_name_hash, lk_name_eq] lkName_fns :=
    list_sublist_of_filter_eq_m (fun f => f.name == "lk_name_hash" || f.name == "lk_name_eq") rfl
  have hCore : List.Sublist [lk_name_hash, lk_name_eq] lkCoreFullMod.fns :=
    ((List.nil_sublist lkMpzBridgeMod.fns).append hNm).trans lkNameMod_sub_core_m
  have hEnv : List.Sublist [lk_sf_env_find_local] lkSfEnvLocalCore_fns :=
    list_sublist_of_filter_eq_m (·.name == "lk_sf_env_find_local") rfl
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_name_hash, lk_name_eq])
    (f := lk_sf_env_find_local)
    (by
      have h := rtCoreEnv_sub5_m hCore hEnv (List.nil_sublist _) (List.nil_sublist _)
        (List.nil_sublist _)
      simpa only [List.append_nil, List.nil_append] using h)
    (by t_kernel_rfl) lk_sf_env_find_local_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_sf_env_find_local_wp _
      (sfCanonΓL1_has_name_hash ro hnd) (sfCanonΓL1_has_name_eq_ro ro hnd) xs m Q _ hs)
private theorem sc_flag_sub_rtCoreEnv_m {f : Fn} (h : List.Sublist [f] lkStd3CleanFlags_fns) :
    List.Sublist [f] lkSfRtCoreEnv_fns := by
  have hSc : List.Sublist [f] lkStd3CleanCache_fns :=
    h.trans (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _)
  simpa only [List.append_nil, List.nil_append] using
    rtCoreEnv_sub5_m (List.nil_sublist _) (List.nil_sublist _) hSc
      (List.nil_sublist _) (List.nil_sublist _)
theorem sfCanonΓL1_has_env_clean_valid_full (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_clean_valid" lkEnvCleanValidSpec :=
  sfL1_has_of_sub_d2 ro hnd (callees := []) (f := lk_env_clean_valid)
    (sc_flag_sub_rtCoreEnv_m (list_sublist_of_filter_eq_m (·.name == "lk_env_clean_valid") rfl))
    (by t_kernel_rfl) lk_env_clean_valid_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_env_clean_valid_wp _ xs m Q _ hs)
theorem sfCanonΓL1_has_env_pins_cache_hit (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_pins_cache_hit" lkEnvPinsCacheHitSpec :=
  sfL1_has_of_sub_d2 ro hnd (callees := []) (f := lk_env_pins_cache_hit)
    (sc_flag_sub_rtCoreEnv_m (list_sublist_of_filter_eq_m (·.name == "lk_env_pins_cache_hit") rfl))
    (by t_kernel_rfl) lk_env_pins_cache_hit_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_env_pins_cache_hit_wp _ xs m Q _ hs)
theorem sfCanonΓL1_has_env_pins_cache_set (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_pins_cache_set" lkEnvPinsCacheSetSpec :=
  sfL1_has_of_sub_d2 ro hnd (callees := []) (f := lk_env_pins_cache_set)
    (sc_flag_sub_rtCoreEnv_m (list_sublist_of_filter_eq_m (·.name == "lk_env_pins_cache_set") rfl))
    (by t_kernel_rfl) lk_env_pins_cache_set_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_env_pins_cache_set_wp _ xs m Q _ hs)
theorem sfCanonΓL1_has_ro_check_pin_entry (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_check_pin_entry" lkRoCheckPinEntrySpec := by
  have hMem : lk_ro_check_pin_entry ∈ lkWpHookMod.fns :=
    (list_sublist_of_filter_eq_m (·.name == "lk_ro_check_pin_entry") rfl).subset
      (List.mem_singleton_self _)
  have hSpecMem : (⟨"lk_ro_check_pin_entry", [i64, i64, i32, i64], [i32],
      lkRoCheckPinEntrySpec, false⟩ : SpecEntry) ∈ lkWpHookFullSpecs :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_append_right _ (by simp [lkHookEnvSpecs])))))
  exact fun xs m Q X hs => sfCanonΓL1_embeds_wpHook ro hnd lk_ro_check_pin_entry hMem
    (by t_kernel_rfl) xs m Q X X
    (Env.Sat.has_of_noExit_false lkWpHookFullEnv_sat hSpecMem rfl xs m Q X hs)
private theorem lkRoCheckPinEntrySpec_mono_m : SpecMono lkRoCheckPinEntrySpec :=
  fun _ _ _ _ _ _ ⟨m_ro, gci, eci, pp, cp, ms, ws, R, h1, h2, h3, h4, h5, h6, h7⟩ hi =>
    ⟨m_ro, gci, eci, pp, cp, ms, ws, R, h1, h2, h3, h4, h5, h6,
      fun r ws' m' a b c d => hi _ _ (h7 r ws' m' a b c d)⟩
/-- Real compiled `lk_sf_verify_env_pinned` spec inside `sfCanonΓL1` (`0` mocks!). -/
abbrev lkSfVerifyEnvPinnedRealSpec : Spec [i64, i64, i64, i64] [i32] :=
  lkSfVerifyEnvPinnedSpec lkEnvCleanValidSpec lkEnvPinsCacheHitSpec lkEnvPinsCacheSetSpec
    c0MheapMallocSpec c0MheapFreeSpec lkSfEnvFindLocalSpec lkRoCheckPinEntrySpec
private theorem lkSfPinLoopSpec_mono_m {env pins wl : BitVec 64} {idx : Nat}
    {ps : List (BitVec 64 × BitVec 64 × BitVec 32)} {m : Mem 64} {K1 K2 : Post [i32]}
    (hi : ∀ r m', K1 r m' → K2 r m')
    (h : lkSfPinLoopSpec lkSfEnvFindLocalSpec lkRoCheckPinEntrySpec env pins wl idx ps m K1) :
    lkSfPinLoopSpec lkSfEnvFindLocalSpec lkRoCheckPinEntrySpec env pins wl idx ps m K2 := by
  induction ps generalizing idx m with
  | nil => exact hi _ _ h
  | cons hd tl ih =>
    rcases hd with ⟨nm, expCi, pk⟩
    refine ⟨h.1, lkSfEnvFindLocalSpec_mono _ _ _ _ _ _ h.2 fun ⟨got, ⟨⟩⟩ m1 h1 => ?_⟩
    dsimp only at h1 ⊢; by_cases hg : got = 0#64; · rw [ite_eq_left hg] at h1 ⊢; exact hi _ _ h1
    · rw [ite_eq_right hg] at h1 ⊢
      refine ⟨h1.1, lkRoCheckPinEntrySpec_mono_m _ _ _ _ _ _ h1.2 fun ⟨pok, ⟨⟩⟩ m2 h2 => ?_⟩
      dsimp only at h2 ⊢; by_cases hp : pok = 0#32; · rw [ite_eq_left hp] at h2 ⊢; exact hi _ _ h2
      · rw [ite_eq_right hp] at h2 ⊢; exact ih h2
theorem lkSfVerifyEnvPinnedRealSpec_mono : SpecMono lkSfVerifyEnvPinnedRealSpec := by
  rintro ⟨rt, env, pins, numPins, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  have hSlow : ∀ pk mS, lkSfVerifyEnvPinnedSlow lkEnvPinsCacheSetSpec c0MheapMallocSpec
      c0MheapFreeSpec lkSfEnvFindLocalSpec lkRoCheckPinEntrySpec rt env pins numPins pk mS Q1 →
      lkSfVerifyEnvPinnedSlow lkEnvPinsCacheSetSpec c0MheapMallocSpec
      c0MheapFreeSpec lkSfEnvFindLocalSpec lkRoCheckPinEntrySpec rt env pins numPins pk mS Q2 := by
    intro pk mS hs; dsimp only [lkSfVerifyEnvPinnedSlow, lkCps] at hs ⊢
    refine c0MheapMallocSpec_mono_d2 _ _ _ _ _ _ hs fun ⟨raw, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
    by_cases hr : raw = 0#64; · rw [ite_eq_left hr] at h1 ⊢; exact hi _ _ h1
    · rw [ite_eq_right hr] at h1 ⊢; rcases h1 with ⟨w0, w1, w2, Rw, hmw, hk2⟩
      refine ⟨w0, w1, w2, Rw, hmw, fun m2 hm2 => let ⟨ps, hpl, hpf, hlp⟩ := hk2 m2 hm2
        ⟨ps, hpl, hpf, lkSfPinLoopSpec_mono_m (fun ⟨ok, ⟨⟩⟩ m3 h3 =>
          c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ h3 fun () m4 h4 => by
            by_cases hc : ok ≠ 0#32 ∧ pk ≠ 0#64
            · rw [ite_eq_left hc] at h4 ⊢
              exact lkEnvPinsCacheSetSpec_mono _ _ _ _ _ _ h4 fun () m5 => hi _ m5
            · rw [ite_eq_right hc] at h4 ⊢; exact hi _ _ h4) hlp⟩⟩
  dsimp only [lkSfVerifyEnvPinnedRealSpec, lkSfVerifyEnvPinnedSpec, lkCps] at h ⊢
  by_cases h0 : rt = 0#64 ∨ env = 0#64; · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  rw [ite_eq_right h0] at h ⊢; rcases h with ⟨up, R0, hm0, hbr⟩; refine ⟨up, R0, hm0, ?_⟩
  by_cases hup : up ≠ 0#64; · rw [ite_eq_left hup] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right hup] at hbr ⊢
  by_cases hpn : pins = 0#64 ∨ numPins = 0#64; · rw [ite_eq_left hpn] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right hpn] at hbr ⊢
  refine lkEnvCleanValidSpec_mono _ _ _ _ _ _ hbr fun ⟨cv, ⟨⟩⟩ m0 h0b => ?_; dsimp only at h0b ⊢
  by_cases hcv : cv ≠ 0#32 ∧ numPins.ule 65535#64 = true
  · rw [ite_eq_left hcv] at h0b ⊢; rcases h0b with ⟨ps0, hpl, hpe, hph⟩
    refine ⟨ps0, hpl, hpe, lkEnvPinsCacheHitSpec_mono _ _ _ _ _ _ hph fun ⟨hit, ⟨⟩⟩ m0b h0c => ?_⟩
    dsimp only at h0c ⊢; by_cases hh : hit ≠ 0#32; · rw [ite_eq_left hh] at h0c ⊢; exact hi _ _ h0c
    · rw [ite_eq_right hh] at h0c ⊢; exact hSlow _ _ h0c
  · rw [ite_eq_right hcv] at h0b ⊢; exact hSlow _ _ h0b
theorem sfCanonΓL1_has_verify_env_pinned (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec := by
  have hM : List.Sublist [c0_mheap_malloc, c0_mheap_free] c0MultiHeapMod.fns :=
    list_sublist_of_filter_eq_m (fun f => f.name == "c0_mheap_malloc" || f.name == "c0_mheap_free")
      rfl
  have hCore : List.Sublist [c0_mheap_malloc, c0_mheap_free] lkCoreFullMod.fns :=
    ((hM.trans (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _) |>.trans
      (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _)).trans
      lkNameMod_sub_core_m
  have hEnv : List.Sublist [lk_sf_env_find_local] lkSfEnvLocalCore_fns :=
    list_sublist_of_filter_eq_m (·.name == "lk_sf_env_find_local") rfl
  have hScF : List.Sublist [lk_env_clean_valid, lk_env_pins_cache_hit, lk_env_pins_cache_set]
      lkStd3CleanFlags_fns :=
    list_sublist_of_filter_eq_m (fun f => f.name == "lk_env_clean_valid" ||
      f.name == "lk_env_pins_cache_hit" || f.name == "lk_env_pins_cache_set") rfl
  have hSc : List.Sublist [lk_env_clean_valid, lk_env_pins_cache_hit, lk_env_pins_cache_set]
      lkStd3CleanCache_fns :=
    hScF.trans (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _)
  have hWp : List.Sublist [lk_ro_check_pin_entry] lkWpHookMod.fns :=
    list_sublist_of_filter_eq_m (·.name == "lk_ro_check_pin_entry") rfl
  have hGate : List.Sublist [lk_sf_verify_env_pinned] lkSfGateSrc_fns :=
    list_sublist_of_filter_eq_m (·.name == "lk_sf_verify_env_pinned") rfl
  have hDec : List.Sublist [lk_sf_verify_env_pinned] lkSfDecodeLayer1_fns :=
    ((List.nil_sublist _).append hGate).trans (List.sublist_append_left _ _) |>.trans
      (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _)
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [c0_mheap_malloc, c0_mheap_free, lk_sf_env_find_local, lk_env_clean_valid,
      lk_env_pins_cache_hit, lk_env_pins_cache_set, lk_ro_check_pin_entry])
    (f := lk_sf_verify_env_pinned)
    (by have h := rtCoreEnv_sub5_m hCore hEnv hSc hWp hDec
        simpa only [List.cons_append, List.nil_append] using h)
    (by t_kernel_rfl) lk_sf_verify_env_pinned_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sf_verify_env_pinned_wp _ lkEnvCleanValidSpec_mono
      lkEnvPinsCacheHitSpec_mono lkEnvPinsCacheSetSpec_mono c0MheapMallocSpec_mono_d2
      c0MheapFreeSpec_mono_d2 lkSfEnvFindLocalSpec_mono lkRoCheckPinEntrySpec_mono_m
      (sfCanonΓL1_has_env_clean_valid_full ro hnd) (sfCanonΓL1_has_env_pins_cache_hit ro hnd)
      (sfCanonΓL1_has_env_pins_cache_set ro hnd) (sfCanonΓL1_has_mheap_malloc ro hnd)
      (sfCanonΓL1_has_mheap_free ro hnd) (sfCanonΓL1_has_sf_env_find_local ro hnd)
      (sfCanonΓL1_has_ro_check_pin_entry ro hnd) xs m Q _ hs)
/-- Direct `SF-C1` bridge: `lk_sf_decode_mode_v_blob.body` is realized in `sfCanonΓL1`! -/
theorem sfCanonΓL1_has_decode_mode_v_blob_live (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_decode_mode_v_blob"
      (univDecodeModeVBlobSpec lkDecodeModel) :=
  sfCanonΓL1_has_decode_mode_v_blob_univ ro hnd
theorem lkCpp0AccelHooksInitSpec_mono_m : SpecMono lkCpp0AccelHooksInitSpec :=
  fun _ _ _ _ _ _ ⟨R, hm, hk⟩ hi => ⟨R, hm, fun m' hm' => hi _ _ (hk m' hm')⟩
/-- Lift `lk_cpp0_accel_hooks_init` (`lkCpp0AccelHooksInitSpec`) directly into `sfCanonΓ1b`! -/
theorem sfCanonΓ1b_has_accel_hooks_init {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    (modeV : Bool) (ro : RoState) :
    (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro).Has "lk_cpp0_accel_hooks_init"
      lkCpp0AccelHooksInitSpec := by
  have hxb : EnvXFree (sfCanonΓL1 L1Mod ro) := by unfold sfCanonΓL1; exact foldFnEnv_xFree _ _ _ _
  unfold sfCanonΓ1b
  exact foldFnEnv_has_of_wpRoInd_split (pre := [lk_tc_set_err])
    (post := lkTcAccel_fns.drop 1 ++ lkTcAccelLive_fns) hxb (by decide)
    (fun xs m Q hs => lk_cpp0_accel_hooks_init_wpRoInd ro _ _ xs m Q _ hs)
    lkCpp0AccelHooksInitSpec_xfree
/-- Lift any `sfCanonΓ1b` capability (e.g. `lk_cpp0_accel_hooks_init`) into `sf3bEnvAt ... pre`. -/
theorem sf3b_prefix_of_1b {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) (modeV : Bool) (ro : RoState)
    {pre : List Fn} {g : Sym} {a b : List Ty} {S : Spec a b}
    (hg1b : g ∈ lkSfAccHookMod.fns.map Fn.name)
    (h1b : (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro).Has g S)
    (hnin3aH : g ∉ lkSfIndHelperSrc_fns.map Fn.name)
    (hnin3aP : g ∉ sf3aPostFns.map Fn.name)
    (hnin3bp : g ∉ lkSfAdCbSrc_fns.map Fn.name)
    (hninPre : g ∉ pre.map Fn.name) :
    (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro pre).Has g S := by
  intro xs m Q X hs
  dsimp only [sf3bEnvAt]; rw [foldFnEnv_eq_of_not_mem hninPre]
  have h123 := (List.nodup_append.mp (List.nodup_append.mp deps.hAllNodup).1).1
  have hnin2 : g ∉ L2Mod.fns.map Fn.name := fun hm =>
    (List.nodup_append.mp h123).2.2 g (List.mem_append_right _ hg1b) g hm rfl
  have h2 : sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro g a b xs m Q
      (fun _ _ _ _ => False) := by
    unfold sfCanonΓ2 extendSemEnv; rw [ite_eq_right hnin2]
    have hxf1b : EnvXFree (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro) := by
      unfold sfCanonΓ1b; exact foldFnEnv_xFree _ _ _ _
    exact hxf1b g a b xs m Q X _ (h1b xs m Q X hs)
  exact sfCanonΓ3bPre_of_Γ2 modeV ro hnin3aH hnin3aP hnin3bp h2
theorem lkSfCheckFileModeVSpec_mono (ro : RoState)
    {S_stInit : Spec [i64, i64, i64, i64] [i32]} {S_stDest : Spec [i64] []}
    {S_file : Spec [i64, i64, i64, i64, i64] [i32]}
    (hSi : SpecMono S_stInit) (hSd : SpecMono S_stDest) (hFl : SpecMono S_file) :
    SpecMono (lkSfCheckFileModeVSpec ro c0MheapMallocSpec c0MheapFreeSpec S_stInit S_stDest
      lkCpp0AccelHooksInitSpec S_file) := by
  rintro ⟨rt, decls, nDecls, mv, outHits, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkSfCheckFileModeVSpec, lkCps] at h ⊢
  by_cases h0 : rt = 0#64 ∨ mv = 0#64; · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  rw [ite_eq_right h0] at h ⊢; rcases h with ⟨en, Re, hme, hbr⟩; refine ⟨en, Re, hme, ?_⟩
  by_cases hen : en = 0#32; · rw [ite_eq_left hen] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right hen] at hbr ⊢
  refine c0MheapMallocSpec_mono_d2 _ _ _ _ _ _ hbr fun ⟨blk, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases hbk : blk = 0#64; · rw [ite_eq_left hbk] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right hbk] at h1 ⊢
  refine hSi _ _ _ _ _ _ h1 fun ⟨ok, ⟨⟩⟩ m2 h2 => ?_; dsimp only at h2 ⊢
  by_cases hok : ok = 0#32
  · rw [ite_eq_left hok] at h2 ⊢; exact c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ h2 fun () m3 => hi _ m3
  rw [ite_eq_right hok] at h2 ⊢
  rcases h2 with ⟨rslNm, evNm, resOk, prodMk, csW, cs, pins, numPins, en2, pad2, pCb, pExec,
    c0, c1, c2, c3, t0, t1, t2, t3, t4, t5, t6,
    u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, Rm, hCb, hEx, hm2, hk3⟩
  refine ⟨rslNm, evNm, resOk, prodMk, csW, cs, pins, numPins, en2, pad2, pCb, pExec,
    c0, c1, c2, c3, t0, t1, t2, t3, t4, t5, t6,
    u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, Rm, hCb, hEx, hm2, fun m3 hm3 =>
      lkCpp0AccelHooksInitSpec_mono_m _ _ _ _ _ _ (hk3 m3 hm3) fun () _ h4 =>
        hFl _ _ _ _ _ _ h4 fun ⟨rc, ⟨⟩⟩ m5 h5 => by
          have hDone : ∀ m6, lkCps S_stDest (blk, ()) (fun () m7 =>
              lkCps c0MheapFreeSpec (rt, blk, ()) (fun () m8 => Q1 (rc, ()) m8) m7) m6 →
              lkCps S_stDest (blk, ()) (fun () m7 =>
              lkCps c0MheapFreeSpec (rt, blk, ()) (fun () m8 => Q2 (rc, ()) m8) m7) m6 :=
            fun _ hm6 => hSd _ _ _ _ _ _ hm6 fun () _ hm7 =>
              c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ hm7 fun () m8 => hi _ m8
          by_cases ho : outHits = 0#64
          · rw [ite_eq_left ho] at h5 ⊢; exact hDone m5 h5
          · rw [ite_eq_right ho] at h5 ⊢; rcases h5 with ⟨hits, oldOut, Rh, hm5, hk6⟩
            exact ⟨hits, oldOut, Rh, hm5, fun m6 hm6 => hDone m6 (hk6 m6 hm6)⟩⟩
/-- Lift `lk_sf_check_file_mode_v` (`lkSfCheckFileModeVSpec`) directly into
`sf3bEnvAt ... sf3bPreRunArena` (plugging straight into `sfCanonΓ_has_run_arena_decoded_gen`!). -/
theorem sf3b_has_check_file_mode_v_gen {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns) (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {S_stInit : Spec [i64, i64, i64, i64] [i32]} (hStIM : SpecMono S_stInit)
    (hStIXf : S_stInit.XFree)
    (hStI : (semAt (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro) maxB).Has
      "lk_tc_state_init" S_stInit)
    {S_stDest : Spec [i64] []} (hStDM : SpecMono S_stDest) (hStDXf : S_stDest.XFree)
    (hStD : (semAt (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro) maxB).Has
      "lk_tc_state_destroy" S_stDest)
    {S_decl : Spec [i64, i64, i64, i64, i32, i64] [i32]} (hDcM : SpecMono S_decl)
    (hDecl : (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclsHooks).Has
      "lk_sf_check_decl_hooks" S_decl) :
    (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreRunArena).Has
      "lk_sf_check_file_mode_v"
      (lkSfCheckFileModeVSpec ro c0MheapMallocSpec c0MheapFreeSpec S_stInit S_stDest
        lkCpp0AccelHooksInitSpec
        (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec lkEnvDestroySpec
          (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec S_stInit S_stDest
            S_decl))) := by
  have hxb : EnvXFree (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) := by
    unfold sfCanonΓ3bPre; exact foldFnEnv_xFree _ _ _ _
  have hFile := sf3b_has_check_file_from_empty_gen deps api hL2Sub modeV ro hL1Le hndRt
    hStIM hStIXf hStI hStDM hStDXf hStD hDcM hDecl
    (rest := [lk_sf_check_decls_native, lk_sf_check_file_native]) (by decide)
  have hFileM := lkSfCheckFileFromEmptySpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    sfEnvInitSpec_mono_d2 lkEnvDestroySpec_mono_d2
    (lkSfCheckDeclsHooksSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
      hStIM hStDM hDcM)
  have hStIMem : lk_tc_state_init ∈ lkSfTcEngineSccMod.fns :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨lk_tc_state_init, List.mem_filter.mpr
      ⟨by simp [TypeChecker.Engine.lkTcEngineOwn_fns, lkTcState_fns, lkTcStateSrc_fns], rfl⟩, rfl⟩)
  have hStDMem : lk_tc_state_destroy ∈ lkSfTcEngineSccMod.fns :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨lk_tc_state_destroy, List.mem_filter.mpr
      ⟨by simp [TypeChecker.Engine.lkTcEngineOwn_fns, lkTcState_fns, lkTcStateSrc_fns], rfl⟩, rfl⟩)
  exact foldFnEnv_has_of_wpRoInd_split (pre := sf3bPreModeV) (post := []) hxb (by decide)
    (fun xs m Q hs => lk_sf_check_file_mode_v_wp ro _ _ c0MheapMallocSpec_mono_d2
      c0MheapFreeSpec_mono_d2 hStIM hStDM lkCpp0AccelHooksInitSpec_mono_m hFileM
      (sf3b_prefix_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_mheap_malloc ro hndRt)
        (by decide) (by decide) (by decide) (by decide))
      (sf3b_prefix_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_mheap_free ro hndRt)
        (by decide) (by decide) (by decide) (by decide))
      (sf3b_prefix_of_L2 api hL2Sub modeV ro hStIMem hStI hStIXf
        (by decide) (by decide) (by decide) (by decide))
      (sf3b_prefix_of_L2 api hL2Sub modeV ro hStDMem hStD hStDXf
        (by decide) (by decide) (by decide) (by decide))
      (sf3b_prefix_of_1b deps modeV ro (by decide) (sfCanonΓ1b_has_accel_hooks_init modeV ro)
        (by decide) (by decide) (by decide) (by decide))
      (by simpa [sf3bPreModeV, List.append_assoc] using hFile) xs m Q _ hs) (fun _ _ _ _ _ h => h)

/-! ## 2. Unified `lkSfFullMod` + `lkSfNativeBinMod` (`16` fns) & `SF-4a` Wiring -/
/-- Unified `CodeSpecEnv` combining `sf3bAdCode` (Pass-2 SingleFile indirect callbacks) with
`SF-4a`'s parametric `lkSfNativeBinsCodeSpec ro bins` for ANY `bins : List VerifiedNativeBin`! -/
@[expose] def sfFullWithNativeBinCodeSpec (L1Mod L2PlainMod L2Mod : Module)
    (semL2Plain semL2 : Env → Env) (modeV : Bool) (ro : RoState)
    (bins : List VerifiedNativeBin) : CodeSpecEnv :=
  sfUnionCodeSpec (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
    (lkSfNativeBinsCodeSpec ro bins)
/-- Unified compiled semantic environment folding all `16` functions of `lkSfNativeBinMod`
(`NativeBinCb.lean`) directly over `sfCanonΓ` (`lkSfFullMod` / SWAR `lkSfFullSwarMod`)! -/
@[expose] def sfFullWithNativeBinΓ (L1Mod L2PlainMod L2Mod : Module)
    (semL2Plain semL2 : Env → Env) (modeV : Bool) (ro : RoState)
    (bins : List VerifiedNativeBin) : Env :=
  foldFnEnv ro (sfFullWithNativeBinCodeSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro bins)
    (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) lkSfNativeBinMod.fns
attribute [local irreducible] sfFullWithNativeBinCodeSpec sfFullWithNativeBinΓ
@[expose] def nbPreZero : List Fn :=
  [lk_sf_nb_ro_str_eq_slice, lk_sf_nb_find_seg_start, lk_sf_nb_ro_name_eq_dotted,
   lk_sf_nb_table_find]
@[expose] def nbPreAllocWork : List Fn :=
  nbPreZero ++ [lk_sf_nb_zero_bytes, lk_sf_nb_extract_args, lk_sf_nb_recognize_trigger,
    lk_sf_nb_mk_app_borrowed_nat, lk_sf_nb_mk_u64_expr, lk_sf_nb_mk_expected_type,
    lk_sf_nb_check_proof, lk_sf_nb_alloc_copy_buf]
@[expose] def nbPreRunBin : List Fn := nbPreAllocWork ++ [lk_sf_nb_alloc_zero_work]
@[expose] def nbPreCbGates : List Fn := nbPreRunBin ++ [lk_sf_nb_run_bin]
@[expose] def nbPreNativeBinCb : List Fn := nbPreCbGates ++ [lk_sf_nb_cb_gates]
private theorem nbMod_eq_preCb :
    lkSfNativeBinMod.fns = nbPreNativeBinCb ++ lk_sf_native_bin_cb :: [] := rfl
/-- Lift ANY `sfCanonΓ` capability untouched into `sfFullWithNativeBinΓ` when `g ∉ pre`. -/
theorem sfFullWithNativeBinΓ_of_canon {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} (modeV : Bool) (ro : RoState)
    (bins : List VerifiedNativeBin) {pre : List Fn} {g : Sym} {a b : List Ty} {S : Spec a b}
    (hC : (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has g S)
    (hnin : g ∉ pre.map Fn.name) :
    (foldFnEnv ro
      (sfFullWithNativeBinCodeSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro bins)
      (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) pre).Has g S := by
  intro xs m Q X hs; rw [foldFnEnv_eq_of_not_mem hnin]
  have hxb : EnvXFree (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) := by
    unfold sfCanonΓ; exact foldFnEnv_xFree _ _ _ _
  exact hxb g a b xs m Q X _ (hC xs m Q X hs)
/-- Lift `SF-4a`'s `lk_sf_native_bin_cb_wp` directly into unified `sfFullWithNativeBinΓ` wired to
REAL `lk_sf_verify_env_pinned`, REAL `c0_mheap_{malloc,free}`, REAL `lk_sf_nb_zero_bytes`,
REAL `lk_sf_nb_alloc_zero_work`, REAL `lk_sf_nb_run_bin` (with `lkSfNativeBinsCodeSpec ro bins`),
and REAL `lk_sf_nb_cb_gates`! -/
theorem sfFullWithNativeBinΓ_has_native_bin_cb {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) (modeV : Bool) (ro : RoState)
    (bins : List VerifiedNativeBin)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {S_recog : Spec [i64, i64, i64, i64] [i32]} {S_std3 : Spec [i64, i64, i64] [i32]}
    {S_chkPrf : Spec [i64, i64, i64] [i32]}
    {S_allocCp : Spec [i64, i64, i64] [i64]} {S_mkU64 : Spec [i64, i64, i64] [i64]}
    (hRcM : SpecMono S_recog) (hStM : SpecMono S_std3) (hCpM : SpecMono S_chkPrf)
    (hAcM : SpecMono S_allocCp) (hU6M : SpecMono S_mkU64)
    (hRecog : (foldFnEnv ro
      (sfFullWithNativeBinCodeSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro bins)
      (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) nbPreNativeBinCb).Has
      "lk_sf_nb_recognize_trigger" S_recog)
    (hStd3 : (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
      "lk_sf_check_expr_std3" S_std3)
    (hChkPrf : (foldFnEnv ro
      (sfFullWithNativeBinCodeSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro bins)
      (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) nbPreCbGates).Has
      "lk_sf_nb_check_proof" S_chkPrf)
    (hAllocCp : (foldFnEnv ro
      (sfFullWithNativeBinCodeSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro bins)
      (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) nbPreRunBin).Has
      "lk_sf_nb_alloc_copy_buf" S_allocCp)
    (hMkU64 : (foldFnEnv ro
      (sfFullWithNativeBinCodeSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro bins)
      (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) nbPreRunBin).Has
      "lk_sf_nb_mk_u64_expr" S_mkU64) :
    (sfFullWithNativeBinΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro bins).Has
      "lk_sf_native_bin_cb"
      (lkSfNativeBinCbSpec S_recog
        (lkSfNbCbGatesSpec S_std3 lkSfVerifyEnvPinnedRealSpec S_chkPrf
          (lkSfNbRunBinSpec ro
            (sfFullWithNativeBinCodeSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro bins)
            S_allocCp (lkSfNbAllocZeroWorkSpec c0MheapMallocSpec lkSfNbZeroBytesSpec)
            c0MheapFreeSpec S_mkU64))) := by
  let Γc := sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro
  let Ψ := sfFullWithNativeBinCodeSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro bins
  let S_aw := lkSfNbAllocZeroWorkSpec c0MheapMallocSpec lkSfNbZeroBytesSpec
  let S_rb := lkSfNbRunBinSpec ro Ψ S_allocCp S_aw c0MheapFreeSpec S_mkU64
  have hxb : EnvXFree Γc := by dsimp only [Γc]; unfold sfCanonΓ; exact foldFnEnv_xFree _ _ _ _
  have hZero : (foldFnEnv ro Ψ Γc nbPreAllocWork).Has
      "lk_sf_nb_zero_bytes" lkSfNbZeroBytesSpec := by
    change (foldFnEnv ro Ψ Γc (nbPreZero ++ lk_sf_nb_zero_bytes ::
      [lk_sf_nb_extract_args, lk_sf_nb_recognize_trigger, lk_sf_nb_mk_app_borrowed_nat,
       lk_sf_nb_mk_u64_expr, lk_sf_nb_mk_expected_type, lk_sf_nb_check_proof,
       lk_sf_nb_alloc_copy_buf])).Has _ _
    exact foldFnEnv_has_of_wpRoInd_split hxb (by decide)
      (fun xs m Q hs => lk_sf_nb_zero_bytes_wp ro _ _ xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hAllocWork : (foldFnEnv ro Ψ Γc nbPreRunBin).Has "lk_sf_nb_alloc_zero_work" S_aw :=
    foldFnEnv_has_of_wpRoInd_split (pre := nbPreAllocWork) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_nb_alloc_zero_work_wp ro _ _ c0MheapMallocSpec_mono_d2
        lkSfNbZeroBytesSpec_mono (sfFullWithNativeBinΓ_of_canon modeV ro bins
          (sfCanonΓ_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_mheap_malloc ro hndRt)
            (by decide) (by decide) (by decide) (by decide)) (by decide))
        hZero xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hAwM : SpecMono S_aw := by
    rintro ⟨rt, wcap, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [S_aw, lkSfNbAllocZeroWorkSpec, lkCps] at h ⊢
    refine c0MheapMallocSpec_mono_d2 _ _ _ _ _ _ h fun ⟨raw, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
    by_cases hr : raw = 0#64; · rw [ite_eq_left hr] at h1 ⊢; exact hi _ _ h1
    · rw [ite_eq_right hr] at h1 ⊢
      exact lkSfNbZeroBytesSpec_mono _ _ _ _ _ _ h1 fun () m2 => hi _ m2
  have hRunBin : (foldFnEnv ro Ψ Γc nbPreCbGates).Has "lk_sf_nb_run_bin" S_rb :=
    foldFnEnv_has_of_wpRoInd_split (pre := nbPreRunBin) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_nb_run_bin_wp ro _ _ hAcM hAwM c0MheapFreeSpec_mono_d2 hU6M
        hAllocCp hAllocWork (sfFullWithNativeBinΓ_of_canon modeV ro bins
          (sfCanonΓ_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_mheap_free ro hndRt)
            (by decide) (by decide) (by decide) (by decide)) (by decide))
        hMkU64 xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hRbM : SpecMono S_rb := by
    rintro ⟨rt, wctx, nctx, ⟨⟩⟩ m Q1 Q2 _ _ ⟨trBuf, tbl, idx, b0N, b0L, b1L, wcap, R0, hm0, hAc0⟩ hi
    have hOomM : ∀ (err : BitVec 32) (mx : Mem 64),
        sfPropOomToWctx wctx err mx (fun m' => Q1 (0#64, ()) m') →
        sfPropOomToWctx wctx err mx (fun m' => Q2 (0#64, ()) m') := by
      intro err mx ho; dsimp only [sfPropOomToWctx] at ho ⊢; by_cases he : err = 15#32
      · rw [ite_eq_left he] at ho ⊢; rcases ho with ⟨old, R, hm, hk⟩
        exact ⟨old, R, hm, fun m' hm' => hi _ _ (hk m' hm')⟩
      · rw [ite_eq_right he] at ho ⊢; exact hi _ _ ho
    refine ⟨trBuf, tbl, idx, b0N, b0L, b1L, wcap, R0, hm0,
      hAcM _ _ _ _ _ _ hAc0 fun ⟨b0R, ⟨⟩⟩ m1 h1 => ?_⟩; dsimp only at h1 ⊢
    by_cases hb0 : b0R = 0#64; · rw [ite_eq_left hb0] at h1 ⊢; exact hOomM 15#32 m1 h1
    rw [ite_eq_right hb0] at h1 ⊢; rcases h1 with ⟨b1N, R1, hm1, hAc1⟩
    refine ⟨b1N, R1, hm1, hAcM _ _ _ _ _ _ hAc1 fun ⟨b1R, ⟨⟩⟩ m2 h2 => ?_⟩; dsimp only at h2 ⊢
    by_cases hb1 : b1R = 0#64
    · rw [ite_eq_left hb1] at h2 ⊢
      exact c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ h2 fun () m3 => hOomM 15#32 m3
    rw [ite_eq_right hb1] at h2 ⊢; dsimp only [lkCps] at h2 ⊢
    refine hAwM _ _ _ _ _ _ h2 fun ⟨wR, ⟨⟩⟩ m3 h3 => ?_; dsimp only at h3 ⊢
    by_cases hw : wR = 0#64
    · rw [ite_eq_left hw] at h3 ⊢
      exact c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ h3 fun () _ h4 =>
        c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ h4 fun () m5 => hOomM 15#32 m5
    rw [ite_eq_right hw] at h3 ⊢; rcases h3 with ⟨fnPtr, Rf, hfnRo, hPsi⟩
    refine ⟨fnPtr, Rf, hfnRo, ?_⟩
    have hPsiM : ∀ {P1 P2 : Post [i64]}, (∀ r m', P1 r m' → P2 r m') →
        Ψ fnPtr qbe3Sig [i64] (b0R, b0L, b1R, b1L, wR, wcap, ()) m3 P1 (fun _ _ _ _ => False) →
        Ψ fnPtr qbe3Sig [i64] (b0R, b0L, b1R, b1L, wR, wcap, ()) m3 P2 (fun _ _ _ _ => False) := by
      intro P1 P2 imp hP; dsimp only [Ψ] at hP ⊢; unfold sfFullWithNativeBinCodeSpec at hP ⊢
      rcases hP with hL | ⟨bin, hmem, ha, hb, haddr, hnb⟩
      · dsimp only [sf3bAdCode, sfAdCodeSpec, sfUnionCodeSpec, sfFnsCodeSpec,
          sfSingletonCodeSpec, sfModeVCodeSpec] at hL
        rcases hL with ⟨f, hf, ha, _, _⟩ | ⟨_, hb, _⟩ | ⟨_, hb, _⟩ | ⟨ha, _, _⟩
        · have hne : lkSfAdCbSrc_fns.all (fun g => decide (g.as ≠ qbe3Sig)) = true := by decide
          exact absurd ha.symm (of_decide_eq_true (List.all_eq_true.mp hne f hf))
        · cases hb
        · cases hb
        · cases ha
      · refine Or.inr ⟨bin, hmem, ha, hb, haddr, ?_⟩; dsimp only at hnb ⊢
        rcases hnb with ⟨b0, b1, wc, hwp, R, e0, e1, e2, p0, p1, p2, al2, fit, wl, nw, hm, hQ⟩
        exact ⟨b0, b1, wc, hwp, R, e0, e1, e2, p0, p1, p2, al2, fit, wl, nw, hm,
          fun m' hm' => imp _ _ (hQ m' hm')⟩
    refine hPsiM (fun ⟨rc, ⟨⟩⟩ _ h4 =>
      c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ h4 fun () _ h5 =>
      c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ h5 fun () _ h6 =>
      c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ h6 fun () _ ⟨u64H, Ru, hmu, hU6c⟩ =>
        ⟨u64H, Ru, hmu, hU6M _ _ _ _ _ _ hU6c fun ⟨outE, ⟨⟩⟩ m8 h8 => by
          dsimp only at h8 ⊢; by_cases ho0 : outE = 0#64
          · rw [ite_eq_left ho0] at h8 ⊢; exact hOomM 15#32 m8 h8
          · rw [ite_eq_right ho0] at h8 ⊢; exact hi _ _ h8⟩) hPsi
  have hCbGates : (foldFnEnv ro Ψ Γc nbPreNativeBinCb).Has "lk_sf_nb_cb_gates"
      (lkSfNbCbGatesSpec S_std3 lkSfVerifyEnvPinnedRealSpec S_chkPrf S_rb) :=
    foldFnEnv_has_of_wpRoInd_split (pre := nbPreCbGates) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_nb_cb_gates_wp ro _ _ hStM lkSfVerifyEnvPinnedRealSpec_mono hCpM hRbM
        (sfFullWithNativeBinΓ_of_canon modeV ro bins hStd3 (by decide))
        (sfFullWithNativeBinΓ_of_canon modeV ro bins
          (sfCanonΓ_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_verify_env_pinned ro hndRt)
            (by decide) (by decide) (by decide) (by decide)) (by decide))
        hChkPrf hRunBin xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hGtM : SpecMono (lkSfNbCbGatesSpec S_std3 lkSfVerifyEnvPinnedRealSpec S_chkPrf S_rb) := by
    rintro ⟨rt, wctx, nctx, ⟨⟩⟩ m Q1 Q2 _ _ ⟨env, trBuf, proofE, R0, hm0, hStd⟩ hi
    refine ⟨env, trBuf, proofE, R0, hm0, hStM _ _ _ _ _ _ hStd fun ⟨so, ⟨⟩⟩ m1 h1 => ?_⟩
    dsimp only at h1 ⊢; by_cases hso : so = 0#32; · rw [ite_eq_left hso] at h1 ⊢; exact hi _ _ h1
    rw [ite_eq_right hso] at h1 ⊢; rcases h1 with ⟨pins, np, R1, hm1, hPn⟩
    dsimp only [lkCps] at hPn ⊢
    refine ⟨pins, np, R1, hm1,
      lkSfVerifyEnvPinnedRealSpec_mono _ _ _ _ _ _ hPn fun ⟨po, ⟨⟩⟩ m2 h2 => ?_⟩
    dsimp only at h2 ⊢; by_cases hpo : po = 0#32; · rw [ite_eq_left hpo] at h2 ⊢; exact hi _ _ h2
    rw [ite_eq_right hpo] at h2 ⊢
    refine hCpM _ _ _ _ _ _ h2 fun ⟨co, ⟨⟩⟩ m3 h3 => ?_; dsimp only at h3 ⊢
    by_cases hco : co = 0#32; · rw [ite_eq_left hco] at h3 ⊢; exact hi _ _ h3
    rw [ite_eq_right hco] at h3 ⊢; exact hRbM _ _ _ _ _ _ h3 hi
  unfold sfFullWithNativeBinΓ; rw [nbMod_eq_preCb]
  exact foldFnEnv_has_of_wpRoInd_split hxb (by decide)
    (fun xs m Q hs => lk_sf_native_bin_cb_wp ro _ _ hRcM hGtM hRecog hCbGates xs m Q _ hs)
    (fun _ _ _ _ _ h => h)
/-- Direct `SF-4a` soundness & `whnf`-conservativity bridge for any registered `bin ∈ bins`
dispatched inside `sfFullWithNativeBinΓ`: composes `lk_sf_native_bin_cb_sound_bounded8` +
`lk_sf_native_bin_whnf_conservative_bounded8` with `0` extra hypotheses beyond `std3`! -/
theorem sfFullWithNativeBin_whnf_conservative_bounded8
    {ns : Qbe3KernelNames} {C : NativeBinSyntaxCodec} {bins : List VerifiedNativeBin}
    {lkenv : LkEnv} {bud : VBudget} {env : Spec.VEnv}
    (hwf : WFStd3B (fun k => k ≤ 8) bud env)
    (hpin : LkEnvPinnedForNativeBins ns C bins (lkTrSpecGateB8 bud env lkenv) lkenv)
    (hfaith : VEnvFaithfulNativeBins.{10} (fun k => k ≤ 8) ns C bins bud env)
    (hFalse : env.constants stdFalseName = some ⟨0, .sort .zero⟩)
    {bin : VerifiedNativeBin} (hbin : bin ∈ bins)
    {b0 b1 : ByteArray} {workCap : Nat} {h : LkExpr} {rc : UInt64}
    (hgate : lkQbe3ProofGateB8 bud env lkenv true h
      (lkMkNbExpectedSingletonType ns C bin b0 b1 workCap))
    (hrc_exec : ∀ hwpSem : Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap),
      rc = evalNativeBinRc bin.unit.mod bin.fn b0 b1 workCap hwpSem)
    (hhWf : ∀ h', TrExprS env lkenv [] .empty h h' → h'.WF 0 0) :
    ∃ (hwpSem : Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap)) (h' : VExpr),
      rc = evalNativeBinRc bin.unit.mod bin.fn b0 b1 workCap hwpSem ∧
      LkDefEqRel lkenv (lkMkEvalNativeBinRcApp C bin b0 b1 workCap h) (C.lkUInt64 rc) ∧
      (¬ ∃ t, HasTypeB (fun k => k ≤ 8)
        (budWithQbe3Rules bud (fun df => df = nativeBinWhnfRule C bin b0 b1 workCap h' rc))
        (env.addDefEqs (fun df => df = nativeBinWhnfRule C bin b0 b1 workCap h' rc))
        0 (fun _ => 0) [] t (.const stdFalseName [])) := by
  obtain ⟨hwpSem, h', hrcEq, _, _, hdefLk, hValid⟩ :=
    lk_sf_native_bin_cb_sound_bounded8 hwf hpin hfaith hbin hgate hrc_exec hhWf
  have ⟨_, _, hCons⟩ := lk_sf_native_bin_whnf_conservative_bounded8 hwf hValid hFalse
  exact ⟨hwpSem, h', hrcEq, hdefLk, hCons⟩

/-! ## 2b. Conjunctive `SF-C1` DecodeBridge Embedding -/
/-- X-free pointwise conjunction of two `Spec`s. -/
@[expose] def specConj {as bs : List Ty} (S₁ S₂ : Spec as bs) : Spec as bs :=
  fun xs m Q _ =>
    ∃ Q₁ Q₂, S₁ xs m Q₁ (fun _ _ _ _ => False) ∧ S₂ xs m Q₂ (fun _ _ _ _ => False) ∧
      ∀ r m', Q₁ r m' → Q₂ r m' → Q r m'
theorem specConj_mono {as bs : List Ty} {S₁ S₂ : Spec as bs} : SpecMono (specConj S₁ S₂) :=
  fun _ _ _ _ _ _ ⟨Q₁, Q₂, h₁, h₂, hQ⟩ hi => ⟨Q₁, Q₂, h₁, h₂, fun r m' a b => hi r m' (hQ r m' a b)⟩
private def EnvConj (Γ : Env) : Prop :=
  ∀ f as bs xs m Q₁ Q₂ X₁ X₂, Γ f as bs xs m Q₁ X₁ → Γ f as bs xs m Q₂ X₂ →
    Γ f as bs xs m (fun r m' => Q₁ r m' ∧ Q₂ r m') (fun g cs ys m' => X₁ g cs ys m' ∧ X₂ g cs ys m')
private def ProdPlainD (D : Ctx Cont (ContG (Unit × Unit))) : Prop :=
  ∀ q ∈ D, ∀ xs m, q.2.2 xs m ((), ()) → q.2.1 xs m
private def tupToProdG : {sig : List (List Ty)} → Tup Cont sig → Tup (ContG (Unit × Unit)) sig
  | [], () => ()
  | _ :: _, (j, js) => (fun xs m _ => j xs m, tupToProdG js)
private theorem tupToProdG_get : {sig : List (List Ty)} → (Js : Tup Cont sig) →
    {ts : List Ty} → (i : Member ts sig) → (tupToProdG Js).get i = fun xs m _ => Js.get i xs m
  | _ :: _, (_, _), _, .here => rfl
  | _ :: _, (_, js), _, .there i => tupToProdG_get js i
private theorem prodPlainD_zip_toProdG : {sig : List (List Ty)} → (Js : Tup Cont sig) →
    ProdPlainD (Tup.zip Js (tupToProdG Js))
  | [], () => fun _ h => nomatch h
  | _ :: _, (_, js) => fun q hq =>
    (List.mem_cons.mp hq).elim (fun h _ _ hp => h ▸ hp) (prodPlainD_zip_toProdG js q)
private theorem prodPlainD_append {D₁ D₂ : Ctx Cont (ContG (Unit × Unit))}
    (h₁ : ProdPlainD D₁) (h₂ : ProdPlainD D₂) : ProdPlainD (D₁ ++ D₂) := fun q hq =>
  (List.mem_append.mp hq).elim (h₁ q) (h₂ q)
private theorem wp_of_wpGen_prod_plain_aux {Γ₁ Γ₂ Γ : Env}
    (hΓ : ∀ f as bs xs m Q₁ Q₂ X₁ X₂, Γ₁ f as bs xs m Q₁ X₁ → Γ₂ f as bs xs m Q₂ X₂ →
      Γ f as bs xs m (fun r m' => Q₁ r m' ∧ Q₂ r m')
        (fun g cs ys m' => X₁ g cs ys m' ∧ X₂ g cs ys m')) :
    ∀ {rs : List Ty} {G : Ctx Val Val} {D : Ctx Cont (ContG (Unit × Unit))}
      {e₁ : Expr Val Cont rs} {e₂ : Expr Val (ContG (Unit × Unit)) rs},
      Wf G D e₁ e₂ → ∀ {Q : Post rs} {X : XPost}, DiagV G → ProdPlainD D → ∀ m,
        wpGen (ObsSem.plain.prod ObsSem.plain) ((WpEnvG.ofEnv Γ₁).Prod (WpEnvG.ofEnv Γ₂))
          (fun r m' _ => Q r m') (fun g cs ys m' _ => X g cs ys m') e₂ m ((), ()) →
        wp Γ Q X e₁ m := by
  intro rs G D e₁ e₂ hwf
  induction hwf using Wf.induct with
  | let_ hop _ ih =>
    intro Q X hG hD m h; cases hop with | mk code hargs =>
    simp only [wp, wpGen, Op.wp, ObsSem.prod, ObsSem.plain] at h ⊢; rw [trel_vals hG hargs]
    exact OpCode.wp_mono code _ (fun r hr => ih r r (hG.append r) hD m hr) h
  | roAddr _ _ _ | fnAddr _ _ _ | callInd _ _ _ _ | hlt =>
    intro _ _ _ _ _ h; simp only [wpGen, ObsSem.prod, ObsSem.plain] at h; exact h.1.elim
  | load _ ha _ ih =>
    intro Q X hG hD m h; simp only [wp, wpGen, ObsSem.prod, ObsSem.plain] at h ⊢
    rcases h with ⟨v, hld, hk⟩; rw [argRel_val hG ha]; exact ⟨v, hld, ih v v (hG.cons v) hD m hk⟩
  | store hv ha _ ih =>
    intro Q X hG hD m h; simp only [wp, wpGen, ObsSem.prod, ObsSem.plain] at h ⊢
    rw [argRel_val hG hv, argRel_val hG ha]; exact ⟨h.1, ih hG hD _ h.2⟩
  | call _ hargs _ ih =>
    intro Q X hG hD m h
    simp only [wp, wpGen, ObsSem.prod, ObsSem.plain, WpEnvG.Prod, SpecG.Prod,
      WpEnvG.ofEnv, Spec.toG] at h ⊢
    rcases h with ⟨P, E, ⟨P₁, P₂, E₁, E₂, h₁, h₂, hP, hE⟩, hk, hx⟩; rw [trel_vals hG hargs]
    exact ⟨fun r m' => P₁.toPlain r m' ∧ P₂.toPlain r m',
      fun g cs ys m' => E₁.toPlain g cs ys m' ∧ E₂.toPlain g cs ys m', hΓ _ _ _ _ _ _ _ _ _ h₁ h₂,
      fun r m' ⟨a, b⟩ => ih r r (hG.append r) hD m' (hk r m' ((), ()) (hP r m' () () a b)),
      fun g cs ys m' ⟨a, b⟩ => hx g cs ys m' ((), ()) (hE g cs ys m' () () a b)⟩
  | callTable _ hidx hargs _ ih =>
    intro Q X hG hD m h
    simp only [wp, wpGen, ObsSem.prod, ObsSem.plain, WpEnvG.Prod, SpecG.Prod,
      WpEnvG.ofEnv, Spec.toG] at h ⊢
    rcases h with ⟨f, hlu, P, E, ⟨P₁, P₂, E₁, E₂, h₁, h₂, hP, hE⟩, hk, hx⟩
    rw [argRel_val hG hidx, trel_vals hG hargs]
    exact ⟨f, hlu, fun r m' => P₁.toPlain r m' ∧ P₂.toPlain r m',
      fun g cs ys m' => E₁.toPlain g cs ys m' ∧ E₂.toPlain g cs ys m', hΓ _ _ _ _ _ _ _ _ _ h₁ h₂,
      fun r m' ⟨a, b⟩ => ih r r (hG.append r) hD m' (hk r m' ((), ()) (hP r m' () () a b)),
      fun g cs ys m' ⟨a, b⟩ => hx g cs ys m' ((), ()) (hE g cs ys m' () () a b)⟩
  | @stackalloc _ _ size _ ts _ body₂ _ k₂ _ _ ihb ihk =>
    intro Q X hG hD m ⟨hok, h⟩; refine ⟨hok, fun p bs hal hlen m_all hsep done₁ hdone₁ => ?_⟩
    have hdone₂ : ∀ res m_out (w : Unit × Unit),
        (∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧
          wpGen (ObsSem.plain.prod ObsSem.plain) ((WpEnvG.ofEnv Γ₁).Prod (WpEnvG.ofEnv Γ₂))
            (fun r m' _ => Q r m') (fun g cs ys m' _ => X g cs ys m') (k₂ res) m' w) →
        done₁ res m_out := fun res m_out ⟨(), ()⟩ ⟨m', hm', hkr⟩ =>
      hdone₁ res m_out ⟨m', hm', ihk res res (hG.append res) hD m' hkr⟩
    have hRelD : ProdPlainD [⟨ts, done₁, fun xs m _ => done₁ xs m⟩] := fun q hq _ _ h => by
      rcases List.mem_singleton.mp hq with rfl; exact h
    exact ihb p p done₁ (fun xs m _ => done₁ xs m)
      (Q := fun r m_out => ∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧ Q r m')
      (X := fun g cs xs m_out => (Std.ExtHashMap.sep (X g cs xs) (region p size)) m_out)
      (hG.cons (t := i64) p) hRelD m_all
      (h p bs hal hlen m_all hsep (fun xs m _ => done₁ xs m) hdone₂)
  | jnz hc _ _ iht ihe =>
    intro Q X hG hD m h; simp only [wp, wpGen, ObsSem.prod, ObsSem.plain] at h ⊢
    rw [argRel_val hG hc]; exact ⟨fun ht => iht hG hD m (h.1 ht), fun hf => ihe hG hD m (h.2 hf)⟩
  | jump hj hargs =>
    intro Q X hG hD m h; simp only [wp, wpGen, ObsSem.prod, ObsSem.plain] at h ⊢
    rw [trel_vals hG hargs]; exact hD _ hj _ m h
  | ret hvs | exit _ hargs =>
    intro Q X hG _ m h; simp only [wp, wpGen, ObsSem.prod, ObsSem.plain] at h ⊢
    first | rwa [trel_vals hG hvs] | rwa [trel_vals hG hargs]
  | group _ _ ihb ihk =>
    intro Q X hG hD m h Js₁ hcl1; simp only [wpGen] at h
    have hD' : ProdPlainD (Tup.zip Js₁ (tupToProdG Js₁) ++ _) :=
      prodPlainD_append (prodPlainD_zip_toProdG Js₁) hD
    refine ihk Js₁ (tupToProdG Js₁) hG hD' m (h (tupToProdG Js₁) ?_)
    rw [closedG_iff]; rw [closed_iff] at hcl1; intro ts i xs m' ⟨(), ()⟩ hw2; rw [tupToProdG_get]
    exact hcl1 i xs m' (ihb Js₁ (tupToProdG Js₁) i xs xs (hG.append xs) hD' m' hw2)
/-- Per-function conjunction theorem for `Func.wp` (`0` extra hypotheses, `<= std3`)! -/
theorem func_wp_conj_of_env {Γ₁ Γ₂ Γ : Env}
    (hΓ : ∀ f as bs xs m Q₁ Q₂ X₁ X₂, Γ₁ f as bs xs m Q₁ X₁ → Γ₂ f as bs xs m Q₂ X₂ →
      Γ f as bs xs m (fun r m' => Q₁ r m' ∧ Q₂ r m')
        (fun g cs ys m' => X₁ g cs ys m' ∧ X₂ g cs ys m'))
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    {args : Tup Val as} {m : Mem 64} {Q₁ Q₂ : Post rs} {X₁ X₂ : XPost}
    (h₁ : f.wp Γ₁ args m Q₁ X₁) (h₂ : f.wp Γ₂ args m Q₂ X₂) :
    f.wp Γ args m (fun r m' => Q₁ r m' ∧ Q₂ r m')
      (fun g cs ys m' => X₁ g cs ys m' ∧ X₂ g cs ys m') :=
  wp_of_wpGen_prod_plain_aux hΓ (hf Val Val Cont (ContG (Unit × Unit)) args args) (diag_zip args)
    (fun _ h => nomatch h) m
    (Func.wpGen_conj_prod ObsSem.plain_mono ObsSem.plain_mono hf
      ((Func.wp_iff_wpGen hf).mp h₁) ((Func.wp_iff_wpGen hf).mp h₂))
private def foldWpEnv : List Fn → Env
  | [] => fun _ _ _ _ _ _ _ => False
  | f :: fs =>
    let Γ := foldWpEnv fs
    fun g a b xs m Q X =>
      if g = f.name then ∃ (ha : a = f.as) (hb : b = f.rs), f.body.wp Γ (ha ▸ xs) m (hb ▸ Q) X
      else Γ g a b xs m Q X
private theorem foldWpEnv_conj : ∀ (fns : List Fn), (∀ f ∈ fns, f.Wf) → EnvConj (foldWpEnv fns)
  | [], _ => fun _ _ _ _ _ _ _ _ _ h => False.elim h
  | f :: fs, hwf => by
    have hIH := foldWpEnv_conj fs fun g hg => hwf g (List.mem_cons_of_mem _ hg)
    intro g a b xs m Q₁ Q₂ X₁ X₂ h₁ h₂; dsimp only [foldWpEnv] at h₁ h₂ ⊢
    by_cases he : g = f.name
    · rw [ite_eq_left he] at h₁ h₂ ⊢
      rcases h₁ with ⟨rfl, rfl, h1⟩; rcases h₂ with ⟨_, _, h2⟩
      exact ⟨rfl, rfl, func_wp_conj_of_env hIH (hwf f (List.mem_cons_self ..)) h1 h2⟩
    · rw [ite_eq_right he] at h₁ h₂ ⊢; exact hIH g a b xs m Q₁ Q₂ X₁ X₂ h₁ h₂
private theorem foldWpEnv_of_not_mem : ∀ {fns : List Fn} {g : Sym} {a b : List Ty},
    g ∉ fns.map Fn.name → ∀ xs m Q X, foldWpEnv fns g a b xs m Q X → False
  | [], _, _, _, _, _, _, _, _, h => h
  | f :: fs, g, a, b, hnin, xs, m, Q, X, h => by
    have hne : g ≠ f.name := fun heq => hnin (by simp [heq])
    dsimp only [foldWpEnv] at h; rw [ite_eq_right hne] at h
    exact foldWpEnv_of_not_mem (fun hm => hnin (List.mem_cons_of_mem _ hm)) xs m Q X h
private theorem foldWpEnv_le_step {f : Fn} {fs : List Fn} (hnin : f.name ∉ fs.map Fn.name) :
    Env.le (foldWpEnv fs) (foldWpEnv (f :: fs)) := fun g _ _ xs m Q X h => by
  have hne : g ≠ f.name := fun heq => foldWpEnv_of_not_mem hnin xs m Q X (heq ▸ h)
  dsimp only [foldWpEnv]; rw [ite_eq_right hne]; exact h
private theorem foldWpEnv_le_append : ∀ (p q : List Fn), ((p ++ q).map Fn.name).Nodup →
    Env.le (foldWpEnv q) (foldWpEnv (p ++ q))
  | [], _, _ => fun _ _ _ _ _ _ _ h => h
  | _ :: xs, q, hnd =>
    let ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    fun g a b args m Q X h =>
      foldWpEnv_le_step hx g a b args m Q X (foldWpEnv_le_append xs q hxs g a b args m Q X h)
private theorem nodup_reverse_m {α : Type _} : ∀ {xs : List α}, xs.Nodup → xs.reverse.Nodup
  | [], _ => List.nodup_nil
  | _ :: _, h => by
    rw [List.reverse_cons]
    refine List.nodup_append.mpr ⟨nodup_reverse_m (List.nodup_cons.mp h).2, by simp, ?_⟩
    intro a ha b hb heq; rcases List.mem_singleton.mp hb with rfl; subst heq
    exact (List.nodup_cons.mp h).1 (List.mem_reverse.mp ha)
private theorem foldWpEnv_mono : ∀ {fns : List Fn} {g a b xs m Q Q' X},
    (∀ r m', Q r m' → Q' r m') → foldWpEnv fns g a b xs m Q X → foldWpEnv fns g a b xs m Q' X
  | [], _, _, _, _, _, _, _, _, _, h => h
  | f :: _, g, _, _, _, m, _, _, _, hQ, h => by
    dsimp only [foldWpEnv] at h ⊢; by_cases he : g = f.name
    · rw [ite_eq_left he] at h ⊢; rcases h with ⟨rfl, rfl, hwp⟩
      exact ⟨rfl, rfl, wp_mono hQ (fun _ _ _ _ hx => hx) _ m hwp⟩
    · rw [ite_eq_right he] at h ⊢; exact foldWpEnv_mono hQ h
private theorem foldWpEnv_moduleOk_rev {Γ : Env} {M : LeanQbe.T.Module}
    (hOk : ModuleOk Γ M) (hExt : M.externs = []) :
    ModuleOk (foldWpEnv M.fns.reverse) M where
  nodup := hOk.nodup
  fnsOk := by
    intro pre f post hsp
    have ⟨hwf, hCk, _⟩ := hOk.fnsOk pre f post hsp
    refine ⟨hwf, hCk, fun xs m Q X h => ?_⟩
    have hndM : (M.fns.map Fn.name).Nodup := by
      have h0 := hOk.nodup; unfold LeanQbe.T.Module.namesNodup LeanQbe.T.Module.names at h0
      simpa [hExt, List.append_nil] using h0
    have hNdRev : (M.fns.reverse.map Fn.name).Nodup := by
      rw [List.map_reverse]; exact nodup_reverse_m hndM
    have hspRev : M.fns.reverse = post.reverse ++ f :: pre.reverse := by
      rw [hsp, List.reverse_append, List.reverse_cons, List.append_assoc]; rfl
    have hSub : ∀ (fns p q : List Fn), (fns.map Fn.name).Nodup → fns = p ++ f :: q →
        foldWpEnv fns f.name f.as f.rs xs m Q X → f.body.wp (foldWpEnv q) xs m Q X := by
      intro fns p; induction p generalizing fns with
      | nil =>
        intro q _ heq h0; subst heq; dsimp only [List.nil_append, foldWpEnv] at h0
        rw [ite_eq_left rfl] at h0; rcases h0 with ⟨_, _, hwp⟩; exact hwp
      | cons hd tl ih =>
        intro q hndF heq h0; subst heq; have ⟨hnin, hnd'⟩ := List.nodup_cons.mp hndF
        have hne : f.name ≠ hd.name := fun h1 =>
          hnin (by rw [← h1]; exact List.mem_map_of_mem (by simp))
        dsimp only [List.cons_append, foldWpEnv] at h0; rw [ite_eq_right hne] at h0
        exact ih (tl ++ f :: q) q hnd' rfl h0
    have hwpPost := hSub M.fns.reverse post.reverse pre.reverse hNdRev hspRev h
    have hle : Env.le (foldWpEnv pre.reverse) (foldWpEnv M.fns.reverse) := by
      have hEq2 : (post.reverse ++ [f]) ++ pre.reverse = M.fns.reverse := by
        simp [hspRev, List.append_assoc]
      rw [← hEq2]
      exact foldWpEnv_le_append (post.reverse ++ [f]) pre.reverse (hEq2 ▸ hNdRev)
    exact wp_conseq hle (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m hwpPost
private theorem moduleOk_into_foldWpEnv_rev {Γ : Env} {M : LeanQbe.T.Module}
    (hOk : ModuleOk Γ M) (hExt : M.externs = []) (hEx : M.exits = []) :
    ∀ f ∈ M.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X →
      foldWpEnv M.fns.reverse f.name f.as f.rs xs m Q X := by
  have hndM : (M.fns.map Fn.name).Nodup := by
    have h0 := hOk.nodup; unfold LeanQbe.T.Module.namesNodup LeanQbe.T.Module.names at h0
    simpa [hExt, List.append_nil] using h0
  have hAux : ∀ (rev post : List Fn), M.fns = rev.reverse ++ post →
      ∀ f ∈ rev, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X →
        foldWpEnv rev f.name f.as f.rs xs m Q X := by
    intro rev; induction rev with
    | nil => intro _ _ _ hf; cases hf
    | cons a tl ih =>
      intro post heq f hfRev xs m Q X hg
      have hspFns : M.fns = tl.reverse ++ a :: post := by
        simpa [List.reverse_cons, List.append_assoc] using heq
      have h1 : ((a :: tl).reverse.map Fn.name).Nodup :=
        (List.nodup_append.mp (by rw [← List.map_append, ← heq]; exact hndM)).1
      have hndRev : ((a :: tl).map Fn.name).Nodup := by
        simpa [List.map_reverse] using nodup_reverse_m h1
      have ⟨hninA, _⟩ := List.nodup_cons.mp hndRev
      rcases List.mem_cons.mp hfRev with heqF | hfTl
      · subst f
        have ⟨hwfA, hCk0, hfnA⟩ := hOk.fnsOk tl.reverse a post hspFns
        have hCk : a.callsOk (tl.reverse.map Fn.sig) [] := by
          simpa [hExt, hEx, List.append_nil] using hCk0
        have hAgree : ∀ g ca cb, (g, ca, cb) ∈ tl.reverse.map Fn.sig →
            ∀ ys m' P' E', Γ g ca cb ys m' P' E' → foldWpEnv tl g ca cb ys m' P' E' := by
          intro g ca cb hmem ys m' P' E' hcall
          obtain ⟨c, hcRev, hs⟩ := List.mem_map.mp hmem
          dsimp only [Fn.sig] at hs
          have h1 : c.name = g := congrArg Prod.fst hs
          have h2 : c.as = ca := congrArg (fun x => x.2.1) hs
          have h3 : c.rs = cb := congrArg (fun x => x.2.2) hs
          subst h1; subst h2; subst h3
          exact ih (a :: post) hspFns c (List.mem_reverse.mp hcRev) ys m' P' E' hcall
        dsimp only [foldWpEnv]; rw [ite_eq_left rfl]
        exact ⟨rfl, rfl, wp_env_agree_of_callsOk
          (hwfA Val (fun _ => Unit) Cont (fun _ => Unit) _ (Tup.units _))
          hCk hAgree _ (hfnA xs m Q X hg)⟩
      · exact foldWpEnv_le_step hninA _ _ _ _ _ _ _ (ih (a :: post) hspFns f hfTl xs m Q X hg)
  intro f hfM xs m Q X hg
  exact hAux M.fns.reverse [] (by simp) f (List.mem_reverse.mpr hfM) xs m Q X hg

private theorem lkDecodeBridge_conj_aux :
    ModuleOk (foldWpEnv lkDecodeBridgeMod.fns.reverse) lkDecodeBridgeMod ∧
    EnvConj (foldWpEnv lkDecodeBridgeMod.fns.reverse) ∧
    (∀ f ∈ lkDecodeBridgeMod.fns, ∀ xs m Q X, lkDecodeBridgeEnv f.name f.as f.rs xs m Q X →
      foldWpEnv lkDecodeBridgeMod.fns.reverse f.name f.as f.rs xs m Q X) :=
  ⟨foldWpEnv_moduleOk_rev lkDecodeBridgeMod_moduleOk rfl,
   foldWpEnv_conj lkDecodeBridgeMod.fns.reverse fun g hg =>
     let ⟨pre, post, hsp⟩ := List.append_of_mem (List.mem_reverse.mp hg)
     (lkDecodeBridgeMod_moduleOk.fnsOk pre g post hsp).1,
   moduleOk_into_foldWpEnv_rev lkDecodeBridgeMod_moduleOk rfl rfl⟩

/-- **Conjunctive Layer-1 Embedding (`sfCanonΓL1_embeds_decodeBridge_conj`):**
embeds ANY pair of `lkDecodeBridgeEnv` derivations for ANY live `f ∈ lkDecodeBridgeMod.fns` into a
SINGLE conjoined derivation in `sfCanonΓL1 lkSfRtLiveMod ro`, with ZERO extra hypotheses! -/
theorem sfCanonΓL1_embeds_decodeBridge_conj (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    ∀ f ∈ lkDecodeBridgeMod.fns, sfIsLiveName f.name = true →
      ∀ xs m Q₁ Q₂ E₁ E₂ E',
        lkDecodeBridgeEnv f.name f.as f.rs xs m Q₁ E₁ →
        lkDecodeBridgeEnv f.name f.as f.rs xs m Q₂ E₂ →
        sfCanonΓL1 lkSfRtLiveMod ro f.name f.as f.rs xs m
          (fun r m' => Q₁ r m' ∧ Q₂ r m') E' := fun f hfDb hLive xs m Q₁ Q₂ E₁ E₂ E' h1 h2 =>
  sfCanonΓL1_embeds_decodeBridge_of_moduleOk lkDecodeBridge_conj_aux.1 ro hnd f hfDb hLive xs m _ _
    E' (lkDecodeBridge_conj_aux.2.1 f.name f.as f.rs xs m Q₁ Q₂ E₁ E₂
      (lkDecodeBridge_conj_aux.2.2 f hfDb xs m Q₁ E₁ h1)
      (lkDecodeBridge_conj_aux.2.2 f hfDb xs m Q₂ E₂ h2))

private theorem lkDecodeBridgeExtraFns_len_m : lkDecodeBridgeExtraFns.length = 141 := by
  t_kernel_rfl
private theorem lkDecodeBridgeExtraSpecs_len_m : lkDecodeBridgeExtraSpecs.length = 141 := by
  t_kernel_rfl

private theorem sfCanonΓL1_has_db_extra_conj (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) (k : Nat) (hk0 : k < 141) (f : Fn)
    (hf : lkDecodeBridgeExtraFns[k]'(lkDecodeBridgeExtraFns_len_m.symm ▸ hk0) = f)
    (hlive : sfIsLiveName f.name = true) {S : Spec f.as f.rs}
    (hspec : lkDecodeBridgeExtraSpecs[k]'(lkDecodeBridgeExtraSpecs_len_m.symm ▸ hk0) =
      ⟨f.name, f.as, f.rs, S, false⟩) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name (specConj S S) := by
  rintro xs m Q X ⟨Q₁, Q₂, h1, h2, hQ⟩
  have hSat := Env.Sat.has_of_noExit_false lkDecodeBridgeEnv_sat
    (List.mem_append_right _ (hspec ▸ List.getElem_mem (lkDecodeBridgeExtraSpecs_len_m.symm ▸ hk0)))
    rfl
  have hfDb : f ∈ lkDecodeBridgeMod.fns :=
    List.mem_append_right _ (hf ▸ List.getElem_mem (lkDecodeBridgeExtraFns_len_m.symm ▸ hk0))
  exact sfCanonΓL1_embeds_decodeBridge_of_moduleOk lkDecodeBridge_conj_aux.1 ro hnd f hfDb hlive
    xs m Q _ X (foldWpEnv_mono (fun r m' ⟨a, b⟩ => hQ r m' a b)
      (lkDecodeBridge_conj_aux.2.1 f.name f.as f.rs xs m Q₁ Q₂ _ _
        (lkDecodeBridge_conj_aux.2.2 f hfDb xs m Q₁ _ (hSat xs m Q₁ _ h1))
        (lkDecodeBridge_conj_aux.2.2 f hfDb xs m Q₂ _ (hSat xs m Q₂ _ h2))))

theorem sfCanonΓL1_has_decode_file_conj (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_decode_file"
      (specConj (univDecodeFileSpec lkDecodeModel) (univDecodeFileSpec lkDecodeModel)) :=
  sfCanonΓL1_has_db_extra_conj ro hnd 136 (by decide) lk_sf_decode_file rfl (by t_kernel_rfl) rfl

theorem sfCanonΓL1_has_decode_mode_v_blob_conj (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_decode_mode_v_blob"
      (specConj (univDecodeModeVBlobSpec lkDecodeModel)
        (univDecodeModeVBlobSpec lkDecodeModel)) :=
  sfCanonΓL1_has_db_extra_conj ro hnd 140 (by decide) lk_sf_decode_mode_v_blob rfl
    (by t_kernel_rfl) rfl

/-! ## 3. Top-Level Mode-V Arena Driver Soundness & `lkSfArenaAbiModeV` `hbodySpec` Bridge -/

/-- Convert `(lkSfHookCfgMem (blk+216) ... ⋆ lkSfWpTriggerMem (blk+248) ... ⋆
lkSfModeVCtxMem (blk+296) ...)` to `region (blk + 216#64) 184`. -/
theorem lkSfModeVBlockMid_to_region184 {blk c0 c1 c2 c3 t2 t3 t4 t5 t6
    u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 : BitVec 64} {t0 t1 : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkSfHookCfgMem (blk + 216#64) c0 c1 c2 c3 ⋆
      lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
      lkSfModeVCtxMem (blk + 296#64) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 ⋆ R) m) :
    (region (blk + 216#64) 184 ⋆ R) m := by
  have h32 : (region (blk + 216#64) 32 ⋆ (lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
      lkSfModeVCtxMem (blk + 296#64) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 ⋆ R)) m :=
    sf_array64_to_region (vs := [c0, c1, c2, c3]) (by simp) (by
      unfold lkSfHookCfgMem at hm; simp only [array64, BitVec.add_assoc] at hm ⊢
      framecalc using hm)
  have h40 : (region (blk + 256#64) 40 ⋆ (region (blk + 216#64) 32 ⋆
      cell (t := i32) (blk + 248#64) t0 ⋆ cell (t := i32) (blk + 252#64) t1 ⋆
      lkSfModeVCtxMem (blk + 296#64) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 ⋆ R)) m :=
    sf_array64_to_region (vs := [t2, t3, t4, t5, t6]) (by simp) (by
      unfold lkSfWpTriggerMem at h32; simp only [array64, BitVec.add_assoc] at h32 ⊢
      framecalc using h32)
  have h104 : (region (blk + 296#64) 104 ⋆ (region (blk + 216#64) 32 ⋆
      cell (t := i32) (blk + 248#64) t0 ⋆ cell (t := i32) (blk + 252#64) t1 ⋆
      region (blk + 256#64) 40 ⋆ R)) m :=
    sf_array64_to_region (vs := [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12]) (by simp)
      (by unfold lkSfModeVCtxMem at h40; simp only [array64, BitVec.add_assoc] at h40 ⊢
          framecalc using h40)
  have ht0 := sep_mono (P := cell (t := i32) (blk + 248#64) t0)
    (fun _ => cell_to_region (b := 4)) (by fperm h104 : (cell (t := i32) (blk + 248#64) t0 ⋆
      (region (blk + 216#64) 32 ⋆ cell (t := i32) (blk + 252#64) t1 ⋆ region (blk + 256#64) 40 ⋆
       region (blk + 296#64) 104 ⋆ R)) m)
  have ht1 := sep_mono (P := cell (t := i32) (blk + 252#64) t1)
    (fun _ => cell_to_region (b := 4)) (by fperm ht0 : (cell (t := i32) (blk + 252#64) t1 ⋆
      (region (blk + 216#64) 32 ⋆ region (blk + 248#64) 4 ⋆ region (blk + 256#64) 40 ⋆
       region (blk + 296#64) 104 ⋆ R)) m)
  have hm1 := sf_region_merge (a := blk + 216#64) (n₁ := 32) (n₂ := 4) (by decide)
    (by simp only [BitVec.add_assoc]; fperm ht1)
  have hm2 := sf_region_merge (a := blk + 216#64) (n₁ := 36) (n₂ := 4) (by decide)
    (by simp only [BitVec.add_assoc]; fperm hm1)
  have hm3 := sf_region_merge (a := blk + 216#64) (n₁ := 40) (n₂ := 40) (by decide)
    (by simp only [BitVec.add_assoc]; fperm hm2)
  exact sf_region_merge (a := blk + 216#64) (n₁ := 80) (n₂ := 104) (by decide)
    (by simp only [BitVec.add_assoc]; fperm hm3)

/-- Convert `lkAccelHooksMem p ...` (`48` bytes) to `region p 48`. -/
theorem lkAccelHooksMem_to_region48 {p cb cbCtx hits misses rejected : BitVec 64}
    {inHook wpMode : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkAccelHooksMem p cb cbCtx inHook wpMode hits misses rejected ⋆ R) m) :
    (region p 48 ⋆ R) m := by
  have h16 : (region p 16 ⋆ (cell (t := i32) (p + 16#64) inHook ⋆
      cell (t := i32) (p + 20#64) wpMode ⋆ cell64 (p + 24#64) hits ⋆
      cell64 (p + 32#64) misses ⋆ cell64 (p + 40#64) rejected ⋆ R)) m :=
    sf_array64_to_region (vs := [cb, cbCtx]) (by simp) (by
      unfold lkAccelHooksMem at hm; simp only [array64] at hm ⊢; framecalc using hm)
  have h24 : (region (p + 24#64) 24 ⋆ (region p 16 ⋆ cell (t := i32) (p + 16#64) inHook ⋆
      cell (t := i32) (p + 20#64) wpMode ⋆ R)) m :=
    sf_array64_to_region (vs := [hits, misses, rejected]) (by simp) (by
      simp only [array64] at h16 ⊢; framecalc using h16)
  have hi0 := sep_mono (P := cell (t := i32) (p + 16#64) inHook)
    (fun _ => cell_to_region (b := 4)) (by fperm h24 : (cell (t := i32) (p + 16#64) inHook ⋆
      (region p 16 ⋆ cell (t := i32) (p + 20#64) wpMode ⋆ region (p + 24#64) 24 ⋆ R)) m)
  have hi1 := sep_mono (P := cell (t := i32) (p + 20#64) wpMode)
    (fun _ => cell_to_region (b := 4)) (by fperm hi0 : (cell (t := i32) (p + 20#64) wpMode ⋆
      (region p 16 ⋆ region (p + 16#64) 4 ⋆ region (p + 24#64) 24 ⋆ R)) m)
  have hm1 := sf_region_merge (a := p) (n₁ := 16) (n₂ := 4) (by decide) (by fperm hi1)
  exact sf_region_merge (a := p) (n₁ := 24) (n₂ := 24) (by decide)
    (by fperm (sf_region_merge (a := p) (n₁ := 20) (n₂ := 4) (by decide) (by fperm hm1)))

/-- **Full-Freeing CPS Soundness for `lkSfCheckFileModeVSpec` (ANY `SpecMono S_stDest`!):**
composes `sfMHeapFrameOk_real`, `lkTcStateInitSpec_pres`, `lkCpp0AccelHooksInitSpec`, and
`lkSfCheckFileFromEmptySpec_sound_bounded_ext`! -/
theorem lkSfCheckFileModeVSpec_sound_bounded_ext {CanonAxOk : LkAxiomVal → Prop} {ro : RoState}
    {S_stDest : Spec [i64] []}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {rt declsPtr mv outHits : BitVec 64}
    {bs : List UInt8} {ds : List LkDecl} {ptrs : List (BitVec 64)}
    {H0 : LkHeapMap} {F0 : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32]}
    (hDec : sfDecodeFilePure bs = some ds)
    (hPol : SfStreamPolicyOn CanonAxOk {} Spec.VEnv.empty ds)
    (hStDM : SpecMono S_stDest) (hOutM : SpecMono S_declOut)
    (hStep : ∀ (blk envRaw stRaw : BitVec 64),
      SfLoopStepSoundB CanonAxOk sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)]) S_declIn S_declOut
        rt 0#64 stRaw envRaw declsPtr (blk + 400#64))
    (hLive0 : SfDeclsLiveIn ptrs ds H0)
    (hArr0 : (LkLiveHeapInvCore rt H0 ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0) m0)
    (hPre : lkSfCheckFileModeVSpec ro c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitSpec S_stDest
      lkCpp0AccelHooksInitSpec
      (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec lkEnvDestroySpec
        (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitSpec S_stDest
          S_declIn))
      (rt, declsPtr, BitVec.ofNat 64 ds.length, mv, outHits, ()) m0 Q (fun _ _ _ _ => False)) :
    lkSfCheckFileModeVSpec ro c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitSpec S_stDest
      lkCpp0AccelHooksInitSpec
      (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec lkEnvDestroySpec
        (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitSpec S_stDest
          S_declOut))
      (rt, declsPtr, BitVec.ofNat 64 ds.length, mv, outHits, ()) m0
      (fun (rc, ()) m' => Q (rc, ()) m' ∧ (rc = 0#32 → SfStreamSoundB8 ds))
      (fun _ _ _ _ => False) := by
  have hMh := sfMHeapFrameOk_real rt
  have hErr : ∀ (e : BitVec 32) (m' : Mem 64), e ≠ 0#32 → Q (e, ()) m' →
      Q (e, ()) m' ∧ (e = 0#32 → SfStreamSoundB8 ds) :=
    fun _ _ hne hq => ⟨hq, fun h => absurd h hne⟩
  dsimp only [lkSfCheckFileModeVSpec, lkCps] at hPre ⊢
  by_cases h0 : rt = 0#64 ∨ mv = 0#64
  · rw [ite_eq_left h0] at hPre ⊢; exact hErr 13#32 m0 (by decide) hPre
  rw [ite_eq_right h0] at hPre ⊢; rcases hPre with ⟨en, Re, hme, hbr⟩; refine ⟨en, Re, hme, ?_⟩
  by_cases hen : en = 0#32; · rw [ite_eq_left hen] at hbr ⊢; exact hErr 13#32 m0 (by decide) hbr
  rw [ite_eq_right hen] at hbr ⊢
  refine hMh.mal_mono _ _ _ _ _ _ (hMh.mal_pres (kept := []) (by decide) (by fperm hArr0 :
      (LkLiveHeapInvCore rt H0 ⋆ (SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0)) m0)
      (fun _ h => by cases h) hbr) fun ⟨blk, ⟨⟩⟩ m1 ⟨h1, hBlk1⟩ => ?_; dsimp only at h1 ⊢
  by_cases hbk : blk = 0#64; · rw [ite_eq_left hbk] at h1 ⊢; exact hErr 15#32 m1 (by decide) h1
  rw [ite_eq_right hbk] at h1 ⊢; obtain ⟨hm1a, _, _, _⟩ := hBlk1 hbk
  have hm1sp : (LkLiveHeapInvCore rt H0 ⋆ region blk 216 ⋆
      (region (blk + 216#64) 184 ⋆ region (blk + 400#64) 48 ⋆ sfScratchPad 448#64 blk ⋆
       SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0)) m1 := by
    have s1 := sf_region_split (a := blk) (n₁ := 216) (n₂ := 232) (by decide) (by fperm hm1a)
    have s2 := sf_region_split (a := blk + 216#64) (n₁ := 184) (n₂ := 48) (by decide) (by fperm s1)
    simp only [BitVec.add_assoc] at s2; fperm s2
  refine lkTcStateInitSpec_mono _ _ _ _ _ _
    (lkTcStateInitSpec_pres (kept := []) hm1sp (fun _ h => by cases h) h1)
    fun ⟨ok, ⟨⟩⟩ m2 ⟨h2, hOk2⟩ => ?_; dsimp only at h2 ⊢
  by_cases hok : ok = 0#32
  · rw [ite_eq_left hok] at h2 ⊢
    exact hMh.free_mono _ _ _ _ _ _ h2 fun () m3 h3 => hErr 15#32 m3 (by decide) h3
  rw [ite_eq_right hok] at h2 ⊢; obtain ⟨hm2a, _⟩ := hOk2 hok
  rcases h2 with ⟨rslNm, evNm, resOk, prodMk, csW, cs, pins, numPins, en2, pad2, pCb, pExec,
    c0, c1, c2, c3, t0, t1, t2, t3, t4, t5, t6,
    u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, Rm, hCb, hEx, hm2, hk3⟩
  let mvM := lkSfModeVSpecMem mv rslNm evNm resOk prodMk csW cs pins numPins en2 pad2
  let mid2 := lkSfHookCfgMem (blk + 216#64) c0 c1 c2 c3 ⋆
    lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
    lkSfModeVCtxMem (blk + 296#64) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12
  let mid3 := lkSfHookCfgMem (blk + 216#64) rslNm evNm pins numPins ⋆
    lkSfWpTriggerMem (blk + 248#64) 0#32 0#32 0#64 0#64 0#64 0#64 0#64 ⋆
    lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
      resOk prodMk csW cs pExec 0#64 0#64 0#64 0#64 0#64
  have hMvDet : ∀ mA mB, mvM mA → mvM mB → mA = mB := by
    have hEqSep : ∀ {P Q : Mem 64 → Prop}, (∀ a b, P a → P b → a = b) →
        (∀ a b, Q a → Q b → a = b) → ∀ a b, (P ⋆ Q) a → (P ⋆ Q) b → a = b := by
      intro P Q hP hQ a b ha hb
      obtain ⟨a1, b1, rfl, _, ha1, hb1⟩ := sep_iff.mp ha
      obtain ⟨a2, b2, rfl, _, ha2, hb2⟩ := sep_iff.mp hb
      rw [hP _ _ ha1 ha2, hQ _ _ hb1 hb2]
    dsimp only [mvM]; unfold lkSfModeVSpecMem
    repeat apply hEqSep
    all_goals exact fun _ _ h1 h2 => h1.symm.trans h2
  obtain ⟨mL2, mRm2, hu2, hd2, hL2, hRm2⟩ := sep_iff.mp (by fperm hm2 : ((mvM ⋆ mid2) ⋆ Rm) m2)
  obtain ⟨mMv2, mMid2, huL2, hdL2, hMv2, hMid2⟩ := sep_iff.mp hL2
  have hm2Eq : (mvM ⋆ lkSfHookCfgMem (blk + 216#64) c0 c1 c2 c3 ⋆
      lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
      lkSfModeVCtxMem (blk + 296#64) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 ⋆
      Eq mRm2) m2 := by
    have h1 : ((mvM ⋆ mid2) ⋆ Eq mRm2) m2 := sep_iff.mpr ⟨mL2, mRm2, hu2, hd2, hL2, rfl⟩
    dsimp only [mid2] at h1; fperm h1
  refine ⟨rslNm, evNm, resOk, prodMk, csW, cs, pins, numPins, en2, pad2, pCb, pExec,
    c0, c1, c2, c3, t0, t1, t2, t3, t4, t5, t6,
    u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, Eq mRm2, hCb, hEx, hm2Eq,
    fun m3 hm3 => ?_⟩
  have hm3Rm : (mvM ⋆ lkSfHookCfgMem (blk + 216#64) rslNm evNm pins numPins ⋆
      lkSfWpTriggerMem (blk + 248#64) 0#32 0#32 0#64 0#64 0#64 0#64 0#64 ⋆
      lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
        resOk prodMk csW cs pExec 0#64 0#64 0#64 0#64 0#64 ⋆ Rm) m3 :=
    sep_mono_r (fun _ h => h ▸ hRm2) hm3
  have hm3Core : (LkLiveHeapInvCore rt H0 ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆
      region (blk + 400#64) 48 ⋆ (sfTcStateInitMem blk rt 0#64 0#64 ⋆ sfScratchPad 448#64 blk ⋆
       F0 ⋆ mid3)) m3 := by
    obtain ⟨mL3, mRm3, hu3, hd3, hL3, hRm3⟩ := sep_iff.mp (by fperm hm3 :
      ((mvM ⋆ mid3) ⋆ Eq mRm2) m3)
    obtain ⟨mMv3, mMid3, huL3, hdL3, hMv3, hMid3⟩ := sep_iff.mp hL3
    have hMvEq : mMv3 = mMv2 := hMvDet mMv3 mMv2 hMv3 hMv2
    change mRm2 = mRm3 at hRm3; subst hRm3; subst hMvEq
    have hJoin : ∀ {mX mMid : Mem 64} {P : Mem 64 → Prop} {mL : Mem 64},
        mL.union mRm2 = mX → mL.inter mRm2 = ∅ →
        mMv3.union mMid = mL → mMv3.inter mMid = ∅ → P mMid →
        (P ⋆ Eq (mMv3.union mRm2)) mX := by
      intro mX mMid P mL hu hd huL hdL hPm
      have hsep : (Eq mMid ⋆ (Eq mMv3 ⋆ Eq mRm2)) mX := by
        have ht : ((Eq mMv3 ⋆ Eq mMid) ⋆ Eq mRm2) mX :=
          sep_iff.mpr ⟨mL, mRm2, hu, hd, sep_iff.mpr ⟨mMv3, mMid, huL, hdL, rfl, rfl⟩, rfl⟩
        fperm ht
      obtain ⟨x1, x2, hux, hdx, hx1, hx2⟩ := sep_iff.mp hsep
      obtain ⟨y1, y2, huy, _, hy1, hy2⟩ := sep_iff.mp hx2
      change mMid = x1 at hx1; change mMv3 = y1 at hy1; change mRm2 = y2 at hy2
      subst hx1; subst hy1; subst hy2
      exact sep_iff.mpr ⟨mMid, mMv3.union mRm2, huy ▸ hux, huy ▸ hdx, hPm, rfl⟩
    have hRep := sep_sameDom_replace
      (dom := fun k => ∃ i : Nat, i < 184 ∧ k = (blk + 216#64) + BitVec.ofNat 64 i)
      (fun _ => region_mem_iff)
      (fun _ hm => region_mem_iff (by
        have h := lkSfModeVBlockMid_to_region184 (R := emp) (by rw [sep_emp]; fperm hm)
        rwa [sep_emp] at h))
      (by fperm hm2a : ((LkLiveHeapInvCore rt H0 ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆
        region (blk + 400#64) 48 ⋆ sfTcStateInitMem blk rt 0#64 0#64 ⋆ sfScratchPad 448#64 blk ⋆
        F0) ⋆ region (blk + 216#64) 184) m2)
      (hJoin hu2 hd2 huL2 hdL2 hMid2) (hJoin hu3 hd3 huL3 hdL3 hMid3)
    fperm hRep
  rcases hk3 m3 hm3Rm with ⟨Rhk, hm3Hk, hk4⟩
  obtain ⟨mHk3, mRhk3, huHk, hdHk, hHk3, hRhk3⟩ := sep_iff.mp hm3Hk
  have hm3HkEq : (region (blk + 400#64) 48 ⋆ Eq mRhk3) m3 :=
    sep_iff.mpr ⟨mHk3, mRhk3, huHk, hdHk, hHk3, rfl⟩
  refine ⟨Eq mRhk3, hm3HkEq, fun m4 hm4 => ?_⟩
  have hm4Rhk : (lkAccelHooksMem (blk + 400#64) pCb (blk + 296#64) 0#32 1#32 0#64 0#64 0#64 ⋆
      Rhk) m4 := sep_mono_r (fun _ h => h ▸ hRhk3) hm4
  have hm4Core : (LkLiveHeapInvCore rt H0 ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆
      (sfTcStateInitMem blk rt 0#64 0#64 ⋆ sfScratchPad 448#64 blk ⋆ F0 ⋆ mid3 ⋆
       lkAccelHooksMem (blk + 400#64) pCb (blk + 296#64) 0#32 1#32 0#64 0#64 0#64)) m4 := by
    have hRep := sep_sameDom_replace
      (dom := fun k => ∃ i : Nat, i < 48 ∧ k = (blk + 400#64) + BitVec.ofNat 64 i)
      (fun _ => region_mem_iff) (fun _ => region_mem_iff)
      (by fperm hm3Core : ((LkLiveHeapInvCore rt H0 ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆
        sfTcStateInitMem blk rt 0#64 0#64 ⋆ sfScratchPad 448#64 blk ⋆ F0 ⋆ mid3) ⋆
        region (blk + 400#64) 48) m3) hm3HkEq hm4
    fperm hRep
  have hFileOut := lkSfCheckFileFromEmptySpec_sound_bounded_ext hDec hPol hStDM hOutM (hStep blk)
    hLive0 hm4Core (hk4 m4 hm4Rhk)
  refine lkSfCheckFileFromEmptySpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    sfEnvInitSpec_mono_d2 lkEnvDestroySpec_mono_d2
    (lkSfCheckDeclsHooksSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
      lkTcStateInitSpec_mono hStDM hOutM) _ _ _ _ _ _ hFileOut fun ⟨rc, ⟨⟩⟩ m5 ⟨h5, hRes5⟩ => ?_
  have hDone : ∀ m6, lkCps S_stDest (blk, ()) (fun () m7 =>
      lkCps c0MheapFreeSpec (rt, blk, ()) (fun () m8 => Q (rc, ()) m8) m7) m6 →
      lkCps S_stDest (blk, ()) (fun () m7 =>
      lkCps c0MheapFreeSpec (rt, blk, ()) (fun () m8 =>
        Q (rc, ()) m8 ∧ (rc = 0#32 → SfStreamSoundB8 ds)) m7) m6 := fun _ hm6 =>
    hStDM _ _ _ _ _ _ hm6 fun () _ hm7 =>
      c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ hm7 fun () m8 hq8 => ⟨hq8, hRes5⟩
  by_cases ho : outHits = 0#64
  · rw [ite_eq_left ho] at h5 ⊢; exact hDone m5 h5
  · rw [ite_eq_right ho] at h5 ⊢; rcases h5 with ⟨hits, oldOut, Rh, hm5, hk6⟩
    exact ⟨hits, oldOut, Rh, hm5, fun m6 hm6 => hDone m6 (hk6 m6 hm6)⟩

/-- Shorthand for Mode-V `lkSfCheckArenaNativeSpec` parameterized by `(ro, S_stDest, S_declIn)`. -/
abbrev lkSfModeVArenaSpec (ro : RoState) (S_stDest : Spec [i64] [])
    (S_declIn : Spec [i64, i64, i64, i64, i32, i64] [i32]) :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  lkSfCheckArenaNativeSpec lkRtInitSpec lkRtAddRegionSpec
    (lkSfRunArenaDecodedSpec c0MheapMallocSpec c0MheapFreeSpec
      (univDecodeFileSpec lkDecodeModel) (univDecodeModeVBlobSpec lkDecodeModel)
      (lkSfCheckFileModeVSpec ro c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitSpec S_stDest
        lkCpp0AccelHooksInitSpec
        (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec lkEnvDestroySpec
          (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitSpec S_stDest
            S_declIn)))
      (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec lkEnvDestroySpec
        (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitSpec S_stDest
          S_declIn))
      (univFreeModeVSpecSpec lkDecodeModel) (univFreeObjArraySpec lkDecodeModel))
    lkRtDestroySpec

private theorem sfWriteOptU64_mono_m {a v : BitVec 64} {m : Mem 64} {K1 K2 : Mem 64 → Prop}
    (hi : ∀ m', K1 m' → K2 m') (h : sfWriteOptU64 a v m K1) : sfWriteOptU64 a v m K2 := by
  dsimp only [sfWriteOptU64] at h ⊢; by_cases ha : a = 0#64
  · rw [ite_eq_left ha] at h ⊢; exact hi _ h
  · rw [ite_eq_right ha] at h ⊢; rcases h with ⟨old, R, hm, hk⟩
    exact ⟨old, R, hm, fun m' hm' => hi _ (hk m' hm')⟩
private theorem bagOfNzList_pos_of_mem_m {p : BitVec 64} {ps : List (BitVec 64)}
    (hm : p ∈ ps) (hne : p ≠ 0#64) : 0 < bagOfNzList ps p := by
  induction ps with
  | nil => cases hm
  | cons hd tl ih =>
    dsimp only [bagOfNzList]; by_cases h0 : hd = 0#64
    · rw [ite_eq_left h0]; rcases List.mem_cons.mp hm with rfl | htl
      · exact absurd h0 hne
      · exact ih htl
    · rw [ite_eq_right h0]; dsimp only [bagAdd, bagSingle]
      rcases List.mem_cons.mp hm with rfl | htl; · simp; omega
      · have := ih htl; omega
private theorem sep_tighten_r_m {A B : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B) m) :
    ∃ mR, (A ⋆ Eq mR) m ∧ B mR :=
  let ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp h; ⟨mB, sep_iff.mpr ⟨mA, mB, hu, hd, hA, rfl⟩, hB⟩

private theorem lkSfRunArenaDecodedSpec_mono_conj_m
    {S_mv S_plain : Spec [i64, i64, i64, i64, i64] [i32]}
    (hMvM : SpecMono S_mv) (hPlM : SpecMono S_plain) :
    SpecMono (lkSfRunArenaDecodedSpec c0MheapMallocSpec c0MheapFreeSpec
      (specConj (univDecodeFileSpec lkDecodeModel) (univDecodeFileSpec lkDecodeModel))
      (specConj (univDecodeModeVBlobSpec lkDecodeModel) (univDecodeModeVBlobSpec lkDecodeModel))
      S_mv S_plain (univFreeModeVSpecSpec lkDecodeModel) (univFreeObjArraySpec lkDecodeModel)) := by
  rintro ⟨rt0, fp, fl, mv, oh, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkSfRunArenaDecodedSpec, lkCps] at h ⊢
  refine c0MheapMallocSpec_mono_d2 _ _ _ _ _ _ h fun ⟨ab, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases hab : ab = 0#64; · rw [ite_eq_left hab] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right hab] at h1 ⊢
  rcases h1 with ⟨d0, d1, m0v, m1v, m2v, m3v, m4v, m5v, m6v, m7v, m8v, m9v, Rab, hm1, hk2⟩
  refine ⟨d0, d1, m0v, m1v, m2v, m3v, m4v, m5v, m6v, m7v, m8v, m9v, Rab, hm1, fun m2 hm2 => ?_⟩
  refine specConj_mono _ _ _ _ _ _ (hk2 m2 hm2) fun ⟨drc, ⟨⟩⟩ m3 h3 => ?_; dsimp only at h3 ⊢
  by_cases hdrc : drc ≠ 0#32
  · rw [ite_eq_left hdrc] at h3 ⊢; exact c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ h3 fun () m4 => hi _ m4
  rw [ite_eq_right hdrc] at h3 ⊢
  have hTail : ∀ (rc : BitVec 32) (m4 : Mem 64),
      lkCps (univFreeModeVSpecSpec lkDecodeModel) (rt0, ab + 16#64, ()) (fun () m5 =>
        ∃ d5 n5 Rd5, (cell64 ab d5 ⋆ cell64 (ab + 8#64) n5 ⋆ Rd5) m5 ∧
          lkCps (univFreeObjArraySpec lkDecodeModel) (rt0, d5, n5, ()) (fun () m6 =>
            lkCps c0MheapFreeSpec (rt0, ab, ()) (fun () m7 => Q1 (rc.setWidth 64, ()) m7) m6) m5)
        m4 →
      lkCps (univFreeModeVSpecSpec lkDecodeModel) (rt0, ab + 16#64, ()) (fun () m5 =>
        ∃ d5 n5 Rd5, (cell64 ab d5 ⋆ cell64 (ab + 8#64) n5 ⋆ Rd5) m5 ∧
          lkCps (univFreeObjArraySpec lkDecodeModel) (rt0, d5, n5, ()) (fun () m6 =>
            lkCps c0MheapFreeSpec (rt0, ab, ()) (fun () m7 => Q2 (rc.setWidth 64, ()) m7) m6) m5)
        m4 := fun _ _ h4 =>
    univFreeModeVSpecSpec_mono lkDecodeModel _ _ _ _ _ _ h4 fun () _ ⟨d5, n5, Rd5, hm5, h5⟩ =>
      ⟨d5, n5, Rd5, hm5, univFreeObjArraySpec_mono lkDecodeModel _ _ _ _ _ _ h5 fun () _ h6 =>
        c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ h6 fun () m7 => hi _ m7⟩
  by_cases hmv : mv ≠ 0#64
  · rw [ite_eq_left hmv] at h3 ⊢
    refine specConj_mono _ _ _ _ _ _ h3 fun ⟨mrc, ⟨⟩⟩ _ ⟨decls, nDecls, Rd, hm3b, h3b⟩ =>
      ⟨decls, nDecls, Rd, hm3b, by
        by_cases hmrc : mrc ≠ 0#32
        · rw [ite_eq_left hmrc] at h3b ⊢
          exact univFreeObjArraySpec_mono lkDecodeModel _ _ _ _ _ _ h3b fun () _ h4 =>
            c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ h4 fun () m5 => hi _ m5
        · rw [ite_eq_right hmrc] at h3b ⊢
          exact hMvM _ _ _ _ _ _ h3b fun ⟨rc, ⟨⟩⟩ m4 => hTail rc m4⟩
  · rw [ite_eq_right hmv] at h3 ⊢; rcases h3 with ⟨decls, nDecls, Rd, hm3, hPl⟩
    exact ⟨decls, nDecls, Rd, hm3, hPlM _ _ _ _ _ _ hPl fun ⟨rc, ⟨⟩⟩ m4 => hTail rc m4⟩

section ModeVDrivers
variable {CanonAxOk : LkAxiomVal → Prop} {L1Mod L2PlainMod L2Mod : Module}
  {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
  (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
  (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
    stepCost minFloor maxB semAt)
  (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns) (modeV : Bool) (ro : RoState)
  (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
  (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
  (hfl : minFloor ≤ maxB) (hsc : stepCost ≤ maxB)
include deps api hL2Sub hL1Le hndRt hfl hsc

section ModeVCommon
variable {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
  (hOutM : SpecMono S_declOut)
  (hDeclOut : (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclsHooks).Has
    "lk_sf_check_decl_hooks" S_declOut)
  {slabPtr slabLen filePtr mvPtr outHits : BitVec 64} {bs mvBs : List UInt8}
  {F_init : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i64]}
  (hMvNe : mvPtr ≠ 0#64) (hBsFit : bs.length < 2 ^ 64)
  (hMv8 : 8 ≤ mvBs.length) (hMvFit : mvBs.length < 2 ^ 64)
  (hMvTl : ∀ tl rest, univDecU64 mvBs = some (tl, rest) → 32 ≤ tl → tl ≤ 16777216 →
    tl ≤ mvBs.length)
  (hBufs0 : (bytes filePtr bs ⋆ bytes mvPtr mvBs ⋆ region slabPtr slabLen.toNat ⋆
    (if outHits = 0#64 then emp else fun m => ∃ old : BitVec 64, cell64 outHits old m) ⋆
    F_init) m0)
  (hStreamPol : ∀ ds, sfDecodeFilePure bs = some ds →
    SfStreamPolicyOn CanonAxOk {} Spec.VEnv.empty ds)
  (hStep : ∀ (blk envRaw stRaw declsPtr : BitVec 64),
    SfLoopStepSoundB CanonAxOk sfTcStateInitMem (sfScratchPad 216#64 stRaw)
      (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn S_declOut
      slabPtr 0#64 stRaw envRaw declsPtr (blk + 400#64))
include hOutM hDeclOut hMvNe hBsFit hMv8 hMvFit hMvTl hBufs0 hStreamPol hStep

/-- **Top-Level Zero-Bridge Mode-V Arena Driver WP (`lk_sf_check_arena_native_modeV_driver_wp`)**:
executes compiled `lk_sf_check_arena_native.body` directly in `sfCanonΓ` (`lkSfFullMod` AND SWAR
`lkSfFullSwarMod`) with `mvPtr ≠ 0#64`, composing `SF-C1`'s conjunctive `lk_sf_decode_file` &
`lk_sf_decode_mode_v_blob`, real `lk_sf_check_file_mode_v` (`lk_cpp0_accel_hooks_init` +
`lk_sf_check_file_from_empty`), and ANY `SpecMono S_stDest`, delivering BOTH `SfBytesSoundB8 bs`
AND `∃ mvM, univDecodeModeVBlobPure mvBs = some mvM` with ZERO `hRun`/`hFileHeap`/`hTcSt`/
`hRtInitFile`/`hAddRegFile`/`hMalAbPres`/`hDecC`! -/
theorem lk_sf_check_arena_native_modeV_driver_wp
    {S_stDest : Spec [i64] []} (hStDM : SpecMono S_stDest) (hStDXf : S_stDest.XFree)
    (hStD : (semAt (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro) maxB).Has
      "lk_tc_state_destroy" S_stDest)
    (hPre : lkSfModeVArenaSpec ro S_stDest S_declIn
      (slabPtr, slabLen, filePtr, BitVec.ofNat 64 bs.length, mvPtr, outHits, ()) m0 Q
      (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      lk_sf_check_arena_native.body
      (slabPtr, slabLen, filePtr, BitVec.ofNat 64 bs.length, mvPtr, outHits, ()) m0
      (fun (rc64, ()) m' => Q (rc64, ()) m' ∧
        (rc64 = 0#64 → SfBytesSoundB8 bs ∧ ∃ mvM, univDecodeModeVBlobPure mvBs = some mvM))
      (fun _ _ _ _ => False) := by
  let S_file := lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec
    lkEnvDestroySpec (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitSpec
      S_stDest S_declOut)
  let S_mv := lkSfCheckFileModeVSpec ro c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitSpec
    S_stDest lkCpp0AccelHooksInitSpec S_file
  have hFileOutM : SpecMono S_file := lkSfCheckFileFromEmptySpec_mono c0MheapMallocSpec_mono_d2
    c0MheapFreeSpec_mono_d2 sfEnvInitSpec_mono_d2 lkEnvDestroySpec_mono_d2
    (lkSfCheckDeclsHooksSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
      lkTcStateInitSpec_mono hStDM hOutM)
  have hMvOutM : SpecMono S_mv := lkSfCheckFileModeVSpec_mono ro lkTcStateInitSpec_mono hStDM
    hFileOutM
  have hRunConjM := lkSfRunArenaDecodedSpec_mono_conj_m hMvOutM hFileOutM
  have hRunConj : (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
      "lk_sf_run_arena_decoded"
      (lkSfRunArenaDecodedSpec c0MheapMallocSpec c0MheapFreeSpec
        (specConj (univDecodeFileSpec lkDecodeModel) (univDecodeFileSpec lkDecodeModel))
        (specConj (univDecodeModeVBlobSpec lkDecodeModel) (univDecodeModeVBlobSpec lkDecodeModel))
        S_mv S_file (univFreeModeVSpecSpec lkDecodeModel)
        (univFreeObjArraySpec lkDecodeModel)) := by
    have hxb : EnvXFree (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) := by
      unfold sfCanonΓ3bPre; exact foldFnEnv_xFree _ _ _ _
    have hStI := sfL2_has_tc_state_init_real api (sfCanonΓ1b_of_L1 deps modeV ro hL1Le) hndRt
      hfl hsc (Nat.le_refl _)
    have hFile := sf3b_has_check_file_from_empty_gen deps api hL2Sub modeV ro hL1Le hndRt
      lkTcStateInitSpec_mono (fun _ _ _ _ _ h => h) hStI hStDM hStDXf hStD hOutM hDeclOut
      (rest := [lk_sf_check_decls_native, lk_sf_check_file_native, lk_sf_check_file_mode_v])
      (by decide)
    have hModeV := sf3b_has_check_file_mode_v_gen deps api hL2Sub modeV ro hL1Le hndRt
      lkTcStateInitSpec_mono (fun _ _ _ _ _ h => h) hStI hStDM hStDXf hStD hOutM hDeclOut
    have pL1 : ∀ {g : Sym} {a b : List Ty} {S : Spec a b}, (sfCanonΓL1 lkSfRtLiveMod ro).Has g S →
        g ∉ lkSfIndHelperSrc_fns.map Fn.name → g ∉ sf3aPostFns.map Fn.name →
        g ∉ lkSfAdCbSrc_fns.map Fn.name → g ∉ sf3bPreRunArena.map Fn.name →
        (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreRunArena).Has g S :=
      fun h h1 h2 h3 h4 => sf3b_prefix_of_L1 deps modeV ro hL1Le h h1 h2 h3 h4
    unfold sfCanonΓ; rw [sf3bPostFns_eq_preRun]
    exact foldFnEnv_has_of_wpRoInd_split hxb (by decide) (fun xs m Q hs =>
      lk_sf_run_arena_decoded_wp ro _ _
        c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2 specConj_mono specConj_mono
        hMvOutM hFileOutM (univFreeModeVSpecSpec_mono lkDecodeModel)
        (univFreeObjArraySpec_mono lkDecodeModel)
        (pL1 (sfCanonΓL1_has_mheap_malloc ro hndRt) (by decide) (by decide) (by decide) (by decide))
        (pL1 (sfCanonΓL1_has_mheap_free ro hndRt) (by decide) (by decide) (by decide) (by decide))
        (pL1 (sfCanonΓL1_has_decode_file_conj ro hndRt) (by decide) (by decide) (by decide)
          (by decide))
        (pL1 (sfCanonΓL1_has_decode_mode_v_blob_conj ro hndRt) (by decide) (by decide) (by decide)
          (by decide))
        hModeV (by simpa [sf3bPreRunArena, sf3bPreModeV, List.append_assoc] using hFile)
        (pL1 (sfCanonΓL1_has_free_mode_v_spec_univ ro hndRt) (by decide) (by decide) (by decide)
          (by decide))
        (pL1 (sfCanonΓL1_has_free_obj_array_univ ro hndRt) (by decide) (by decide) (by decide)
          (by decide))
        xs m Q _ hs) (fun _ _ _ _ _ h => h)
  refine lk_sf_check_arena_native_wp ro _ _
    lkRtInitSpec_mono_d2 lkRtAddRegionSpec_mono_d2 hRunConjM lkRtDestroySpec_mono_d2
    (sfCanonΓ_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_rt_init ro hndRt)
      (by decide) (by decide) (by decide) (by decide))
    (sfCanonΓ_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_rt_add_region ro hndRt)
      (by decide) (by decide) (by decide) (by decide))
    hRunConj
    (sfCanonΓ_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_rt_destroy ro hndRt)
      (by decide) (by decide) (by decide) (by decide)) _ m0 _ _ ?_
  dsimp only [lkSfModeVArenaSpec, lkSfCheckArenaNativeSpec, lkCps] at hPre ⊢
  refine sfWriteOptU64_mono_m (fun m1 ⟨h1, Rf1, hm1⟩ => ?_)
    (sfWriteOptU64_preserves_frame
      (G := bytes filePtr bs ⋆ bytes mvPtr mvBs ⋆ region slabPtr slabLen.toNat)
      (by fperm hBufs0) hPre)
  by_cases hsp : slabPtr = 0#64 ∨ slabLen.ult 4096#64 = true
  · rw [ite_eq_left hsp] at h1 ⊢; exact ⟨h1, fun h0 => absurd h0 (by decide)⟩
  rw [ite_eq_right hsp] at h1 ⊢
  have ⟨hspNe, hultF⟩ := not_or.mp hsp
  have hultF' : slabLen.ult 4096#64 = false := Bool.eq_false_iff.mpr hultF
  have hge1600 : 1600 ≤ slabLen.toNat := by
    unfold BitVec.ult at hultF'
    simp only [decide_eq_false_iff_not, Nat.not_lt,
      show (4096#64 : BitVec 64).toNat = 4096 from rfl] at hultF'; omega
  have hsub : (slabLen - 1600#64).toNat = slabLen.toNat - 1600 := by
    rw [BitVec.toNat_sub_of_le (by change 1600 ≤ slabLen.toNat; omega)]; rfl
  let rm0 : LkRtMeta := ⟨0#64, 0, 0, 0, 0, 0⟩
  refine lkRtInitSpec_mono_d2 _ _ _ _ _ _
    (sf_rtInit_frame_pres (F := bytes filePtr bs ⋆ bytes mvPtr mvBs) hspNe hultF'
      ⟨Rf1, by fperm hm1⟩ h1) fun () m2 ⟨h2, Rf2a, hm2⟩ =>
    lkRtAddRegionSpec_mono_d2 _ _ _ _ _ _
      (sf_addReg_frame_pres (F := lkRtMetaMem slabPtr rm0 ⋆ bytes filePtr bs ⋆ bytes mvPtr mvBs)
        ⟨Rf2a, by rw [hsub]; dsimp only [rm0]; fperm hm2⟩ h2) fun ⟨ok, ⟨⟩⟩ m3 ⟨h3, hOk3⟩ => ?_
  dsimp only at h3 ⊢
  by_cases hok : ok = 0#64
  · rw [ite_eq_left hok] at h3 ⊢
    exact lkRtDestroySpec_mono_d2 _ _ _ _ _ _ h3 fun () m4 hq =>
      ⟨hq, fun h0 => absurd h0 (by decide)⟩
  rw [ite_eq_right hok] at h3 ⊢
  have hRunS : lkSfRunArenaDecodedSpec c0MheapMallocSpec c0MheapFreeSpec
      (specConj (univDecodeFileSpec lkDecodeModel) (univDecodeFileSpec lkDecodeModel))
      (specConj (univDecodeModeVBlobSpec lkDecodeModel) (univDecodeModeVBlobSpec lkDecodeModel))
      S_mv S_file (univFreeModeVSpecSpec lkDecodeModel) (univFreeObjArraySpec lkDecodeModel)
      (slabPtr, filePtr, BitVec.ofNat 64 bs.length, mvPtr, outHits, ()) m3
      (fun (rc64, ()) m4 =>
        (∃ leaked Rl, (cell64 (slabPtr + 1576#64) leaked ⋆ Rl) m4 ∧
          lkCps lkRtDestroySpec (slabPtr, ()) (fun () m5 =>
            Q (if rc64 = 0#64 ∧ leaked ≠ 0#64 then 13#64 else rc64, ()) m5) m4) ∧
        (rc64 = 0#64 → SfBytesSoundB8 bs ∧ ∃ mvM, univDecodeModeVBlobPure mvBs = some mvM))
      (fun _ _ _ _ => False) := by
    obtain ⟨regs2, live2, Rf2, hmG3, hlv2⟩ := hOk3 hok; subst hlv2
    dsimp only [lkSfRunArenaDecodedSpec, lkCps] at h3 ⊢
    rcases h3 with ⟨regsM, liveM, Rm, hm3M, hbrM⟩
    obtain ⟨mA0, hMh0Eq, hA0⟩ := sep_tighten_r_m (by fperm hmG3 :
      (MultiHeapInv slabPtr regs2 AllocMap.empty ⋆
        (lkRtMetaMem slabPtr rm0 ⋆ bytes filePtr bs ⋆ bytes mvPtr mvBs ⋆ Rf2)) m3)
    obtain ⟨mA1, hMh1Eq, hA1⟩ := sep_tighten_r_m hm3M
    obtain ⟨rfl, rfl, hAEq⟩ := multiHeapInv_det_split hMh0Eq hMh1Eq; subst hAEq
    refine ⟨regs2, AllocMap.empty, Eq mA0, hMh0Eq, fun ab mA hres => ?_⟩
    rcases hres with ⟨rfl, hoom, hmA⟩ |
      ⟨regs3, abCap, hg, habNe, hal, hge88, hcapEq, hge16, hcap16, hnwAb, hnone, hmA⟩
    · have hA0' := hbrM 0#64 mA (Or.inl ⟨rfl, hoom, sep_mono_r (fun _ h => h ▸ hA1) hmA⟩)
      dsimp only at hA0' ⊢; rw [ite_eq_left rfl] at hA0' ⊢
      exact ⟨hA0', fun h0 => absurd h0 (by decide)⟩
    · have hA := hbrM ab mA (Or.inr ⟨regs3, abCap, hg, habNe, hal, hge88, hcapEq, hge16, hcap16,
        hnwAb, hnone, sep_mono_r (fun _ h => h ▸ hA1) hmA⟩)
      dsimp only at hA ⊢; rw [ite_eq_right habNe] at hA ⊢
      have hmAF : (MultiHeapInv slabPtr regs3 (AllocMap.empty.insert ab abCap) ⋆ region ab abCap ⋆
          (lkRtMetaMem slabPtr rm0 ⋆ bytes filePtr bs ⋆ bytes mvPtr mvBs ⋆ Rf2)) mA :=
        sep_mono_r (fun _ h => h ▸ hA0) hmA
      have hmCleanA := sf_region_split (a := ab) (n₁ := 88) (n₂ := abCap - 88) (by omega)
        (by rw [show 88 + (abCap - 88) = abCap by change 88 ≤ abCap at hge88; omega]; fperm hmAF)
      rcases hA with ⟨d0, d1, m0v, m1v, m2v, m3v, m4v, m5v, m6v, m7v, m8v, m9v, Rab, hmA, hkB⟩
      obtain ⟨mBlkA, mRabA, huA, hdA, hBlkA, hRabA⟩ := sep_iff.mp hmA
      have hmAEq : (cell64 ab d0 ⋆ cell64 (ab + 8#64) d1 ⋆
          lkSfModeVSpecMem (ab + 16#64) m0v m1v m2v m3v m4v m5v m6v m7v m8v m9v ⋆ Eq mRabA) mA :=
        sep_iff.mpr ⟨mBlkA, mRabA, huA, hdA, hBlkA, rfl⟩
      refine ⟨d0, d1, m0v, m1v, m2v, m3v, m4v, m5v, m6v, m7v, m8v, m9v, Eq mRabA, hmAEq,
        fun mB hmB => ?_⟩
      have hmBRab : (cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆
          lkSfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆ Rab)
          mB := sep_mono_r (fun _ h => h ▸ hRabA) hmB
      let stClean : DecodeSt := (LkHeapMap.empty, AllocMap.empty.insert ab abCap)
      let mvZero := FullWpDecode.sfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64
        0#64 0#32 0#32
      have hCleanB : (lkDecodeModel.inv slabPtr stClean bagEmpty ⋆ bytes filePtr bs ⋆
          cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆
          (mvZero ⋆ bytes mvPtr mvBs ⋆ lkDecodeModel.rawSlack ab 88 abCap ⋆ Rf2)) mB := by
        have hRep := sep_sameDom_replace
          (dom := fun k => ∃ i : Nat, i < 88 ∧ k = ab + BitVec.ofNat 64 i)
          (fun _ => region_mem_iff) (fun _ hb => region_mem_iff (lkSfArenaBuf_to_region88 hb))
          (by fperm hmCleanA : (((MultiHeapInv slabPtr regs3 (AllocMap.empty.insert ab abCap) ⋆
            lkRtMetaMem slabPtr rm0) ⋆ region (ab + 88#64) (abCap - 88) ⋆ bytes filePtr bs ⋆
            bytes mvPtr mvBs ⋆ Rf2) ⋆ region ab 88) mA) hmAEq hmB
        have t' : (lkDecodeModel.inv slabPtr stClean bagEmpty ⋆
            (region (ab + 88#64) (abCap - 88) ⋆ bytes filePtr bs ⋆ bytes mvPtr mvBs ⋆ Rf2 ⋆
             cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆
             lkSfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32))
            mB := sep_mono (P := MultiHeapInv slabPtr regs3 (AllocMap.empty.insert ab abCap) ⋆
              lkRtMetaMem slabPtr rm0) (fun _ h => lkDecodeInv_of_single_raw h) (by fperm hRep)
        have hSl : region (ab + 88#64) (abCap - 88) = lkDecodeModel.rawSlack ab 88 abCap := rfl
        rw [hSl] at t'; dsimp only [mvZero]; unfold FullWpDecode.sfModeVSpecMem
        unfold lkSfModeVSpecMem at t'; fperm t'
      have habOffNe : ∀ k : Nat, 1 ≤ k → k ≤ 16 → ab + BitVec.ofNat 64 k ≠ 0#64 :=
        fun k hk1 hk2 hz => by
          have hge88' : 88 ≤ abCap := hge88
          have h := congrArg BitVec.toNat hz
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (0#64 : BitVec 64).toNat = 0 from rfl,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
      have hFileIn := hkB mB hmBRab
      refine ⟨_, fun (drc, ()) mC => drc = 0#32 →
          ∃ (st5 : DecodeSt) (ex5 : Bag) (declsPtr : BitVec 64) (dPtrs : List (BitVec 64))
            (tokD : Option Nat) (ds : List LkDecl),
            sfDecodeFilePure bs = some ds ∧ dPtrs.length = ds.length ∧ ds.length ≤ 65536 ∧
            (∀ i (hi : i < ds.length) (hi2 : i < dPtrs.length),
              lkDecodeModel.denDecl st5 (dPtrs[i]'hi2) (ds[i]'hi)) ∧
            (lkDecodeModel.inv slabPtr st5 (bagAdd ex5 (bagAdd (bagOfNzList dPtrs) bagEmpty)) ⋆
             optRawArray64 lkDecodeModel st5 declsPtr dPtrs tokD ⋆ bytes filePtr bs ⋆
             cell64 ab declsPtr ⋆ cell64 (ab + 8#64) (BitVec.ofNat 64 ds.length) ⋆
             mvZero ⋆ bytes mvPtr mvBs ⋆ lkDecodeModel.rawSlack ab 88 abCap ⋆ Rf2) mC,
        hFileIn,
        ⟨hspNe, hFileIn.2.1, habNe, habOffNe 8 (by decide) (by decide), bs, stClean,
          bagEmpty, 0#64, 0#64, _, hBsFit, rfl, hCleanB,
          fun rcE _ _ _ hrcNe _ _ h0 => absurd h0 hrcNe,
          fun st5 ex5 declsPtr dPtrs tokD ds mC _ hdec hdLen hmax hden hmC _ =>
            ⟨st5, ex5, declsPtr, dPtrs, tokD, ds,
             (univDecodeFilePure_eq_sfDecodeFilePure bs).symm.trans hdec, hdLen, hmax,
             fun i hi _ => hden i hi, by fperm hmC⟩⟩,
        fun ⟨drc, ⟨⟩⟩ mC hC hCleanC => ?_⟩
      dsimp only at hC ⊢
      by_cases hdrc : drc ≠ 0#32
      · rw [ite_eq_left hdrc] at hC ⊢
        exact c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ hC fun () mD hD =>
          ⟨hD, fun h0 => absurd ((UnivAddDeclIndWp.bv32_setWidth64_eq_zero_iff drc).mp h0) hdrc⟩
      rw [ite_eq_right hdrc, ite_eq_left hMvNe] at hC ⊢
      obtain ⟨st5, ex5, declsPtr, dPtrs, tokD, ds, hPure, hdLen, hmax, hden, hm5⟩ :=
        hCleanC (Classical.not_not.mp hdrc)
      let rts5 := bagAdd ex5 (bagAdd (bagOfNzList dPtrs) bagEmpty)
      refine ⟨_, fun (mrc, ()) mD => mrc = 0#32 →
          ∃ (mvM : UnivModeVBlob) (H6 : LkHeapMap) (F6 : Mem 64 → Prop),
            univDecodeModeVBlobPure mvBs = some mvM ∧ SfDeclsLiveIn dPtrs ds H6 ∧
            (LkLiveHeapInvCore slabPtr H6 ⋆ SfDeclsArrayMem declsPtr 0 dPtrs ⋆
             cell64 ab declsPtr ⋆ cell64 (ab + 8#64) (BitVec.ofNat 64 ds.length) ⋆ F6) mD,
        hC,
        ⟨hspNe, hMvNe, habOffNe 16 (by decide) (by decide), mvBs, st5, rts5, 0#32,
          optRawArray64 lkDecodeModel st5 declsPtr dPtrs tokD ⋆ bytes filePtr bs ⋆
            cell64 ab declsPtr ⋆ cell64 (ab + 8#64) (BitVec.ofNat 64 ds.length) ⋆
            lkDecodeModel.rawSlack ab 88 abCap ⋆ Rf2,
          hMv8, hMvFit, hMvTl, by fperm hm5,
          fun rcE _ _ _ hrcNe _ _ h0 => absurd h0 hrcNe,
          fun st6 ex6 rsl ev roH pm cw cs pins np pes tokP mvM mD hp6 hmvPure _ hm6 _ => by
            have hLive6 : SfDeclsLiveIn dPtrs ds st6.1 := by
              refine ⟨hdLen, fun j p d hpj hdj => ?_⟩
              obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hdj
              obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hpj
              have hden5 := hden j hj (by omega)
              exact (hp6.1 _ _ (bagAdd_pos_right (bagAdd_pos_left
                (bagOfNzList_pos_of_mem_m (List.getElem_mem (by omega)) hden5.1))) hden5).2
            let R6 := bytes mvPtr mvBs ⋆ FullWpDecode.sfModeVSpecMem (ab + 16#64) rsl ev roH pm cw
              cs pins np 1#32 0#32 ⋆ univPinArrayMem pins pes ⋆
              lkDecodeModel.rawSlack pins (np.toNat * 32) tokP ⋆ bytes filePtr bs ⋆
              lkDecodeModel.rawSlack ab 88 abCap ⋆ Rf2
            obtain ⟨mA6, mB6, hu6, hd6, hinv6, hmB6⟩ := sep_iff.mp (by fperm hm6 :
              (lkDecodeModel.inv slabPtr st6 _ ⋆ (optRawArray64 lkDecodeModel st5 declsPtr dPtrs
                tokD ⋆ cell64 ab declsPtr ⋆ cell64 (ab + 8#64) (BitVec.ofNat 64 ds.length) ⋆
                R6)) mD)
            obtain ⟨Fds6, hcore6⟩ := lkDecodeInv_to_liveHeapInvCore hinv6
            obtain ⟨Popt6, hmArr6, _⟩ := optRawArray64_to_array64 (by
              have h0 : ((LkLiveHeapInvCore slabPtr st6.1 ⋆ Fds6) ⋆ _) mD :=
                sep_iff.mpr ⟨mA6, mB6, hu6, hd6, hcore6, hmB6⟩
              fperm h0 : (optRawArray64 lkDecodeModel st5 declsPtr dPtrs tokD ⋆
                (LkLiveHeapInvCore slabPtr st6.1 ⋆ Fds6 ⋆ cell64 ab declsPtr ⋆
                 cell64 (ab + 8#64) (BitVec.ofNat 64 ds.length) ⋆ R6)) mD)
            have hsfArr6 := sep_mono (P := array64 declsPtr dPtrs)
              (P' := SfDeclsArrayMem declsPtr 0 dPtrs)
              (fun _ ha => ⟨by omega, by simpa using ha⟩) (by fperm hmArr6 :
                (array64 declsPtr dPtrs ⋆ (LkLiveHeapInvCore slabPtr st6.1 ⋆ cell64 ab declsPtr ⋆
                  cell64 (ab + 8#64) (BitVec.ofNat 64 ds.length) ⋆ (Popt6 ⋆ Fds6 ⋆ R6))) mD)
            exact ⟨mvM, st6.1, _, hmvPure, hLive6, by fperm hsfArr6⟩⟩,
        fun ⟨mrc, ⟨⟩⟩ mD ⟨decls, nDecls, Rd, hmD, hMvD⟩ hCleanD => ?_⟩
      refine ⟨decls, nDecls, Rd, hmD, ?_⟩
      dsimp only at hMvD ⊢
      by_cases hmrc : mrc ≠ 0#32
      · rw [ite_eq_left hmrc] at hMvD ⊢
        exact univFreeObjArraySpec_mono lkDecodeModel _ _ _ _ _ _ hMvD fun () _ h4 =>
          c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ h4 fun () m5 h5 =>
            ⟨h5, fun h0 => absurd ((UnivAddDeclIndWp.bv32_setWidth64_eq_zero_iff mrc).mp h0) hmrc⟩
      rw [ite_eq_right hmrc] at hMvD ⊢
      obtain ⟨mvM, H6, F6, hmvPure, hLive6, hm6⟩ := hCleanD (Classical.not_not.mp hmrc)
      have hdeclsEq : decls = declsPtr :=
        Env.ProofsUpstreamBase.upCell64_det ⟨_, by fperm hmD⟩ ⟨_, by fperm hm6⟩
      have hnEq : nDecls = BitVec.ofNat 64 ds.length :=
        Env.ProofsUpstreamBase.upCell64_det ⟨_, by fperm hmD⟩ ⟨_, by fperm hm6⟩
      subst hdeclsEq; subst hnEq
      have hModeVOut := lkSfCheckFileModeVSpec_sound_bounded_ext hPure (hStreamPol ds hPure)
        hStDM hOutM (fun blk eR sR => hStep blk eR sR decls) hLive6 (by fperm hm6) hMvD
      refine hMvOutM _ _ _ _ _ _ hModeVOut fun ⟨rc, ⟨⟩⟩ mE ⟨hE, hResE⟩ => ?_
      refine univFreeModeVSpecSpec_mono lkDecodeModel _ _ _ _ _ _ hE
        fun () _ ⟨d5, n5, Rd5, hmF, hF⟩ =>
        ⟨d5, n5, Rd5, hmF, univFreeObjArraySpec_mono lkDecodeModel _ _ _ _ _ _ hF fun () _ hG =>
          c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ hG fun () mH hqH =>
            ⟨hqH, fun hrc64 =>
              ⟨⟨ds, hPure, hResE ((UnivAddDeclIndWp.bv32_setWidth64_eq_zero_iff rc).mp hrc64)⟩,
               ⟨mvM, hmvPure⟩⟩⟩⟩
  refine hRunConjM _ _ _ _ _ _ hRunS fun ⟨rc, ⟨⟩⟩ m4 ⟨⟨leaked, Rl, hm4, hdest⟩, hRes4⟩ =>
    ⟨leaked, Rl, hm4, lkRtDestroySpec_mono_d2 _ _ _ _ _ _ hdest fun () m5 hq5 =>
      ⟨hq5, fun hrc0 => ?_⟩⟩
  by_cases hlk : rc = 0#64 ∧ leaked ≠ 0#64
  · rw [ite_eq_left hlk] at hrc0; exact absurd hrc0 (by decide)
  · rw [ite_eq_right hlk] at hrc0; exact hRes4 hrc0

/-- Full-freeing specialization of `lk_sf_check_arena_native_modeV_driver_wp` with
`S_stDest := lkTcStateDestroyExtSpec` (backed by `lkDecExtCoreSpec` / `lk_dec_ext_uncond_wp`)! -/
theorem lk_sf_check_arena_native_modeV_driver_ext_wp
    (hPre : lkSfModeVArenaSpec ro lkTcStateDestroyExtSpec S_declIn
      (slabPtr, slabLen, filePtr, BitVec.ofNat 64 bs.length, mvPtr, outHits, ()) m0 Q
      (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      lk_sf_check_arena_native.body
      (slabPtr, slabLen, filePtr, BitVec.ofNat 64 bs.length, mvPtr, outHits, ()) m0
      (fun (rc64, ()) m' => Q (rc64, ()) m' ∧
        (rc64 = 0#64 → SfBytesSoundB8 bs ∧ ∃ mvM, univDecodeModeVBlobPure mvBs = some mvM))
      (fun _ _ _ _ => False) :=
  lk_sf_check_arena_native_modeV_driver_wp deps api hL2Sub modeV ro hL1Le hndRt hfl hsc
    hOutM hDeclOut hMvNe hBsFit hMv8 hMvFit hMvTl hBufs0 hStreamPol hStep
    lkTcStateDestroyExtSpec_mono (fun _ _ _ _ _ h => h)
    (sfL2_has_tc_state_destroy_ext api (sfCanonΓ1b_of_L1 deps modeV ro hL1Le) hndRt
      hfl hsc (Nat.le_refl _)) hPre

/-- **Unified `lkSfFullMod` + `lkSfNativeBinMod` Mode-V Driver WP**:
lifts `lk_sf_check_arena_native_modeV_driver_wp` directly into `sfFullWithNativeBinΓ` (the exact
unified environment containing BOTH `lk_sf_check_arena_native` AND `lk_sf_native_bin_cb`)! -/
theorem lk_sf_check_arena_native_modeV_unified_wp (bins : List VerifiedNativeBin)
    {S_stDest : Spec [i64] []} (hStDM : SpecMono S_stDest) (hStDXf : S_stDest.XFree)
    (hStD : (semAt (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro) maxB).Has
      "lk_tc_state_destroy" S_stDest)
    (hPre : lkSfModeVArenaSpec ro S_stDest S_declIn
      (slabPtr, slabLen, filePtr, BitVec.ofNat 64 bs.length, mvPtr, outHits, ()) m0 Q
      (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (sfFullWithNativeBinΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro bins)
      (sfFullWithNativeBinCodeSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro bins)
      lk_sf_check_arena_native.body
      (slabPtr, slabLen, filePtr, BitVec.ofNat 64 bs.length, mvPtr, outHits, ()) m0
      (fun (rc64, ()) m' => Q (rc64, ()) m' ∧
        (rc64 = 0#64 → SfBytesSoundB8 bs ∧ ∃ mvM, univDecodeModeVBlobPure mvBs = some mvM))
      (fun _ _ _ _ => False) := by
  have hDrv := lk_sf_check_arena_native_modeV_driver_wp deps api hL2Sub modeV ro hL1Le hndRt hfl
    hsc hOutM hDeclOut hMvNe hBsFit hMv8 hMvFit hMvTl hBufs0 hStreamPol hStep
    hStDM hStDXf hStD hPre
  have hAllowed : lk_sf_check_arena_native.callsOk
      ([lk_rt_init, lk_rt_add_region, lk_sf_run_arena_decoded, lk_rt_destroy].map Fn.sig) [] :=
    Fn.callsOk_of_checkCallsOk (by t_kernel_rfl)
  refine func_wpRoInd_callsOk_conseq (fn := lk_sf_check_arena_native) lk_sf_check_arena_native_wf
    hAllowed (fun g a b hmem xs m P E hΓ => ?_)
    (fun _ _ _ _ _ _ _ _ h => by unfold sfFullWithNativeBinCodeSpec; exact Or.inl h) hDrv
  have hnin : g ∉ lkSfNativeBinMod.fns.map Fn.name := by
    simp only [List.map, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h <;> (have hg : g = _ := congrArg Prod.fst h; rw [hg]; decide)
  unfold sfFullWithNativeBinΓ; rw [foldFnEnv_eq_of_not_mem hnin]
  have hxb : EnvXFree (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) := by
    unfold sfCanonΓ; exact foldFnEnv_xFree _ _ _ _
  exact hxb g a b xs m P E _ hΓ

end ModeVCommon

/-- **`lkSfArenaAbiModeV` `hbodySpec` Bridge (Eliminating `hFileBuf0` in Mode-V!):**
unpacks `arenaMem inBufs ⋆ arenaMem scrBufs` directly from `lkSfArenaAbiModeV slabLen`
(`inBufs = [(filePtr, ins[0]!), (mvPtr, ins[1]!)]`, `scrBufs = [(slabPtr, zero), (hitsPtr, 8B)]`),
executes `lk_sf_check_arena_native_modeV_driver_wp`, and delivers `ArenaReadsOuts.singleton`,
`LkSingleFileNativePostStd3`, `SfBytesSoundB8 ins[0]!`, and `univDecodeModeVBlobPure ins[1]!`. -/
theorem lk_sf_check_arena_native_modeV_hbody_bridge
    {slabLen : Nat} (hSlabFit : slabLen < 2 ^ 64)
    {S_stDest : Spec [i64] []} (hStDM : SpecMono S_stDest) (hStDXf : S_stDest.XFree)
    (hStD : (semAt (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro) maxB).Has
      "lk_tc_state_destroy" S_stDest)
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hOutM : SpecMono S_declOut)
    (hDeclOut : (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclsHooks).Has
      "lk_sf_check_decl_hooks" S_declOut)
    {ins : NativeInputs} {inBufs scrBufs : List (BitVec 64 × List UInt8)} {m0 : Mem 64}
    (hsz : ins.size = 2) (hin : ArenaMatchesInputs inBufs ins)
    (hscr : ArenaMatchesScratch scrBufs (lkSfArenaAbiModeV slabLen).scratch)
    (hnwi : ArenaNoWrap inBufs) (hMvNe : (inBufs[1]!).1 ≠ 0#64)
    (hMv8 : 8 ≤ ins[1]!.length)
    (hMvTl : ∀ tl rest, univDecU64 ins[1]! = some (tl, rest) → 32 ≤ tl → tl ≤ 16777216 →
      tl ≤ ins[1]!.length)
    (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m0)
    (hStreamPol : ∀ ds, sfDecodeFilePure ins[0]! = some ds →
      SfStreamPolicyOn CanonAxOk {} Spec.VEnv.empty ds)
    (hStep : ∀ (slabPtr blk envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundB CanonAxOk sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn S_declOut
        slabPtr 0#64 stRaw envRaw declsPtr (blk + 400#64))
    (hPre : lkSfModeVArenaSpec ro S_stDest S_declIn
      (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV slabLen).args.toList) m0
      (fun _ m' => ∃ (hits : BitVec 64) (Rh : Mem 64 → Prop),
        (cell64 (scrBufs[1]!).1 hits ⋆ Rh) m') (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      lk_sf_check_arena_native.body
      (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV slabLen).args.toList) m0
      (fun rets m' =>
        ∃ outs : Array (List UInt8),
          ArenaReadsOuts m' scrBufs (lkSfArenaAbiModeV slabLen).outs outs ∧
          LkSingleFileNativePostStd3 (fun xs => (sfDecodeFilePure xs[0]!).getD []) ins
            ⟨rets.1, outs⟩ ∧
          (rets.1 = 0#64 → SfBytesSoundB8 ins[0]! ∧
            ∃ mvM, univDecodeModeVBlobPure ins[1]! = some mvM))
      (fun _ _ _ _ => False) := by
  rcases hin with ⟨hli, hgi⟩; rcases hscr with ⟨hls, hgs⟩
  have hli2 : inBufs.length = 2 := hli.trans hsz
  rcases inBufs with _ | ⟨⟨filePtr, fb⟩, _ | ⟨⟨mvPtr, mb⟩, _ | _⟩⟩ <;> try (cases hli2)
  rcases scrBufs with _ | ⟨⟨slabPtr, sb⟩, _ | ⟨⟨hitsPtr, hb⟩, _ | _⟩⟩ <;> try (cases hls)
  have hfb : fb = ins[0]! := by rw [getElem!_pos ins 0 (by omega)]; exact hgi 0 (by omega)
  have hmb : mb = ins[1]! := by rw [getElem!_pos ins 1 (by omega)]; exact hgi 1 (by omega)
  have hsb : sb = List.replicate slabLen 0 := by
    simpa [lkSfArenaAbiModeV, NativeAbi.ofArgs] using
      hgs 0 (by simp [lkSfArenaAbiModeV, NativeAbi.ofArgs])
  have hhb : hb = List.replicate 8 0 := by
    simpa [lkSfArenaAbiModeV, NativeAbi.ofArgs] using
      hgs 1 (by simp [lkSfArenaAbiModeV, NativeAbi.ofArgs])
  subst hfb; subst hmb; subst hsb; subst hhb
  have hBsFit : ins[0]!.length < 2 ^ 64 := by
    have h := hnwi (filePtr, ins[0]!) (by simp); dsimp only at h; omega
  have hMvFit : ins[1]!.length < 2 ^ 64 := by
    have h := hnwi (mvPtr, ins[1]!) (by simp); dsimp only at h; omega
  have hArgs : nativeArgs [(filePtr, ins[0]!), (mvPtr, ins[1]!)]
      [(slabPtr, List.replicate slabLen 0), (hitsPtr, List.replicate 8 0)]
      (lkSfArenaAbiModeV slabLen).args.toList =
      (slabPtr, BitVec.ofNat 64 slabLen, filePtr, BitVec.ofNat 64 ins[0]!.length,
        mvPtr, hitsPtr, ()) := by
    simp [nativeArgs, evalNativeArg, lkSfArenaAbiModeV, NativeAbi.ofArgs, List.length_replicate]
    rfl
  rw [hArgs] at hPre ⊢
  have hCell0 : Eq ((List.replicate 8 (0 : UInt8)).At hitsPtr) = cell64 hitsPtr 0#64 := by
    change Eq ((List.replicate 8 (0 : UInt8)).At hitsPtr) =
      Eq ((Int.toBytes 8 (0#64 : BitVec 64).toInt).At hitsPtr)
    rw [show List.replicate 8 (0 : UInt8) = Int.toBytes 8 (0#64 : BitVec 64).toInt by decide]
  have hBufs0 : (bytes filePtr ins[0]! ⋆ bytes mvPtr ins[1]! ⋆
      region slabPtr (BitVec.ofNat 64 slabLen).toNat ⋆
      (if hitsPtr = 0#64 then emp else fun m => ∃ old : BitVec 64, cell64 hitsPtr old m) ⋆
      (if hitsPtr = 0#64 then cell64 hitsPtr 0#64 else emp)) m0 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSlabFit]; dsimp only [arenaMem] at hm
    rw [sep_emp, sep_emp, hCell0] at hm
    rcases sep_iff.mp hm with ⟨mA, mB, hu1, hd1, hmA, hmB⟩
    rcases sep_iff.mp hmB with ⟨mB1, mB2, hu2, hd2, hmB1, hmB2⟩
    have hReg : ((bytes filePtr ins[0]! ⋆ bytes mvPtr ins[1]!) ⋆
        (region slabPtr slabLen ⋆ cell64 hitsPtr 0#64)) m0 :=
      sep_iff.mpr ⟨mA, mB, hu1, hd1, hmA, sep_iff.mpr ⟨mB1, mB2, hu2, hd2,
        ⟨List.replicate slabLen 0, List.length_replicate, hmB1.symm⟩, hmB2⟩⟩
    by_cases hh : hitsPtr = 0#64
    · rw [ite_eq_left hh, ite_eq_left hh]; fperm hReg
    · rw [ite_eq_right hh, ite_eq_right hh]
      fperm (sep_mono (P := cell64 hitsPtr 0#64)
        (P' := fun m => ∃ old : BitVec 64, cell64 hitsPtr old m) (fun _ hc => ⟨0#64, hc⟩)
        (by fperm hReg : (cell64 hitsPtr 0#64 ⋆ (bytes filePtr ins[0]! ⋆ bytes mvPtr ins[1]! ⋆
          region slabPtr slabLen ⋆ emp)) m0))
  have hDrv := lk_sf_check_arena_native_modeV_driver_wp deps api hL2Sub modeV ro hL1Le hndRt hfl
    hsc hOutM hDeclOut (by simpa using hMvNe) hBsFit hMv8 hMvFit hMvTl hBufs0 hStreamPol
    (hStep slabPtr) hStDM hStDXf hStD hPre
  refine wpRoInd_conseq (RoState.CodeExtends.refl ro) (fun _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ h => h) ?_ (fun _ _ _ _ h => h) _ m0 hDrv
  rintro ⟨rc64, ⟨⟩⟩ m' ⟨⟨hits, Rh, hmHits⟩, hRes⟩
  have hmHits' : (Eq ((Int.toBytes 8 hits.toInt).At hitsPtr) ⋆ Rh) m' := hmHits
  have hld : m'.loadBytes hitsPtr 8 = some (Int.toBytes 8 hits.toInt) := by
    have h0 := loadBytes_sep_At (a := hitsPtr) (bs := Int.toBytes 8 hits.toInt)
      (by rw [Int.toBytes_length]; decide) hmHits'
    rwa [Int.toBytes_length] at h0
  refine ⟨#[Int.toBytes 8 hits.toInt],
    ArenaReadsOuts.singleton (j := 1) (len := 8) (bs := Int.toBytes 8 hits.toInt)
      (by simpa using hld),
    lkSingleFileNativePostStd3_of_seq fun hrc0 => ?_, hRes⟩
  obtain ⟨⟨ds, hPure, _, lkenv', env', _, _, _, _, hSeq', _⟩, _⟩ := hRes hrc0
  exact ⟨lkenv', env', by simpa [hPure] using hSeq'⟩

end ModeVDrivers



/-! ## 4. Genuine Positive Concrete Finite-`Mem 64` Mode-V Non-Vacuity Witness -/

/-- Concrete valid 77-byte `LKMV` Mode-V blob (`1` name/level/expr, `1` `quotInfo` pin entry). -/
@[expose] def nvValidLkmvBlob : List UInt8 :=
  [ 77, 0, 0, 0, 0, 0, 0, 0, 0x4C, 0x4B, 0x4D, 0x56
  , 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0
  , 0, 0, 3, 0, 0, 0, 0
  , 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF
  , 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF
  , 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ]
theorem nvValidLkmvBlob_decode :
    ∃ mvM : UnivModeVBlob, univDecodeModeVBlobPure nvValidLkmvBlob = some mvM :=
  ⟨{ rslWpName := none, evalWpName := none, resOkHead := none, prodMkHead := none,
     csWithinHead := none, csHead := none,
     pins := [{ name := .anonymous,
                expected := .quotInfo ⟨⟨.anonymous, [], .sort .zero⟩, .type⟩, pinKind := 5 }] },
   rfl⟩
/-- Concrete finite `Mem 64` for Mode-V: slab at `0x100000`, `outHits` at `0x140000`, `bs` + `mvBs`.
-/
@[expose] def nvModeVArenaMem (bs mvBs : List UInt8) : Mem 64 :=
  (List.replicate sfSlabLen 0 ++ List.replicate 8 0 ++ bs ++ mvBs).At 0x100000#64
theorem nvModeVArenaMem_split {bs mvBs : List UInt8}
    (hfit : sfSlabLen + 8 + bs.length + mvBs.length ≤ 2 ^ 64) :
    (region 0x100000#64 sfSlabLen ⋆ cell64 0x140000#64 0#64 ⋆
      bytes 0x140008#64 bs ⋆ bytes (0x140008#64 + BitVec.ofNat 64 bs.length) mvBs)
      (nvModeVArenaMem bs mvBs) := by
  have h1 := Mem.At_append_sep (List.replicate sfSlabLen (0 : UInt8) ++ List.replicate 8 0 ++ bs)
    mvBs 0x100000#64 (by simp only [List.length_append, List.length_replicate]; omega)
  have h2 := Mem.At_append_sep (List.replicate sfSlabLen (0 : UInt8) ++ List.replicate 8 0)
    bs 0x100000#64 (by simp only [List.length_append, List.length_replicate]; omega)
  have h3 := Mem.At_append_sep (List.replicate sfSlabLen (0 : UInt8)) (List.replicate 8 0)
    0x100000#64 (by simp only [List.length_replicate]; omega)
  simp only [List.length_append, List.length_replicate] at h1 h2 h3
  have ha1 : (0x100000#64 : BitVec 64) + BitVec.ofNat 64 sfSlabLen = 0x140000#64 := by decide
  have ha2 : (0x100000#64 : BitVec 64) + BitVec.ofNat 64 (sfSlabLen + 8) = 0x140008#64 := by decide
  have ha3 : (0x100000#64 : BitVec 64) + BitVec.ofNat 64 (sfSlabLen + 8 + bs.length) =
      0x140008#64 + BitVec.ofNat 64 bs.length := by rw [BitVec.ofNat_add, ← BitVec.add_assoc, ha2]
  rw [ha1] at h3; rw [ha2] at h2; rw [ha3] at h1
  have hCell0 : Eq ((List.replicate 8 (0 : UInt8)).At 0x140000#64) = cell64 0x140000#64 0#64 := by
    change Eq ((List.replicate 8 (0 : UInt8)).At 0x140000#64) =
      Eq ((Int.toBytes 8 (0#64 : BitVec 64).toInt).At 0x140000#64)
    rw [show List.replicate 8 (0 : UInt8) = Int.toBytes 8 (0#64 : BitVec 64).toInt by decide]
  have h0 : (((Eq ((List.replicate sfSlabLen (0 : UInt8)).At 0x100000#64) ⋆
      cell64 0x140000#64 0#64) ⋆ bytes 0x140008#64 bs) ⋆
      bytes (0x140008#64 + BitVec.ofNat 64 bs.length) mvBs) (nvModeVArenaMem bs mvBs) := by
    unfold nvModeVArenaMem bytes; rw [← hCell0, ← h3, ← h2, ← h1]
  fperm (sep_mono (P' := region 0x100000#64 sfSlabLen)
    (fun _ hr => ⟨List.replicate sfSlabLen 0, List.length_replicate, hr.symm⟩)
    (by fperm h0 : (Eq ((List.replicate sfSlabLen (0 : UInt8)).At 0x100000#64) ⋆
      (cell64 0x140000#64 0#64 ⋆ bytes 0x140008#64 bs ⋆
        bytes (0x140008#64 + BitVec.ofNat 64 bs.length) mvBs)) (nvModeVArenaMem bs mvBs)))

private theorem lkTcStateMem_to_region216_m {st rt pool env pfx nxt : BitVec 64}
    {m0e m0c m0l m1e m1c m1l m2e m2c m2l m3e m3c m3l m4e m4c m4l
     s0e s0c s0l s1e s1c s1l ev : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkTcStateMem st rt pool env pfx nxt m0e m0c m0l m1e m1c m1l m2e m2c m2l
      m3e m3c m3l m4e m4c m4l s0e s0c s0l s1e s1c s1l ev ⋆ R) m) :
    (region st 216 ⋆ R) m := by
  have h27 : (array64 st [rt, pool, env, pfx, nxt, m0e, m0c, m0l, m1e, m1c, m1l, m2e, m2c, m2l,
      m3e, m3c, m3l, m4e, m4c, m4l, s0e, s0c, s0l, s1e, s1c, s1l, ev] ⋆ R) m := by
    unfold lkTcStateMem lkNameGenMem lkExprMapMem lkExprPsetMem at hm
    simp only [array64, BitVec.add_assoc] at hm ⊢; framecalc using hm
  exact sf_array64_to_region (by simp) h27

private theorem sep_cell64_self_false_m {a v1 v2 : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 a v1 ⋆ cell64 a v2 ⋆ R) m) : False := by
  obtain ⟨_, _, _, _, h12, _⟩ := sep_iff.mp h; obtain ⟨m1, m2, _, hd, h1, h2⟩ := sep_iff.mp h12
  have ha1 : a ∈ m1 := by
    rw [h1.symm, mem_At_iff]; exact ⟨0, by rw [Int.toBytes_length]; omega, by simp⟩
  have ha2 : a ∈ m2 := by
    rw [h2.symm, mem_At_iff]; exact ⟨0, by rw [Int.toBytes_length]; omega, by simp⟩
  have hmem := Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd a
  rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hmem; exact hmem ⟨ha1, ha2⟩

private theorem region184_to_modeVBlkMid_m {blk : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region (blk + 216#64) 184 ⋆ R) m) :
    ∃ (c0 c1 c2 c3 : BitVec 64) (t0 t1 : BitVec 32) (t2 t3 t4 t5 t6 : BitVec 64)
      (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 : BitVec 64),
      (lkSfHookCfgMem (blk + 216#64) c0 c1 c2 c3 ⋆
       lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
       lkSfModeVCtxMem (blk + 296#64) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 ⋆ R) m := by
  have s1 := sf_region_split (a := blk + 216#64) (n₁ := 32) (n₂ := 152) (by decide) hm
  simp only [BitVec.add_assoc, show (216#64 : BitVec 64) + 32#64 = 248#64 by decide] at s1
  have s2 := sf_region_split (a := blk + 248#64) (n₁ := 4) (n₂ := 148) (by decide) (m := m)
    (by framecalc using s1)
  simp only [BitVec.add_assoc, show (248#64 : BitVec 64) + 4#64 = 252#64 by decide] at s2
  have s3 := sf_region_split (a := blk + 252#64) (n₁ := 4) (n₂ := 144) (by decide) (m := m)
    (by framecalc using s2)
  simp only [BitVec.add_assoc, show (252#64 : BitVec 64) + 4#64 = 256#64 by decide] at s3
  obtain ⟨t0, h0⟩ := sep_ex_l.mp (sep_mono (P := region (blk + 248#64) 4)
    (fun _ h => region_to_cell_bits (b := 4) h) (by fperm s3))
  obtain ⟨t1, h1⟩ := sep_ex_l.mp (sep_mono (P := region (blk + 252#64) 4)
    (fun _ h => region_to_cell_bits (b := 4) h) (by fperm h0))
  obtain ⟨cs, hcl, hca⟩ := sf_region_split_u64s (base := blk + 216#64) (n := 4) (m := m)
    (by decide) (by fperm h1)
  rcases cs with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | _⟩⟩⟩⟩ <;> try (simp at hcl)
  obtain ⟨us, hul, hua⟩ := sf_region_split_u64s (base := blk + 256#64) (n := 18) (m := m)
    (by decide) (by fperm hca)
  rcases us with _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | ⟨t6, _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ |
    ⟨u3, _ | ⟨u4, _ | ⟨u5, _ | ⟨u6, _ | ⟨u7, _ | ⟨u8, _ | ⟨u9, _ | ⟨u10, _ | ⟨u11, _ |
    ⟨u12, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> first | (simp at hul) | skip
  refine ⟨c0, c1, c2, c3, t0, t1, t2, t3, t4, t5, t6,
    u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, ?_⟩
  unfold lkSfHookCfgMem lkSfWpTriggerMem lkSfModeVCtxMem
  simp only [array64, sep_emp, BitVec.add_assoc] at hua ⊢; framecalc using hua

private theorem lkDecodeInv_rt_destroy_keep_m {slabPtr hitsPtr : BitVec 64} {st : DecodeSt}
    {roots : Bag} {R : Mem 64 → Prop} {mR : Mem 64}
    (hmR : (lkDecodeModel.inv slabPtr st roots ⋆ cell64 hitsPtr 0#64 ⋆ R) mR) :
    ∃ leaked Rl, (cell64 (slabPtr + 1576#64) leaked ⋆ Rl) mR ∧
      lkRtDestroySpec (slabPtr, ()) mR (fun () m5 => ∃ Rh, (cell64 hitsPtr 0#64 ⋆ Rh) m5)
        (fun _ _ _ _ => False) := by
  obtain ⟨m1, m2, hu, hd, ⟨w, _, _, _, hwmem⟩, hR⟩ := sep_iff.mp (by fperm hmR :
    (lkDecodeModel.inv slabPtr st roots ⋆ (cell64 hitsPtr 0#64 ⋆ R)) mR)
  have ht : (w.mem ⋆ (cell64 hitsPtr 0#64 ⋆ R)) mR := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hR⟩
  obtain ⟨Rl, hmL⟩ : ∃ Rl, (cell64 (slabPtr + 1576#64) (BitVec.ofNat 64 w.rm.liveObjs) ⋆ Rl) mR :=
    by unfold LkDecodeZoneData.mem lkRtMetaMem at ht; exact ⟨_, by fperm ht⟩
  refine ⟨BitVec.ofNat 64 w.rm.liveObjs, Rl, hmL, ?_⟩
  have hmAll : (MultiHeapInv slabPtr w.regs w.live ⋆ lkRtMetaMem slabPtr w.rm ⋆
      lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ (lkHeapObjsMem st.1 w.addrs ⋆
       lkHeapObjsMem LkHeapMap.empty [] ⋆ cell64 hitsPtr 0#64 ⋆ R)) mR := by
    unfold LkDecodeZoneData.mem at ht; fperm ht
  by_cases hds0 : w.rm.delStack = 0#64
  · refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      lkHeapObjsMem st.1 w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ cell64 hitsPtr 0#64 ⋆ R, ?_⟩
    rw [ite_eq_left hds0]
    exact ⟨by fperm hmAll, fun m5 hm5 => ⟨_, (by fperm hm5 : (cell64 hitsPtr 0#64 ⋆
      (MultiHeapInv slabPtr w.regs w.live ⋆ lkRtMetaMem slabPtr w.rm ⋆
       lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem st.1 w.addrs ⋆
       lkHeapObjsMem LkHeapMap.empty [] ⋆ R)) m5)⟩⟩
  · have hcapPos : 0 < w.rm.delCap := by
      cases hc : w.rm.delCap with | zero => exact absurd (w.cap0 hc).1 hds0 | succ _ => omega
    obtain ⟨_, hlvDs, hleDs, hfitDs, hlenDs⟩ := w.capPos hcapPos
    unfold lkDelStackMem at hmAll; rw [ite_eq_right (by omega : w.rm.delCap ≠ 0)] at hmAll
    simp only [List.nil_append, List.length_nil, Nat.zero_add] at hmAll hlenDs
    have ha := sep_mono (P := array64 w.rm.delStack w.dsRest) (fun _ ha => by
        have h := sf_array64_to_region (vs := w.dsRest) (m := _) (R := emp)
          (by rw [hlenDs]; omega) (by rw [sep_emp]; exact ha)
        rw [hlenDs, sep_emp] at h; exact h)
      (by fperm hmAll : (array64 w.rm.delStack w.dsRest ⋆
        (region (w.rm.delStack + BitVec.ofNat 64 (w.rm.delCap * 8)) (w.dsCapBytes - w.rm.delCap * 8)
         ⋆ MultiHeapInv slabPtr w.regs w.live ⋆ lkRtMetaMem slabPtr w.rm ⋆
         lkHeapObjsMem st.1 w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
         cell64 hitsPtr 0#64 ⋆ R)) mR)
    have hmg := sf_region_merge (a := w.rm.delStack) (n₁ := w.rm.delCap * 8)
      (n₂ := w.dsCapBytes - w.rm.delCap * 8) (by omega) (m := mR) (by framecalc using ha)
    rw [show w.rm.delCap * 8 + (w.dsCapBytes - w.rm.delCap * 8) = w.dsCapBytes by omega] at hmg
    refine ⟨w.regs, w.live, w.rm, lkHeapObjsMem st.1 w.addrs ⋆
      lkHeapObjsMem LkHeapMap.empty [] ⋆ cell64 hitsPtr 0#64 ⋆ R, ?_⟩
    rw [ite_eq_right hds0]
    exact ⟨w.dsCapBytes, hlvDs, by fperm hmg, fun _ m5 _ hm5 => ⟨_, (by fperm hm5 :
      (cell64 hitsPtr 0#64 ⋆ (MultiHeapInv slabPtr _ _ ⋆ lkRtMetaMem slabPtr _ ⋆
       lkHeapObjsMem st.1 w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R)) m5)⟩⟩

/-- **Genuine Positive Concrete Finite-`Mem 64` Mode-V Non-Vacuity Witness:**
steps compiled `lk_sf_check_arena_native.body` directly in `sfCanonΓ` (`lkSfFullMod` AND SWAR
`lkSfFullSwarMod`) on `nvModeVArenaMem nvEmptyLksfBytes nvValidLkmvBlob` with `trusted_mv_ptr ≠ 0`,
`out_hits_ptr ≠ 0`, executing `lk_rt_init`, `lk_rt_add_region`, `c0_mheap_malloc(88)`, `SF-C1`'s
`univDecodeFileSpec` + `univDecodeModeVBlobSpec`, `lk_sf_check_file_mode_v` (`448` B `blk`,
`lk_tc_state_init`, `lk_cpp0_accel_hooks_init`, `lk_sf_check_file_from_empty`, `*outHits = 0`,
`lk_tc_state_destroy`), `univFreeModeVSpecSpec`, `univFreeObjArraySpec`, and `lk_rt_destroy`! -/
theorem nv_modeV_arena_driver_concrete_mem {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns) (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor ≤ maxB) (hsc : stepCost ≤ maxB) {pCb pExec : BitVec 64}
    (hCb : ro.codeAddr "lk_sf_mode_v_cb" = some pCb)
    (hEx : ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec) :
    let m0 := nvModeVArenaMem nvEmptyLksfBytes nvValidLkmvBlob
    (region 0x100000#64 sfSlabLen ⋆ cell64 0x140000#64 0#64 ⋆
      bytes 0x140008#64 nvEmptyLksfBytes ⋆ bytes 0x14001C#64 nvValidLkmvBlob) m0 ∧
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      lk_sf_check_arena_native.body
      (0x100000#64, BitVec.ofNat 64 sfSlabLen, 0x140008#64,
        BitVec.ofNat 64 nvEmptyLksfBytes.length, 0x14001C#64, 0x140000#64, ()) m0
      (fun (rc64, ()) m' =>
        (∃ Rh, (cell64 0x140000#64 0#64 ⋆ Rh) m') ∧
        (rc64 = 0#64 → SfBytesSoundB8 nvEmptyLksfBytes ∧
          ∃ mvM, univDecodeModeVBlobPure nvValidLkmvBlob = some mvM))
      (fun _ _ _ _ => False) := by
  let slabPtr : BitVec 64 := 0x100000#64; let hitsPtr : BitVec 64 := 0x140000#64
  let filePtr : BitVec 64 := 0x140008#64; let mvPtr : BitVec 64 := 0x14001C#64
  let m0 := nvModeVArenaMem nvEmptyLksfBytes nvValidLkmvBlob
  have hm0 : (region slabPtr sfSlabLen ⋆ cell64 hitsPtr 0#64 ⋆
      bytes filePtr nvEmptyLksfBytes ⋆ bytes mvPtr nvValidLkmvBlob) m0 := by
    have h := nvModeVArenaMem_split (bs := nvEmptyLksfBytes) (mvBs := nvValidLkmvBlob) (by decide)
    rwa [show (0x140008#64 : BitVec 64) + BitVec.ofNat 64 nvEmptyLksfBytes.length = mvPtr by
      decide] at h
  let S_declBot : Spec [i64, i64, i64, i64, i32, i64] [i32] := fun _ _ _ _ => False
  have hDeclBotM : SpecMono S_declBot := fun _ _ _ _ _ _ h _ => False.elim h
  have hFileM := lkSfCheckFileFromEmptySpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    sfEnvInitSpec_mono_d2 lkEnvDestroySpec_mono_d2
    (lkSfCheckDeclsHooksSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
      lkTcStateInitDecodeSpec_mono lkTcStateDestroyDecodeSpec_mono hDeclBotM)
  have hMvM := lkSfCheckFileModeVSpec_mono ro lkTcStateInitDecodeSpec_mono
    lkTcStateDestroyDecodeSpec_mono hFileM
  have hStI := sfL2_has_tc_state_init_decode api (sfCanonΓ1b_of_L1 deps modeV ro hL1Le) hndRt
    hfl hsc (Nat.le_refl _)
  have hStD := sfL2_has_tc_state_destroy_decode api (sfCanonΓ1b_of_L1 deps modeV ro hL1Le) hndRt
    hfl hsc (Nat.le_refl _)
  have hModeV := sf3b_has_check_file_mode_v_gen deps api hL2Sub modeV ro hL1Le hndRt
    lkTcStateInitDecodeSpec_mono (fun _ _ _ _ _ h => h) hStI
    lkTcStateDestroyDecodeSpec_mono (fun _ _ _ _ _ h => h) hStD hDeclBotM
    (fun _ _ _ _ h => False.elim h)
  have hRun := sfCanonΓ_has_run_arena_decoded_gen deps api hL2Sub modeV ro hL1Le hndRt
    lkTcStateInitDecodeSpec_mono (fun _ _ _ _ _ h => h) hStI
    lkTcStateDestroyDecodeSpec_mono (fun _ _ _ _ _ h => h) hStD
    hDeclBotM (fun _ _ _ _ h => False.elim h) hMvM hModeV
  let Qpost : BitVec 64 → Mem 64 → Prop := fun rc m' =>
    (∃ Rh, (cell64 hitsPtr 0#64 ⋆ Rh) m') ∧
    (rc = 0#64 → SfBytesSoundB8 nvEmptyLksfBytes ∧
      ∃ mvM, univDecodeModeVBlobPure nvValidLkmvBlob = some mvM)
  have hSound : SfBytesSoundB8 nvEmptyLksfBytes ∧
      ∃ mvM, univDecodeModeVBlobPure nvValidLkmvBlob = some mvM :=
    ⟨⟨[], nvEmptyLksfBytes_decode, VBudget.empty, {}, Spec.VEnv.empty, .empty, .empty,
      trEnvStd3_empty, envFreshAligned_empty, .nil, fun h => by simp [Spec.VEnv.empty] at h⟩,
     nvValidLkmvBlob_decode⟩
  have pC : ∀ {g : Sym} {a b : List Ty} {S : Spec a b}, (sfCanonΓL1 lkSfRtLiveMod ro).Has g S →
      g ∉ lkSfIndHelperSrc_fns.map Fn.name → g ∉ sf3aPostFns.map Fn.name →
      g ∉ lkSfAdCbSrc_fns.map Fn.name → g ∉ sf3bPostFns.map Fn.name →
      (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has g S :=
    fun h h1 h2 h3 h4 => sfCanonΓ_of_L1 deps modeV ro hL1Le h h1 h2 h3 h4
  refine ⟨hm0, lk_sf_check_arena_native_wp ro _ _
    lkRtInitSpec_mono_d2 lkRtAddRegionSpec_mono_d2 (lkSfRunArenaDecodedSpec_mono_p hMvM hFileM)
    lkRtDestroySpec_mono_d2
    (pC (sfCanonΓL1_has_rt_init ro hndRt) (by decide) (by decide) (by decide) (by decide))
    (pC (sfCanonΓL1_has_rt_add_region ro hndRt) (by decide) (by decide) (by decide) (by decide))
    hRun
    (pC (sfCanonΓL1_has_rt_destroy ro hndRt) (by decide) (by decide) (by decide) (by decide))
    _ m0 _ _ ?_⟩
  have hAfterRun : ∀ (rc : BitVec 64) (st : DecodeSt) (roots : Bag) (R : Mem 64 → Prop)
      (mR : Mem 64), (lkDecodeModel.inv slabPtr st roots ⋆ cell64 hitsPtr 0#64 ⋆ R) mR →
      ∃ leaked Rl, (cell64 (slabPtr + 1576#64) leaked ⋆ Rl) mR ∧
        lkCps lkRtDestroySpec (slabPtr, ()) (fun () m5 =>
          Qpost (if rc = 0#64 ∧ leaked ≠ 0#64 then 13#64 else rc) m5) mR := fun _ _ _ _ _ hmR =>
    let ⟨leaked, Rl, hmL, hDest⟩ := lkDecodeInv_rt_destroy_keep_m hmR
    ⟨leaked, Rl, hmL,
      lkRtDestroySpec_mono_d2 _ _ _ _ _ _ hDest fun () _ hh => ⟨hh, fun _ => hSound⟩⟩
  dsimp only [lkSfCheckArenaNativeSpec, sfWriteOptU64, lkCps]
  rw [ite_eq_right (by decide : ¬ hitsPtr = 0#64)]
  refine ⟨0#64, region slabPtr sfSlabLen ⋆ bytes filePtr nvEmptyLksfBytes ⋆
    bytes mvPtr nvValidLkmvBlob, by fperm hm0, fun m0b hm0b => ?_⟩
  rw [ite_eq_right (by decide)]
  let Rbufs := cell64 hitsPtr 0#64 ⋆ bytes filePtr nvEmptyLksfBytes ⋆ bytes mvPtr nvValidLkmvBlob
  have hmInit : (lkRtSlot slabPtr ⋆ (region (slabPtr + 1600#64) (sfSlabLen - 1600) ⋆ Rbufs)) m0b :=
    by have hSp0 : region slabPtr sfSlabLen =
           (region slabPtr 1600 ⋆ region (slabPtr + 1600#64) (sfSlabLen - 1600)) :=
         (region_merge_eq (by decide) (by decide)).symm
       rw [hSp0] at hm0b
       exact sep_mono (fun _ hr => region_to_lkRtSlot hr) (by dsimp only [Rbufs]; fperm hm0b)
  refine ⟨_, hmInit, fun m1 hm1 => ?_⟩
  have hSubLen : (BitVec.ofNat 64 sfSlabLen - 1600#64).toNat = sfSlabLen - 1600 := by decide
  let rm0 : LkRtMeta := ⟨0#64, 0, 0, 0, 0, 0⟩
  refine ⟨[], AllocMap.empty, lkRtMetaMem slabPtr rm0 ⋆ Rbufs,
    by rw [hSubLen]; fperm hm1, fun ok m2 hres => ?_⟩
  rcases hres with ⟨rfl, _, hm2⟩ | ⟨rfl, _, _, _, _, _, hm2⟩
  · refine ⟨[], AllocMap.empty, rm0, region (slabPtr + 1600#64) (sfSlabLen - 1600) ⋆ Rbufs, ?_⟩
    rw [ite_eq_left rfl]
    exact ⟨by rw [hSubLen] at hm2; fperm hm2, fun m' hm' =>
      ⟨⟨_, (by dsimp only [Rbufs] at hm'; fperm hm' : (cell64 hitsPtr 0#64 ⋆
        (MultiHeapInv slabPtr [] AllocMap.empty ⋆ lkRtMetaMem slabPtr rm0 ⋆
         region (slabPtr + 1600#64) (sfSlabLen - 1600) ⋆
         bytes filePtr nvEmptyLksfBytes ⋆ bytes mvPtr nvValidLkmvBlob)) m')⟩, fun _ => hSound⟩⟩
  · simp only [show (1#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte]
    dsimp only [lkSfRunArenaDecodedSpec, lkCps]
    refine ⟨_, AllocMap.empty, _, by fperm hm2, fun ab m3 hmal => ?_⟩
    dsimp only at hmal ⊢
    rcases hmal with ⟨rfl, _, hm3⟩ |
      ⟨regs3, abCap, _, habNe, _, hge88, _, hge16, _, hnwAb, _, hm3⟩
    · refine ⟨0#64, _, by unfold lkRtMetaMem at hm3; fperm hm3,
        [{ h := slabPtr + 1600#64 + BitVec.ofNat 64 (initPad (slabPtr + 1600#64)),
           base := slabPtr + 1600#64, cap := (BitVec.ofNat 64 sfSlabLen - 1600#64).toNat,
           live := AllocMap.empty }],
        AllocMap.empty, rm0, Rbufs, ?_⟩
      rw [ite_eq_left rfl]
      exact ⟨by simp only [List.nil_append] at hm3; fperm hm3, fun m' hm' =>
        ⟨⟨_, (by dsimp only [Rbufs] at hm'; fperm hm' : (cell64 hitsPtr 0#64 ⋆
          (MultiHeapInv slabPtr _ AllocMap.empty ⋆ lkRtMetaMem slabPtr rm0 ⋆
           bytes filePtr nvEmptyLksfBytes ⋆ bytes mvPtr nvValidLkmvBlob)) m')⟩, fun _ => hSound⟩⟩
    · rw [ite_eq_right habNe]
      have hge88' : 88 ≤ abCap := hge88
      have hSpAb := sf_region_split (a := ab) (n₁ := 88) (n₂ := abCap - 88) (by omega) (m := m3)
        (by rw [show 88 + (abCap - 88) = abCap by omega]; framecalc using hm3)
      obtain ⟨a0, a1, b0, b1, b2, b3, b4, b5, b6, b7, e0, e1, hm3Ab⟩ :=
        region_to_sfArenaBuf (ab := ab) (m := m3) (by framecalc using hSpAb)
      refine ⟨a0, a1, b0, b1, b2, b3, b4, b5, b6, b7, e0, e1,
        region (ab + 88#64) (abCap - 88) ⋆ MultiHeapInv slabPtr regs3
          (AllocMap.empty.insert ab abCap) ⋆ lkRtMetaMem slabPtr rm0 ⋆ Rbufs,
        by unfold sfArenaBufMem FullWpDecode.sfModeVSpecMem at hm3Ab; unfold lkSfModeVSpecMem
           fperm hm3Ab,
        fun m4 hm4 => ?_⟩
      have habOffNe : ∀ k : Nat, 1 ≤ k → k ≤ 16 → ab + BitVec.ofNat 64 k ≠ 0#64 :=
        fun k hk1 hk2 hz => by
          have h := congrArg BitVec.toNat hz
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (0#64 : BitVec 64).toNat = 0 from rfl,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
      let st0 : DecodeSt := (LkHeapMap.empty, AllocMap.empty.insert ab abCap)
      have habLive0 : lkDecodeModel.rawLive st0 ab 88 abCap :=
        ⟨AllocMap.insert_self _ _ _, habNe, hge88, hge16, hnwAb⟩
      let zeroMv := lkSfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32
      let mvZero := FullWpDecode.sfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64
        0#64 0#32 0#32
      have hFreeAb : ∀ (rc : BitVec 64) (stX : DecodeSt) (rtsX : Bag) (mX : Mem 64),
          lkDecodeModel.rawLive stX ab 88 abCap →
          (lkDecodeModel.inv slabPtr stX rtsX ⋆ cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆ zeroMv ⋆
           lkDecodeModel.rawSlack ab 88 abCap ⋆ Rbufs) mX →
          lkCps c0MheapFreeSpec (slabPtr, ab, ()) (fun () mF =>
            ∃ leaked Rl, (cell64 (slabPtr + 1576#64) leaked ⋆ Rl) mF ∧
              lkCps lkRtDestroySpec (slabPtr, ()) (fun () mG =>
                Qpost (if rc = 0#64 ∧ leaked ≠ 0#64 then 13#64 else rc) mG) mF) mX := by
        intro rc stX rtsX mX habX hmX
        have hreg := sep_mono (P' := region ab 88) (fun _ h => lkSfArenaBuf_to_region88 h)
          (by fperm hmX : ((cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆ zeroMv) ⋆
            (lkDecodeModel.inv slabPtr stX rtsX ⋆ lkDecodeModel.rawSlack ab 88 abCap ⋆ Rbufs)) mX)
        exact lkDecodeInv_mheap_free ⟨stX, rtsX, 88, abCap, Rbufs, habX, by fperm hreg,
          fun stF mF _ hmF => hAfterRun rc stF rtsX
            (bytes filePtr nvEmptyLksfBytes ⋆ bytes mvPtr nvValidLkmvBlob) mF
            (by dsimp only [Rbufs] at hmF; fperm hmF)⟩
      have hInv4 : (lkDecodeModel.inv slabPtr st0 bagEmpty ⋆ bytes filePtr nvEmptyLksfBytes ⋆
          cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆ (mvZero ⋆ cell64 hitsPtr 0#64 ⋆
            bytes mvPtr nvValidLkmvBlob ⋆ lkDecodeModel.rawSlack ab 88 abCap)) m4 := by
        have t' : (lkDecodeModel.inv slabPtr st0 bagEmpty ⋆
            (Rbufs ⋆ cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆ zeroMv ⋆
             lkDecodeModel.rawSlack ab 88 abCap)) m4 :=
          sep_mono (fun _ h => lkDecodeInv_of_single_raw h)
            (by fperm hm4 : ((MultiHeapInv slabPtr regs3 (AllocMap.empty.insert ab abCap) ⋆
              lkRtMetaMem slabPtr rm0) ⋆ (Rbufs ⋆ cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆
              zeroMv ⋆ region (ab + 88#64) (abCap - 88))) m4)
        dsimp only [Rbufs, zeroMv, mvZero] at t' ⊢; unfold FullWpDecode.sfModeVSpecMem
        unfold lkSfModeVSpecMem at t'; fperm t'
      refine ⟨by decide, by decide, habNe, habOffNe 8 (by decide) (by decide), nvEmptyLksfBytes,
        st0, bagEmpty, 0#64, 0#64, _, by decide, rfl, hInv4, fun rcE stE exE m5 hrcNe hpE hm5 => ?_,
        fun st5 ex5 declsPtr dPtrs tokD declsM m5 hp5 hdec5 hdLen _ _ hm5 => ?_⟩
      · dsimp only; rw [ite_eq_left hrcNe]
        exact hFreeAb _ stE (bagAdd exE bagEmpty) m5 (hpE.2 ab 88 abCap habLive0) (by
          dsimp only [Rbufs, zeroMv, mvZero] at hm5 ⊢; unfold FullWpDecode.sfModeVSpecMem at hm5
          unfold lkSfModeVSpecMem; fperm hm5)
      · dsimp only
        rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32),
          ite_eq_left (by decide : mvPtr ≠ 0#64)]
        have hEmptyDs : declsM = [] := by
          have he := (univDecodeFilePure_eq_sfDecodeFilePure nvEmptyLksfBytes).trans
            nvEmptyLksfBytes_decode
          rw [he] at hdec5; exact (Option.some.inj hdec5).symm
        subst hEmptyDs; have hdNil := List.eq_nil_of_length_eq_zero hdLen; subst hdNil
        let rts5 := bagAdd ex5 (bagAdd (bagOfNzList []) bagEmpty)
        let rBufTail := cell64 hitsPtr 0#64 ⋆ bytes filePtr nvEmptyLksfBytes ⋆ cell64 ab 0#64 ⋆
          cell64 (ab + 8#64) 0#64 ⋆ lkDecodeModel.rawSlack ab 88 abCap
        have hOptNil : ∀ st, optRawArray64 lkDecodeModel st 0#64 [] none = emp := fun _ =>
          funext fun _ => propext (by simp [optRawArray64])
        obtain ⟨hdp0, hm5'⟩ : declsPtr = 0#64 ∧
            (lkDecodeModel.inv slabPtr st5 rts5 ⋆ bytes mvPtr nvValidLkmvBlob ⋆ mvZero ⋆
              rBufTail) m5 := by
          obtain ⟨mA, mB, huA, hdA, hA, hB⟩ := sep_iff.mp (by fperm hm5 :
            (optRawArray64 lkDecodeModel st5 declsPtr [] tokD ⋆
              (lkDecodeModel.inv slabPtr st5 rts5 ⋆ bytes mvPtr nvValidLkmvBlob ⋆ mvZero ⋆
               cell64 hitsPtr 0#64 ⋆ bytes filePtr nvEmptyLksfBytes ⋆ cell64 ab declsPtr ⋆
               cell64 (ab + 8#64) 0#64 ⋆ lkDecodeModel.rawSlack ab 88 abCap)) m5)
          dsimp only [optRawArray64] at hA; simp only [List.length_nil, ↓reduceIte] at hA
          rcases hA with ⟨rfl, hEmpA⟩
          have hmEq : mB = m5 := by
            have h1 := sep_iff.mpr ⟨mA, mB, huA, hdA, hEmpA, rfl⟩; rwa [emp_sep] at h1
          exact ⟨rfl, hmEq ▸ by dsimp only [rBufTail]; fperm hB⟩
        subst hdp0
        have hab5 : lkDecodeModel.rawLive st5 ab 88 abCap := hp5.2 ab 88 abCap habLive0
        have hMvTl0 : ∀ tl rest, univDecU64 nvValidLkmvBlob = some (tl, rest) →
            32 ≤ tl → tl ≤ 16777216 → tl ≤ nvValidLkmvBlob.length := by
          intro tl rest h; simp only [nvValidLkmvBlob, univDecU64] at h
          rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, _⟩; decide
        refine ⟨by decide, by decide, habOffNe 16 (by decide) (by decide), nvValidLkmvBlob, st5,
          rts5, 0#32, _, by decide, by decide, hMvTl0, hm5',
          fun rcE stE exE m6 hrcNe hpE hm6 => ?_,
          fun st6 ex6 rsl ev roH pm cw cs pins np pes tokP mvM m6 hp6 _ hMvProps hm6 => ?_⟩
        · dsimp only; refine ⟨0#64, 0#64, _, by dsimp only [rBufTail] at hm6; fperm hm6, ?_⟩
          rw [ite_eq_left hrcNe]
          refine ⟨by decide, by decide, stE, [], none, bagAdd exE rts5, _, rfl, by
              rw [hOptNil, show bagOfNzList [] = bagEmpty from rfl, bagAdd_empty_left]
              dsimp only [rBufTail] at hm6; framecalc using hm6,
            fun stF exF mF _ hstEq hmF => by
              rw [hstEq rfl] at hmF
              exact hFreeAb _ stE _ mF (hpE.2 ab 88 abCap hab5) (by
                dsimp only [Rbufs, zeroMv]; unfold FullWpDecode.sfModeVSpecMem at hmF
                unfold lkSfModeVSpecMem; fperm hmF)⟩
        · dsimp only; refine ⟨0#64, 0#64, _, by dsimp only [rBufTail] at hm6; fperm hm6, ?_⟩
          rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
          obtain ⟨hnp1, hnpLe, hpinsNe, hpesLen, hpinsLive, _⟩ := hMvProps
          let mvRoots := bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev) (bagAdd (bagOfOpt roH)
            (bagAdd (bagOfOpt pm) (bagAdd (bagOfOpt cw) (bagAdd (bagOfOpt cs)
              (bagAdd (bagOfPins (pes.map fun e => (e.1, e.2.1))) rts5))))))
          let rts6 := bagAdd ex6 mvRoots
          let R_mv6 := FullWpDecode.sfModeVSpecMem (ab + 16#64) rsl ev roH pm cw cs pins np
            1#32 0#32 ⋆ univPinArrayMem pins pes ⋆
            lkDecodeModel.rawSlack pins (np.toNat * 32) tokP ⋆ bytes mvPtr nvValidLkmvBlob ⋆
            rBufTail
          have hab6 : lkDecodeModel.rawLive st6 ab 88 abCap := hp6.2 ab 88 abCap hab5
          have hAfterMv : ∀ (rc : BitVec 32) (stM : DecodeSt) (exM : Bag) (mM : Mem 64),
              lkDecodeModel.PreservesRoots st6 stM rts6 →
              (lkDecodeModel.inv slabPtr stM (bagAdd exM rts6) ⋆ R_mv6) mM →
              lkCps (univFreeModeVSpecSpec lkDecodeModel) (slabPtr, ab + 16#64, ()) (fun () mF =>
                ∃ d5 n5 Rd5, (cell64 ab d5 ⋆ cell64 (ab + 8#64) n5 ⋆ Rd5) mF ∧
                  lkCps (univFreeObjArraySpec lkDecodeModel) (slabPtr, d5, n5, ()) (fun () mG =>
                    lkCps c0MheapFreeSpec (slabPtr, ab, ()) (fun () mH =>
                      ∃ leaked Rl, (cell64 (slabPtr + 1576#64) leaked ⋆ Rl) mH ∧
                        lkCps lkRtDestroySpec (slabPtr, ()) (fun () mI =>
                          Qpost (if rc.setWidth 64 = 0#64 ∧ leaked ≠ 0#64 then 13#64
                                 else rc.setWidth 64) mI) mH) mG) mF) mM := by
            intro rc stM exM mM hpM hmM; dsimp only [lkCps, univFreeModeVSpecSpec]
            rw [ite_eq_right (not_or.mpr ⟨by decide, habOffNe 16 (by decide) (by decide)⟩)]
            have hPinsNeAb : ab ≠ pins := by
              intro heq; subst heq; cases hpes : pes with
              | nil => rw [hpes] at hpesLen; simp at hpesLen; omega
              | cons e0 rest =>
                exact sep_cell64_self_false_m (by
                  dsimp only [R_mv6, rBufTail] at hmM; rw [hpes] at hmM
                  unfold univPinArrayMem univPinEntryMem at hmM
                  exact (by fperm hmM : (cell64 ab 0#64 ⋆ cell64 ab e0.1 ⋆ _) mM))
            refine ⟨stM, rsl, ev, roH, pm, cw, cs, pins, np, 1#32, 0#32, pes, some tokP,
              bagAdd exM (bagAdd ex6 rts5), bytes mvPtr nvValidLkmvBlob ⋆ rBufTail,
              by rw [ite_eq_right hpinsNe]
                 exact ⟨hpesLen, by omega, tokP, rfl, hpM.2 pins (np.toNat * 32) tokP hpinsLive⟩,
              by
                have hbagEq : bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev) (bagAdd (bagOfOpt roH)
                    (bagAdd (bagOfOpt pm) (bagAdd (bagOfOpt cw) (bagAdd (bagOfOpt cs)
                      (bagAdd (bagOfPins (pes.map fun e => (e.1, e.2.1)))
                        (bagAdd exM (bagAdd ex6 rts5)))))))) = bagAdd exM rts6 := by
                  funext q; dsimp only [rts6, mvRoots, bagAdd]; omega
                rw [hbagEq]; dsimp only [R_mv6, Option.elim] at hmM ⊢; fperm hmM,
              fun stD exD mD hpD hmD => ?_⟩
            rw [ite_eq_right hpinsNe] at hpD
            refine ⟨0#64, 0#64, _, by dsimp only [rBufTail] at hmD; fperm hmD, ?_⟩
            refine ⟨by decide, by decide, stD, [], none,
              bagAdd exD (bagAdd exM (bagAdd ex6 rts5)), _, rfl, by
                rw [hOptNil, show bagOfNzList [] = bagEmpty from rfl, bagAdd_empty_left]
                dsimp only [rBufTail] at hmD; framecalc using hmD,
              fun stE exE mE _ hstEq hmE => by
                rw [hstEq rfl] at hmE
                exact hFreeAb _ stD _ mE (hpD.2 ab 88 abCap hPinsNeAb (hpM.2 ab 88 abCap hab6)) (by
                  dsimp only [Rbufs, zeroMv]; unfold FullWpDecode.sfModeVSpecMem at hmE
                  unfold lkSfModeVSpecMem; fperm hmE)⟩
          dsimp only [lkSfCheckFileModeVSpec, lkCps]
          rw [ite_eq_right (not_or.mpr ⟨by decide, habOffNe 16 (by decide) (by decide)⟩)]
          refine ⟨1#32, _, by unfold FullWpDecode.sfModeVSpecMem at hm6; fperm hm6, ?_⟩
          rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32)]
          refine lkDecodeInv_mheap_malloc ⟨by decide, st6, rts6, R_mv6, by fperm hm6,
            fun stO mO hpO hmO => by
              dsimp only; rw [ite_eq_left rfl]
              exact hAfterMv 15#32 stO bagEmpty mO hpO (by rw [bagAdd_empty_left]; exact hmO),
            fun blk st7 tokB m7 hblkNe hp7 hBlkLive hBlkFresh hm7 => ?_⟩
          dsimp only; rw [ite_eq_right hblkNe]
          rw [show (448#64 : BitVec 64).toNat = 448 from rfl] at hBlkLive hm7
          have hm7sp : (region blk 216 ⋆ region (blk + 216#64) 184 ⋆ region (blk + 400#64) 48 ⋆
              lkDecodeModel.inv slabPtr st7 rts6 ⋆ lkDecodeModel.rawSlack blk 448 tokB ⋆
              R_mv6) m7 := by
            have s1 := sf_region_split (a := blk) (n₁ := 216) (n₂ := 232) (by decide) (by fperm hm7)
            have s2 := sf_region_split (a := blk + 216#64) (n₁ := 184) (n₂ := 48) (by decide)
              (by fperm s1)
            simp only [BitVec.add_assoc] at s2; fperm s2
          refine ⟨0#64, region (blk + 216#64) 184 ⋆ region (blk + 400#64) 48 ⋆
            lkDecodeModel.inv slabPtr st7 rts6 ⋆ lkDecodeModel.rawSlack blk 448 tokB ⋆ R_mv6,
            by simp only [↓reduceIte]; exact ⟨trivial, by fperm hm7sp⟩, fun m8 hm8 => ?_⟩
          simp only [↓reduceIte] at hm8
          refine ⟨st7, rts6, _, by unfold lkTcStateInitPreNgen at hm8; fperm hm8,
            fun stO exO m9 hpO hm9 => ?_, fun nm st8 ex8 m9 _ hp8 hm9 => ?_⟩
          · dsimp only; simp only [↓reduceIte]
            have hm9Reg : (lkDecodeModel.inv slabPtr stO (bagAdd exO rts6) ⋆ region blk 448 ⋆
                lkDecodeModel.rawSlack blk 448 tokB ⋆ R_mv6) m9 := by
              have h216 := lkTcStateMem_to_region216_m (st := blk) (m := m9) (R :=
                region (blk + 216#64) 184 ⋆ region (blk + 400#64) 48 ⋆
                lkDecodeModel.inv slabPtr stO (bagAdd exO rts6) ⋆
                lkDecodeModel.rawSlack blk 448 tokB ⋆ R_mv6) (by unfold lkTcStateMem; fperm hm9)
              have h400 := sf_region_merge (a := blk) (n₁ := 216) (n₂ := 184) (by decide)
                (by fperm h216)
              fperm (sf_region_merge (a := blk) (n₁ := 400) (n₂ := 48) (by decide) (by fperm h400))
            exact lkDecodeInv_mheap_free ⟨stO, bagAdd exO rts6, 448, tokB, R_mv6,
              hpO.2 blk 448 tokB hBlkLive, hm9Reg, fun stF mF hpF hmF =>
                hAfterMv 15#32 stF exO mF (lkDecode_preservesRoots_malloc_free hp7 hBlkFresh hpO
                  (hpF.mono fun _ hq => bagAdd_pos_right hq)) hmF⟩
          · dsimp only; simp only [show (1#32 : BitVec 32) ≠ 0#32 by decide, ↓reduceIte]
            obtain ⟨c0, c1, c2, c3, t0, t1, t2, t3, t4, t5, t6,
              u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, hm9Mid⟩ :=
              region184_to_modeVBlkMid_m (blk := blk) (m := m9) (by fperm hm9)
            refine ⟨rsl, ev, roH, pm, cw, cs, pins, np, 1#32, 0#32, pCb, pExec,
              c0, c1, c2, c3, t0, t1, t2, t3, t4, t5, t6,
              u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, _, hCb, hEx,
              by dsimp only [R_mv6, rBufTail] at hm9Mid
                 unfold FullWpDecode.sfModeVSpecMem at hm9Mid
                 unfold lkSfModeVSpecMem; fperm hm9Mid, fun m10 hm10 => ?_⟩
            refine ⟨_, by fperm hm10, fun m11 hm11 => ?_⟩
            refine lkSfCheckFileEmpty_decode_witness (by decide)
              (st0 := st8) (roots := bagAdd (bagSingle nm) (bagAdd ex8 rts6))
              (by fperm hm11) fun rc st9 ex9 m12 hp9 hm12 => ?_
            rw [ite_eq_right (by decide : ¬ hitsPtr = 0#64)]
            let tcZ := lkTcStateMem blk slabPtr 0#64 0#64 nm 0#64 0#64 0#64 0#64 0#64 0#64 0#64
              0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
            let rts9 := bagAdd ex9 (bagAdd (bagSingle nm) (bagAdd ex8 rts6))
            let Rrest13 := cell64 (blk + 400#64) pCb ⋆
              cell64 (blk + 400#64 + 8#64) (blk + 296#64) ⋆
              cell (t := i32) (blk + 400#64 + 16#64) 0#32 ⋆
              cell (t := i32) (blk + 400#64 + 20#64) 1#32 ⋆
              cell64 (blk + 400#64 + 32#64) 0#64 ⋆ cell64 (blk + 400#64 + 40#64) 0#64 ⋆
              lkDecodeModel.rawSlack blk 448 tokB ⋆
              lkSfModeVSpecMem (ab + 16#64) rsl ev roH pm cw cs pins np 1#32 0#32 ⋆
              lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
              lkSfWpTriggerMem (blk + 248#64) 0#32 0#32 0#64 0#64 0#64 0#64 0#64 ⋆
              lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
                roH pm cw cs pExec 0#64 0#64 0#64 0#64 0#64 ⋆
              univPinArrayMem pins pes ⋆ lkDecodeModel.rawSlack pins (np.toNat * 32) tokP ⋆
              bytes mvPtr nvValidLkmvBlob ⋆ bytes filePtr nvEmptyLksfBytes ⋆
              cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆ lkDecodeModel.rawSlack ab 88 abCap
            have hm12' : (cell64 (blk + 424#64) 0#64 ⋆ cell64 hitsPtr 0#64 ⋆
                (lkDecodeModel.inv slabPtr st9 rts9 ⋆ tcZ ⋆ Rrest13)) m12 := by
              unfold lkAccelHooksMem at hm12; dsimp only [tcZ, rts9, Rrest13]; unfold lkTcStateMem
              rw [← show (blk + 400#64) + 24#64 = blk + 424#64 by rw [BitVec.add_assoc]; rfl]
              fperm hm12
            refine ⟨0#64, 0#64, _, hm12', fun m13 hm13 => ?_⟩
            have hm13Ng : (lkDecodeModel.inv slabPtr st9
                (bagAdd (bagSingle nm) (bagAdd ex9 (bagAdd ex8 rts6))) ⋆ tcZ ⋆
                (cell64 (blk + 424#64) 0#64 ⋆ cell64 hitsPtr 0#64 ⋆ Rrest13)) m13 := by
              rw [show rts9 = bagAdd (bagSingle nm) (bagAdd ex9 (bagAdd ex8 rts6)) by
                funext q; dsimp only [rts9, bagAdd]; omega] at hm13; fperm hm13
            refine lkTcStateDestroyDecode_emptyCaches (st0 := st9)
              (roots := bagAdd ex9 (bagAdd ex8 rts6)) hm13Ng fun st10 ex10 m14 hp10 hm14 => ?_
            have hm14Reg : (lkDecodeModel.inv slabPtr st10
                (bagAdd ex10 (bagAdd ex9 (bagAdd ex8 rts6))) ⋆ region blk 448 ⋆
                lkDecodeModel.rawSlack blk 448 tokB ⋆ R_mv6) m14 := by
              dsimp only [Rrest13] at hm14
              have h184 := lkSfModeVBlockMid_to_region184 (blk := blk) (m := m14) (by fperm hm14)
              have h48 := lkAccelHooksMem_to_region48 (p := blk + 400#64) (m := m14) (by
                unfold lkAccelHooksMem
                rw [show (blk + 400#64) + 24#64 = blk + 424#64 by rw [BitVec.add_assoc]; rfl]
                fperm h184)
              have h448m := sf_region_merge (a := blk) (n₁ := 400) (n₂ := 48) (by decide)
                (by fperm (sf_region_merge (a := blk) (n₁ := 216) (n₂ := 184) (by decide)
                  (by fperm h48)))
              dsimp only [R_mv6, rBufTail]; unfold FullWpDecode.sfModeVSpecMem
              unfold lkSfModeVSpecMem at h448m; fperm h448m
            exact lkDecodeInv_mheap_free ⟨st10, bagAdd ex10 (bagAdd ex9 (bagAdd ex8 rts6)),
              448, tokB, R_mv6,
              hp10.2 blk 448 tokB (hp9.2 blk 448 tokB (hp8.2 blk 448 tokB hBlkLive)), hm14Reg,
              fun stF mF hpF hmF => by
                have hpS := lkDecode_preservesRoots_malloc_free hp7 hBlkFresh
                  (hp8.trans ((hp9.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)).trans
                    (hp10.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))))
                  (hpF.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq)))
                rw [show bagAdd ex10 (bagAdd ex9 (bagAdd ex8 rts6)) =
                    bagAdd (bagAdd ex10 (bagAdd ex9 ex8)) rts6 by
                  funext q; dsimp only [bagAdd]; omega] at hmF
                exact hAfterMv rc stF (bagAdd ex10 (bagAdd ex9 ex8)) mF hpS hmF⟩

end

/-! ## 5. Direct `#assert_std3` Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sfCanonΓL1_has_nat_beq_ro
#assert_std3 sfCanonΓL1_has_name_eq_ro
#assert_std3 sfCanonΓL1_has_sf_env_find_local
#assert_std3 sfCanonΓL1_has_env_clean_valid_full
#assert_std3 sfCanonΓL1_has_env_pins_cache_hit
#assert_std3 sfCanonΓL1_has_env_pins_cache_set
#assert_std3 sfCanonΓL1_has_ro_check_pin_entry
#assert_std3 lkSfVerifyEnvPinnedRealSpec
#assert_std3 lkSfVerifyEnvPinnedRealSpec_mono
#assert_std3 sfCanonΓL1_has_verify_env_pinned
#assert_std3 sfCanonΓL1_has_decode_mode_v_blob_live
#assert_std3 lkCpp0AccelHooksInitSpec_mono_m
#assert_std3 sfCanonΓ1b_has_accel_hooks_init
#assert_std3 sf3b_prefix_of_1b
#assert_std3 lkSfCheckFileModeVSpec_mono
#assert_std3 sf3b_has_check_file_mode_v_gen
#assert_std3 sfFullWithNativeBinCodeSpec
#assert_std3 sfFullWithNativeBinΓ
#assert_std3 nbPreZero
#assert_std3 nbPreAllocWork
#assert_std3 nbPreRunBin
#assert_std3 nbPreCbGates
#assert_std3 nbPreNativeBinCb
#assert_std3 sfFullWithNativeBinΓ_of_canon
#assert_std3 sfFullWithNativeBinΓ_has_native_bin_cb
#assert_std3 sfFullWithNativeBin_whnf_conservative_bounded8
#assert_std3 specConj
#assert_std3 specConj_mono
#assert_std3 func_wp_conj_of_env
#assert_std3 sfCanonΓL1_embeds_decodeBridge_conj
#assert_std3 sfCanonΓL1_has_decode_file_conj
#assert_std3 sfCanonΓL1_has_decode_mode_v_blob_conj
#assert_std3 lkSfModeVBlockMid_to_region184
#assert_std3 lkAccelHooksMem_to_region48
#assert_std3 lkSfCheckFileModeVSpec_sound_bounded_ext
#assert_std3 lkSfModeVArenaSpec
#assert_std3 lk_sf_check_arena_native_modeV_driver_wp
#assert_std3 lk_sf_check_arena_native_modeV_driver_ext_wp
#assert_std3 lk_sf_check_arena_native_modeV_unified_wp
#assert_std3 lk_sf_check_arena_native_modeV_hbody_bridge
#assert_std3 nvValidLkmvBlob
#assert_std3 nvValidLkmvBlob_decode
#assert_std3 nvModeVArenaMem
#assert_std3 nvModeVArenaMem_split
#assert_std3 nv_modeV_arena_driver_concrete_mem

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpModeV
