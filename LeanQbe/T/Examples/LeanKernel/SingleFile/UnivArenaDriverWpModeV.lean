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
open LeanKernel.Spec Spec.Model Spec.Consistency Spec.CallSafeAdequacy Spec.TcEnvMetaCastCore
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
open UnivSingleFileDeclLoop UnivTcFullCicBase UnivTcFullCicCastEnv
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaDriverWpPlain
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
  sfCanonΓ3bPre sfCanonΓ sfCanonΓplain sfNativeBinPlainΓ sfCanonΓ1bWithNb sfCanonΓ2WithNb
  sfCanonΓ3aPreWithNb sfCanonΓ3aWithNb sfCanonΓ3bPreWithNb sfCanonΓWithNb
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
        (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec
          lkEnvDestroyExtSpec
          (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec S_stInit S_stDest
            S_decl))) := by
  have hxb : EnvXFree (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) := by
    unfold sfCanonΓ3bPre; exact foldFnEnv_xFree _ _ _ _
  have hFile := sf3b_has_check_file_from_empty_gen deps api hL2Sub modeV ro hL1Le hndRt
    hStIM hStIXf hStI hStDM hStDXf hStD hDcM hDecl
    (rest := [lk_sf_check_decls_native, lk_sf_check_file_native]) (by decide)
  have hFileM := lkSfCheckFileFromEmptySpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    sfEnvInitSpec_mono_d2 lkEnvDestroyExtSpec_mono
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

/-! ## 2. `[P1-1]` `SF-4a` `lk_sf_native_bin_cb` Lifter inside Pass-1 `sfNativeBinPlainΓ` -/

/-- **`[P1-1]` Lift `SF-4a`'s `lk_sf_native_bin_cb_wp` directly into Pass-1 `sfNativeBinPlainΓ`:**
wired to REAL `lk_sf_verify_env_pinned`, REAL `c0_mheap_{malloc,free}`, REAL `lk_sf_nb_zero_bytes`,
REAL `lk_sf_nb_alloc_zero_work`, REAL `lk_sf_nb_run_bin` (`lkSfNativeBinsCodeSpec ro bins`), and
REAL `lk_sf_nb_cb_gates`! -/
theorem sfNativeBinPlainΓ_has_native_bin_cb {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) (ro : RoState)
    (bins : List VerifiedNativeBin)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {S_recog : Spec [i64, i64, i64, i64] [i32]} {S_std3 : Spec [i64, i64, i64] [i32]}
    {S_chkPrf : Spec [i64, i64, i64] [i32]}
    {S_allocCp : Spec [i64, i64, i64] [i64]} {S_mkU64 : Spec [i64, i64, i64] [i64]}
    (hRcM : SpecMono S_recog) (hStM : SpecMono S_std3) (hCpM : SpecMono S_chkPrf)
    (hAcM : SpecMono S_allocCp) (hU6M : SpecMono S_mkU64)
    (hRecog : (foldFnEnv ro (lkSfNativeBinsCodeSpec ro bins)
      (sfCanonΓplain L1Mod L2PlainMod semL2Plain ro) nbPreNativeBinCb).Has
      "lk_sf_nb_recognize_trigger" S_recog)
    (hStd3 : (sfCanonΓplain L1Mod L2PlainMod semL2Plain ro).Has "lk_sf_check_expr_std3" S_std3)
    (hChkPrf : (foldFnEnv ro (lkSfNativeBinsCodeSpec ro bins)
      (sfCanonΓplain L1Mod L2PlainMod semL2Plain ro) nbPreCbGates).Has
      "lk_sf_nb_check_proof" S_chkPrf)
    (hAllocCp : (foldFnEnv ro (lkSfNativeBinsCodeSpec ro bins)
      (sfCanonΓplain L1Mod L2PlainMod semL2Plain ro) nbPreRunBin).Has
      "lk_sf_nb_alloc_copy_buf" S_allocCp)
    (hMkU64 : (foldFnEnv ro (lkSfNativeBinsCodeSpec ro bins)
      (sfCanonΓplain L1Mod L2PlainMod semL2Plain ro) nbPreRunBin).Has
      "lk_sf_nb_mk_u64_expr" S_mkU64) :
    (sfNativeBinPlainΓ L1Mod L2PlainMod semL2Plain ro bins).Has
      "lk_sf_native_bin_cb"
      (lkSfNativeBinCbSpec S_recog
        (lkSfNbCbGatesSpec S_std3 lkSfVerifyEnvPinnedRealSpec S_chkPrf
          (lkSfNbRunBinSpec ro (lkSfNativeBinsCodeSpec ro bins)
            S_allocCp (lkSfNbAllocZeroWorkSpec c0MheapMallocSpec lkSfNbZeroBytesSpec)
            c0MheapFreeSpec S_mkU64))) := by
  let Γp := sfCanonΓplain L1Mod L2PlainMod semL2Plain ro
  let Ψ := lkSfNativeBinsCodeSpec ro bins
  let S_aw := lkSfNbAllocZeroWorkSpec c0MheapMallocSpec lkSfNbZeroBytesSpec
  let S_rb := lkSfNbRunBinSpec ro Ψ S_allocCp S_aw c0MheapFreeSpec S_mkU64
  have hxb : EnvXFree Γp := by dsimp only [Γp]; unfold sfCanonΓplain; exact foldFnEnv_xFree _ _ _ _
  have hZero : (foldFnEnv ro Ψ Γp nbPreAllocWork).Has
      "lk_sf_nb_zero_bytes" lkSfNbZeroBytesSpec := by
    change (foldFnEnv ro Ψ Γp (nbPreZero ++ lk_sf_nb_zero_bytes ::
      [lk_sf_nb_extract_args, lk_sf_nb_recognize_trigger, lk_sf_nb_mk_app_borrowed_nat,
       lk_sf_nb_mk_u64_expr, lk_sf_nb_mk_expected_type, lk_sf_nb_check_proof,
       lk_sf_nb_alloc_copy_buf])).Has _ _
    exact foldFnEnv_has_of_wpRoInd_split hxb (by decide)
      (fun xs m Q hs => lk_sf_nb_zero_bytes_wp ro _ _ xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hAllocWork : (foldFnEnv ro Ψ Γp nbPreRunBin).Has "lk_sf_nb_alloc_zero_work" S_aw :=
    foldFnEnv_has_of_wpRoInd_split (pre := nbPreAllocWork) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_nb_alloc_zero_work_wp ro _ _ c0MheapMallocSpec_mono_d2
        lkSfNbZeroBytesSpec_mono (sfNativeBinPlainΓ_of_plain ro bins
          (sfCanonΓplain_of_L1 deps ro hL1Le (sfCanonΓL1_has_mheap_malloc ro hndRt)) (by decide))
        hZero xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hAwM : SpecMono S_aw := by
    rintro ⟨rt, wcap, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [S_aw, lkSfNbAllocZeroWorkSpec, lkCps] at h ⊢
    refine c0MheapMallocSpec_mono_d2 _ _ _ _ _ _ h fun ⟨raw, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
    by_cases hr : raw = 0#64; · rw [ite_eq_left hr] at h1 ⊢; exact hi _ _ h1
    · rw [ite_eq_right hr] at h1 ⊢
      exact lkSfNbZeroBytesSpec_mono _ _ _ _ _ _ h1 fun () m2 => hi _ m2
  have hRunBin : (foldFnEnv ro Ψ Γp nbPreCbGates).Has "lk_sf_nb_run_bin" S_rb :=
    foldFnEnv_has_of_wpRoInd_split (pre := nbPreRunBin) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_nb_run_bin_wp ro _ _ hAcM hAwM c0MheapFreeSpec_mono_d2 hU6M
        hAllocCp hAllocWork (sfNativeBinPlainΓ_of_plain ro bins
          (sfCanonΓplain_of_L1 deps ro hL1Le (sfCanonΓL1_has_mheap_free ro hndRt)) (by decide))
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
    rcases hPsi with ⟨bin, hmem, ha, hb, haddr, hnb⟩
    refine ⟨bin, hmem, ha, hb, haddr, ?_⟩; dsimp only at hnb ⊢
    rcases hnb with ⟨b0, b1, wc, hwp, R, e0, e1, e2, p0, p1, p2, al2, fit, wl, nw, hm, hQ⟩
    refine ⟨b0, b1, wc, hwp, R, e0, e1, e2, p0, p1, p2, al2, fit, wl, nw, hm, fun m' hm' => ?_⟩
    exact c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ (hQ m' hm') fun () _ h5 =>
      c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ h5 fun () _ h6 =>
      c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ h6 fun () _ ⟨u64H, Ru, hmu, hU6c⟩ =>
        ⟨u64H, Ru, hmu, hU6M _ _ _ _ _ _ hU6c fun ⟨outE, ⟨⟩⟩ m8 h8 => by
          dsimp only at h8 ⊢; by_cases ho0 : outE = 0#64
          · rw [ite_eq_left ho0] at h8 ⊢; exact hOomM 15#32 m8 h8
          · rw [ite_eq_right ho0] at h8 ⊢; exact hi _ _ h8⟩
  have hCbGates : (foldFnEnv ro Ψ Γp nbPreNativeBinCb).Has "lk_sf_nb_cb_gates"
      (lkSfNbCbGatesSpec S_std3 lkSfVerifyEnvPinnedRealSpec S_chkPrf S_rb) :=
    foldFnEnv_has_of_wpRoInd_split (pre := nbPreCbGates) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_nb_cb_gates_wp ro _ _ hStM lkSfVerifyEnvPinnedRealSpec_mono hCpM hRbM
        (sfNativeBinPlainΓ_of_plain ro bins hStd3 (by decide))
        (sfNativeBinPlainΓ_of_plain ro bins
          (sfCanonΓplain_of_L1 deps ro hL1Le (sfCanonΓL1_has_verify_env_pinned ro hndRt))
          (by decide))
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
  have hNbEq : lkSfNativeBinMod.fns = nbPreNativeBinCb ++ lk_sf_native_bin_cb :: [] := rfl
  unfold sfNativeBinPlainΓ; rw [hNbEq]
  exact foldFnEnv_has_of_wpRoInd_split hxb (by decide)
    (fun xs m Q hs => lk_sf_native_bin_cb_wp ro _ _ hRcM hGtM hRecog hCbGates xs m Q _ hs)
    (fun _ _ _ _ _ h => h)

/-! ## 3. Mode-V Drivers, `CastB`, `mvPtr = 0` Fallback & `sfCanonΓWithNb` (`[P0-1, P0-2, P1-1]`) -/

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

private theorem lkSfCheckFileModeVSpec_core {ro : RoState} {S_stDest : Spec [i64] []}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {rt declsPtr mv outHits : BitVec 64} {ds : List LkDecl} {ptrs : List (BitVec 64)}
    {H0 : LkHeapMap} {F0 : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32]} {PRes : Prop}
    (hStDM : SpecMono S_stDest) (hOutM : SpecMono S_declOut)
    (hFileSound : ∀ (blk : BitVec 64) (F4 : Mem 64 → Prop) (m4 : Mem 64) (Kf : Post [i32]),
      (LkLiveHeapInvCore rt H0 ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆ F4) m4 →
      lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec lkEnvDestroyExtSpec
        (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
          S_declIn)
        (rt, 0#64, declsPtr, BitVec.ofNat 64 ds.length, blk + 400#64, ()) m4 Kf
        (fun _ _ _ _ => False) →
      lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec lkEnvDestroyExtSpec
        (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
          S_declOut)
        (rt, 0#64, declsPtr, BitVec.ofNat 64 ds.length, blk + 400#64, ()) m4
        (fun (rc, ()) m' => Kf (rc, ()) m' ∧ (rc = 0#32 → PRes)) (fun _ _ _ _ => False))
    (hArr0 : (LkLiveHeapInvCore rt H0 ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0) m0)
    (hPre : lkSfCheckFileModeVSpec ro c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
      S_stDest lkCpp0AccelHooksInitSpec
      (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec
        lkEnvDestroyExtSpec
        (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
          S_declIn))
      (rt, declsPtr, BitVec.ofNat 64 ds.length, mv, outHits, ()) m0 Q (fun _ _ _ _ => False)) :
    lkSfCheckFileModeVSpec ro c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
      lkCpp0AccelHooksInitSpec
      (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec
        lkEnvDestroyExtSpec
        (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
          S_declOut))
      (rt, declsPtr, BitVec.ofNat 64 ds.length, mv, outHits, ()) m0
      (fun (rc, ()) m' => Q (rc, ()) m' ∧ (rc = 0#32 → PRes)) (fun _ _ _ _ => False) := by
  have hMh := sfMHeapFrameOk_real rt
  have hErr : ∀ (e : BitVec 32) (m' : Mem 64), e ≠ 0#32 → Q (e, ()) m' →
      Q (e, ()) m' ∧ (e = 0#32 → PRes) := fun _ _ hne hq => ⟨hq, fun h => absurd h hne⟩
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
  refine lkTcStateInitExtSpec_mono _ _ _ _ _ _
    (lkTcStateInitExtSpec_pres (kept := []) hm1sp (fun _ h => by cases h) h1)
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
  have hFileOut := hFileSound blk _ m4 _ hm4Core (hk4 m4 hm4Rhk)
  refine lkSfCheckFileFromEmptySpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    sfEnvInitSpec_mono_d2 lkEnvDestroyExtSpec_mono
    (lkSfCheckDeclsHooksSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
      lkTcStateInitExtSpec_mono hStDM hOutM) _ _ _ _ _ _ hFileOut fun ⟨rc, ⟨⟩⟩ m5 ⟨h5, hRes5⟩ => ?_
  have hDone : ∀ m6, lkCps S_stDest (blk, ()) (fun () m7 =>
      lkCps c0MheapFreeSpec (rt, blk, ()) (fun () m8 => Q (rc, ()) m8) m7) m6 →
      lkCps S_stDest (blk, ()) (fun () m7 =>
      lkCps c0MheapFreeSpec (rt, blk, ()) (fun () m8 => Q (rc, ()) m8 ∧ (rc = 0#32 → PRes)) m7)
        m6 := fun _ hm6 =>
    hStDM _ _ _ _ _ _ hm6 fun () _ hm7 =>
      c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ hm7 fun () m8 hq8 => ⟨hq8, hRes5⟩
  by_cases ho : outHits = 0#64
  · rw [ite_eq_left ho] at h5 ⊢; exact hDone m5 h5
  · rw [ite_eq_right ho] at h5 ⊢; rcases h5 with ⟨hits, oldOut, Rh, hm5, hk6⟩
    exact ⟨hits, oldOut, Rh, hm5, fun m6 hm6 => hDone m6 (hk6 m6 hm6)⟩

/-- **Full-Freeing CPS Soundness for `lkSfCheckFileModeVSpec`** over unconditional
`lkTcStateInitExtSpec` + `lkEnvDestroyExtSpec` + ANY `SpecMono S_stDest` (`[P0-1, P0-2]`)! -/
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
    (hPre : lkSfCheckFileModeVSpec ro c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
      S_stDest lkCpp0AccelHooksInitSpec
      (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec
        lkEnvDestroyExtSpec
        (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
          S_declIn))
      (rt, declsPtr, BitVec.ofNat 64 ds.length, mv, outHits, ()) m0 Q (fun _ _ _ _ => False)) :
    lkSfCheckFileModeVSpec ro c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
      lkCpp0AccelHooksInitSpec
      (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec
        lkEnvDestroyExtSpec
        (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
          S_declOut))
      (rt, declsPtr, BitVec.ofNat 64 ds.length, mv, outHits, ()) m0
      (fun (rc, ()) m' => Q (rc, ()) m' ∧ (rc = 0#32 → SfStreamSoundB8 ds))
      (fun _ _ _ _ => False) :=
  lkSfCheckFileModeVSpec_core hStDM hOutM
    (fun blk _ _ _ hm4 h4 => lkSfCheckFileFromEmptySpec_sound_bounded_ext hDec hPol hStDM hOutM
      (hStep blk) hLive0 hm4 h4) hArr0 hPre

/-- **`[P1-3]` 19-Rule `CastB` Full-Freeing CPS Soundness for `lkSfCheckFileModeVSpec`** over
`lkTcStateInitExtSpec` + `lkEnvDestroyExtSpec` + `SfLoopStepSoundCastB`! -/
theorem lkSfCheckFileModeVSpec_castB_sound_bounded_ext {CanonAxOk : LkAxiomVal → Prop}
    {ro : RoState} {S_stDest : Spec [i64] []}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {rt declsPtr mv outHits : BitVec 64}
    {bs : List UInt8} {ds : List LkDecl} {ptrs : List (BitVec 64)}
    {H0 : LkHeapMap} {F0 : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32]}
    (hDec : sfDecodeFilePure bs = some ds)
    (hPolAll : ∀ d ∈ ds, ∀ env1 lkenv1, SfDeclPolicyOn CanonAxOk env1 lkenv1 d)
    (hStDM : SpecMono S_stDest) (hOutM : SpecMono S_declOut)
    (hStep : ∀ (blk envRaw stRaw : BitVec 64),
      SfLoopStepSoundCastB CanonAxOk sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)]) S_declIn S_declOut
        rt 0#64 stRaw envRaw declsPtr (blk + 400#64))
    (hLive0 : SfDeclsLiveIn ptrs ds H0)
    (hArr0 : (LkLiveHeapInvCore rt H0 ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0) m0)
    (hPre : lkSfCheckFileModeVSpec ro c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
      S_stDest lkCpp0AccelHooksInitSpec
      (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec
        lkEnvDestroyExtSpec
        (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
          S_declIn))
      (rt, declsPtr, BitVec.ofNat 64 ds.length, mv, outHits, ()) m0 Q (fun _ _ _ _ => False)) :
    lkSfCheckFileModeVSpec ro c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
      lkCpp0AccelHooksInitSpec
      (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec
        lkEnvDestroyExtSpec
        (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
          S_declOut))
      (rt, declsPtr, BitVec.ofNat 64 ds.length, mv, outHits, ()) m0
      (fun (rc, ()) m' => Q (rc, ()) m' ∧ (rc = 0#32 → SfStreamSoundCastB8))
      (fun _ _ _ _ => False) :=
  lkSfCheckFileModeVSpec_core hStDM hOutM
    (fun blk _ _ _ hm4 h4 => lkSfCheckFileFromEmptySpec_castB_sound_bounded_ext hDec hPolAll
      hStDM hOutM (hStep blk) hLive0 hm4 h4) hArr0 hPre

/-- Unconditional Mode-V `lkSfCheckArenaNativeSpec` over `lkEnvDestroyExtSpec` +
`lkTcStateInitExtSpec` (`[P0-1, P0-2]`, ZERO legacy `LkTwoZoneInv`!). -/
abbrev lkSfModeVArenaSpec (ro : RoState) (S_stDest : Spec [i64] [])
    (S_declIn : Spec [i64, i64, i64, i64, i32, i64] [i32]) :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  lkSfCheckArenaNativeSpec lkRtInitSpec lkRtAddRegionSpec
    (lkSfRunArenaDecodedSpec c0MheapMallocSpec c0MheapFreeSpec
      (univDecodeFileSpec lkDecodeModel) (univDecodeModeVBlobSpec lkDecodeModel)
      (lkSfCheckFileModeVSpec ro c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
        lkCpp0AccelHooksInitSpec
        (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec
          lkEnvDestroyExtSpec
          (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
            S_declIn)))
      (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec
        lkEnvDestroyExtSpec
        (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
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

/-- On `mvPtr = 0#64`, the Mode-V branch of `lkSfModeVArenaSpec` is dead, yielding
`lkSfPlainArenaSpec` directly (`[P1-3]` `mvPtr = 0#64` fallback!). -/
private theorem lkSfModeVArenaSpec_to_plain_of_mvZero {ro : RoState}
    {S_stDest : Spec [i64] []} {S_declIn : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {slabPtr slabLen filePtr fileLen outHits : BitVec 64} {m : Mem 64} {Q : Post [i64]}
    (h : lkSfModeVArenaSpec ro S_stDest S_declIn
      (slabPtr, slabLen, filePtr, fileLen, 0#64, outHits, ()) m Q (fun _ _ _ _ => False)) :
    lkSfPlainArenaSpec S_stDest S_declIn
      (slabPtr, slabLen, filePtr, fileLen, 0#64, outHits, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [lkSfModeVArenaSpec, lkSfPlainArenaSpec, lkSfCheckArenaNativeSpec, lkCps] at h ⊢
  refine sfWriteOptU64_mono_m (fun m1 h1 => ?_) h
  by_cases hsp : slabPtr = 0#64 ∨ slabLen.ult 4096#64 = true
  · rw [ite_eq_left hsp] at h1 ⊢; exact h1
  rw [ite_eq_right hsp] at h1 ⊢
  refine lkRtInitSpec_mono_d2 _ _ _ _ _ _ h1 fun () _ h2 =>
    lkRtAddRegionSpec_mono_d2 _ _ _ _ _ _ h2 fun ⟨ok, ⟨⟩⟩ _ h3 => ?_
  dsimp only at h3 ⊢; by_cases hok : ok = 0#64; · rw [ite_eq_left hok] at h3 ⊢; exact h3
  rw [ite_eq_right hok] at h3 ⊢; unfold lkSfRunArenaDecodedSpec at h3 ⊢; dsimp only [lkCps] at h3 ⊢
  refine c0MheapMallocSpec_mono_d2 _ _ _ _ _ _ h3 fun ⟨ab, ⟨⟩⟩ _ h4 => ?_; dsimp only at h4 ⊢
  by_cases hab : ab = 0#64; · rw [ite_eq_left hab] at h4 ⊢; exact h4
  rw [ite_eq_right hab] at h4 ⊢
  rcases h4 with ⟨d0, d1, m0v, m1v, m2v, m3v, m4v, m5v, m6v, m7v, m8v, m9v, Rab, hm4, hk5⟩
  refine ⟨d0, d1, m0v, m1v, m2v, m3v, m4v, m5v, m6v, m7v, m8v, m9v, Rab, hm4, fun m5 hm5 =>
    univDecodeFileSpec_mono lkDecodeModel _ _ _ _ _ _ (hk5 m5 hm5) fun ⟨drc, ⟨⟩⟩ _ h6 => by
      dsimp only at h6 ⊢; by_cases hdrc : drc ≠ 0#32
      · rw [ite_eq_left hdrc] at h6 ⊢; exact h6
      · rw [ite_eq_right hdrc, ite_eq_right (by decide : ¬ ((0#64 : BitVec 64) ≠ 0#64))] at h6 ⊢
        exact h6⟩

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

private theorem lk_sf_check_arena_native_modeV_core
    {S_stDest : Spec [i64] []} (hStDM : SpecMono S_stDest) (hStDXf : S_stDest.XFree)
    (hStD : (semAt (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro) maxB).Has
      "lk_tc_state_destroy" S_stDest)
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hOutM : SpecMono S_declOut)
    (hDeclOut : (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclsHooks).Has
      "lk_sf_check_decl_hooks" S_declOut)
    {slabPtr slabLen filePtr mvPtr outHits : BitVec 64} {bs mvBs : List UInt8}
    {F_init : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i64]} {PRes : List LkDecl → Prop}
    (hMvNe : mvPtr ≠ 0#64) (hBsFit : bs.length < 2 ^ 64)
    (hMv8 : 8 ≤ mvBs.length) (hMvFit : mvBs.length < 2 ^ 64)
    (hMvTl : ∀ tl rest, univDecU64 mvBs = some (tl, rest) → 32 ≤ tl → tl ≤ 16777216 →
      tl ≤ mvBs.length)
    (hBufs0 : (bytes filePtr bs ⋆ bytes mvPtr mvBs ⋆ region slabPtr slabLen.toNat ⋆
      (if outHits = 0#64 then emp else fun m => ∃ old : BitVec 64, cell64 outHits old m) ⋆
      F_init) m0)
    (hMvSound : ∀ (ds : List LkDecl) (declsPtr mvA : BitVec 64) (ptrs : List (BitVec 64))
      (H6 : LkHeapMap) (F6 : Mem 64 → Prop) (mD : Mem 64) (Km : Post [i32]),
      sfDecodeFilePure bs = some ds → SfDeclsLiveIn ptrs ds H6 →
      (LkLiveHeapInvCore slabPtr H6 ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆ F6) mD →
      lkSfCheckFileModeVSpec ro c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
        lkCpp0AccelHooksInitSpec
        (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec
          lkEnvDestroyExtSpec
          (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
            S_declIn))
        (slabPtr, declsPtr, BitVec.ofNat 64 ds.length, mvA, outHits, ()) mD Km
        (fun _ _ _ _ => False) →
      lkSfCheckFileModeVSpec ro c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
        lkCpp0AccelHooksInitSpec
        (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec
          lkEnvDestroyExtSpec
          (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
            S_declOut))
        (slabPtr, declsPtr, BitVec.ofNat 64 ds.length, mvA, outHits, ()) mD
        (fun (rc, ()) m' => Km (rc, ()) m' ∧ (rc = 0#32 → PRes ds)) (fun _ _ _ _ => False))
    (hPre : lkSfModeVArenaSpec ro S_stDest S_declIn
      (slabPtr, slabLen, filePtr, BitVec.ofNat 64 bs.length, mvPtr, outHits, ()) m0 Q
      (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      lk_sf_check_arena_native.body
      (slabPtr, slabLen, filePtr, BitVec.ofNat 64 bs.length, mvPtr, outHits, ()) m0
      (fun (rc64, ()) m' => Q (rc64, ()) m' ∧
        (rc64 = 0#64 → (∃ ds, sfDecodeFilePure bs = some ds ∧ PRes ds) ∧
          ∃ mvM, univDecodeModeVBlobPure mvBs = some mvM))
      (fun _ _ _ _ => False) := by
  refine wpRoInd_sf3bAdCode_to_sfAdCodeSpec deps modeV ro ?_
  let S_file := lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec
    lkEnvDestroyExtSpec (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec
      lkTcStateInitExtSpec S_stDest S_declOut)
  let S_mv := lkSfCheckFileModeVSpec ro c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
    S_stDest lkCpp0AccelHooksInitSpec S_file
  have hFileOutM : SpecMono S_file := lkSfCheckFileFromEmptySpec_mono c0MheapMallocSpec_mono_d2
    c0MheapFreeSpec_mono_d2 sfEnvInitSpec_mono_d2 lkEnvDestroyExtSpec_mono
    (lkSfCheckDeclsHooksSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
      lkTcStateInitExtSpec_mono hStDM hOutM)
  have hMvOutM : SpecMono S_mv := lkSfCheckFileModeVSpec_mono ro lkTcStateInitExtSpec_mono hStDM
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
    have hStI := sfL2_has_tc_state_init_ext api (sfCanonΓ1b_of_L1 deps modeV ro hL1Le) hndRt
      hfl hsc (Nat.le_refl _)
    have hFile := sf3b_has_check_file_from_empty_gen deps api hL2Sub modeV ro hL1Le hndRt
      lkTcStateInitExtSpec_mono (fun _ _ _ _ _ h => h) hStI hStDM hStDXf hStD hOutM hDeclOut
      (rest := [lk_sf_check_decls_native, lk_sf_check_file_native, lk_sf_check_file_mode_v])
      (by decide)
    have hModeV := sf3b_has_check_file_mode_v_gen deps api hL2Sub modeV ro hL1Le hndRt
      lkTcStateInitExtSpec_mono (fun _ _ _ _ _ h => h) hStI hStDM hStDXf hStD hOutM hDeclOut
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
        (rc64 = 0#64 → (∃ ds, sfDecodeFilePure bs = some ds ∧ PRes ds) ∧
          ∃ mvM, univDecodeModeVBlobPure mvBs = some mvM))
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
      have hModeVOut := hMvSound ds decls (ab + 16#64) dPtrs H6 _ mD _ hPure hLive6
        (by fperm hm6) hMvD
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
include hOutM hDeclOut hMvNe hBsFit hMv8 hMvFit hMvTl hBufs0

/-- **Top-Level Zero-Bridge Mode-V Arena Driver WP (`[P0-1, P0-2, P1-3]`):**
executes `lk_sf_check_arena_native.body` directly in `sfCanonΓ` with `Ψ := sfAdCodeSpec Γplain Γ`,
`lkTcStateInitExtSpec`, and `lkEnvDestroyExtSpec`! -/
theorem lk_sf_check_arena_native_modeV_driver_wp
    (hStreamPol : ∀ ds, sfDecodeFilePure bs = some ds →
      SfStreamPolicyOn CanonAxOk {} Spec.VEnv.empty ds)
    (hStep : ∀ (blk envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundB CanonAxOk sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn S_declOut
        slabPtr 0#64 stRaw envRaw declsPtr (blk + 400#64))
    {S_stDest : Spec [i64] []} (hStDM : SpecMono S_stDest) (hStDXf : S_stDest.XFree)
    (hStD : (semAt (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro) maxB).Has
      "lk_tc_state_destroy" S_stDest)
    (hPre : lkSfModeVArenaSpec ro S_stDest S_declIn
      (slabPtr, slabLen, filePtr, BitVec.ofNat 64 bs.length, mvPtr, outHits, ()) m0 Q
      (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      lk_sf_check_arena_native.body
      (slabPtr, slabLen, filePtr, BitVec.ofNat 64 bs.length, mvPtr, outHits, ()) m0
      (fun (rc64, ()) m' => Q (rc64, ()) m' ∧
        (rc64 = 0#64 → SfBytesSoundB8 bs ∧ ∃ mvM, univDecodeModeVBlobPure mvBs = some mvM))
      (fun _ _ _ _ => False) :=
  lk_sf_check_arena_native_modeV_core deps api hL2Sub modeV ro hL1Le hndRt hfl hsc
    hStDM hStDXf hStD hOutM hDeclOut hMvNe hBsFit hMv8 hMvFit hMvTl hBufs0
    (fun ds declsPtr _ _ _ _ _ _ hPure hLive hArr hMv =>
      lkSfCheckFileModeVSpec_sound_bounded_ext hPure (hStreamPol ds hPure) hStDM hOutM
        (fun blk eR sR => hStep blk eR sR declsPtr) hLive hArr hMv) hPre

/-- Full-freeing `lkTcStateDestroyExtSpec` specialization of
`lk_sf_check_arena_native_modeV_driver_wp`! -/
theorem lk_sf_check_arena_native_modeV_driver_ext_wp
    (hStreamPol : ∀ ds, sfDecodeFilePure bs = some ds →
      SfStreamPolicyOn CanonAxOk {} Spec.VEnv.empty ds)
    (hStep : ∀ (blk envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundB CanonAxOk sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn S_declOut
        slabPtr 0#64 stRaw envRaw declsPtr (blk + 400#64))
    (hPre : lkSfModeVArenaSpec ro lkTcStateDestroyExtSpec S_declIn
      (slabPtr, slabLen, filePtr, BitVec.ofNat 64 bs.length, mvPtr, outHits, ()) m0 Q
      (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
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

/-- **`[P1-3]` Top-Level 19-Rule `CastB` Mode-V Arena Driver WP**:
consumes `SfLoopStepSoundCastB` directly in `sfCanonΓ` with `Ψ := sfAdCodeSpec Γplain Γ`,
`lkTcStateInitExtSpec`, and `lkEnvDestroyExtSpec`, delivering `SfBytesSoundCastB8 bs`! -/
theorem lk_sf_check_arena_native_modeV_driver_castB_wp
    (hStreamPol : sfDriverStreamPolicyOk CanonAxOk bs)
    (hStep : ∀ (blk envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundCastB CanonAxOk sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn S_declOut
        slabPtr 0#64 stRaw envRaw declsPtr (blk + 400#64))
    {S_stDest : Spec [i64] []} (hStDM : SpecMono S_stDest) (hStDXf : S_stDest.XFree)
    (hStD : (semAt (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro) maxB).Has
      "lk_tc_state_destroy" S_stDest)
    (hPre : lkSfModeVArenaSpec ro S_stDest S_declIn
      (slabPtr, slabLen, filePtr, BitVec.ofNat 64 bs.length, mvPtr, outHits, ()) m0 Q
      (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      lk_sf_check_arena_native.body
      (slabPtr, slabLen, filePtr, BitVec.ofNat 64 bs.length, mvPtr, outHits, ()) m0
      (fun (rc64, ()) m' => Q (rc64, ()) m' ∧
        (rc64 = 0#64 → SfBytesSoundCastB8 bs ∧ ∃ mvM, univDecodeModeVBlobPure mvBs = some mvM))
      (fun _ _ _ _ => False) :=
  lk_sf_check_arena_native_modeV_core deps api hL2Sub modeV ro hL1Le hndRt hfl hsc
    hStDM hStDXf hStD hOutM hDeclOut hMvNe hBsFit hMv8 hMvFit hMvTl hBufs0
    (fun ds declsPtr _ _ _ _ _ _ hPure hLive hArr hMv =>
      lkSfCheckFileModeVSpec_castB_sound_bounded_ext hPure (hStreamPol ds hPure) hStDM hOutM
        (fun blk eR sR => hStep blk eR sR declsPtr) hLive hArr hMv) hPre

/-- Full-freeing `lkTcStateDestroyExtSpec` specialization of
`lk_sf_check_arena_native_modeV_driver_castB_wp` (`[P0-1, P0-2, P1-3]`)! -/
theorem lk_sf_check_arena_native_modeV_driver_ext_castB_wp
    (hStreamPol : sfDriverStreamPolicyOk CanonAxOk bs)
    (hStep : ∀ (blk envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundCastB CanonAxOk sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn S_declOut
        slabPtr 0#64 stRaw envRaw declsPtr (blk + 400#64))
    (hPre : lkSfModeVArenaSpec ro lkTcStateDestroyExtSpec S_declIn
      (slabPtr, slabLen, filePtr, BitVec.ofNat 64 bs.length, mvPtr, outHits, ()) m0 Q
      (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      lk_sf_check_arena_native.body
      (slabPtr, slabLen, filePtr, BitVec.ofNat 64 bs.length, mvPtr, outHits, ()) m0
      (fun (rc64, ()) m' => Q (rc64, ()) m' ∧
        (rc64 = 0#64 → SfBytesSoundCastB8 bs ∧ ∃ mvM, univDecodeModeVBlobPure mvBs = some mvM))
      (fun _ _ _ _ => False) :=
  lk_sf_check_arena_native_modeV_driver_castB_wp deps api hL2Sub modeV ro hL1Le hndRt hfl hsc
    hOutM hDeclOut hMvNe hBsFit hMv8 hMvFit hMvTl hBufs0 hStreamPol hStep
    lkTcStateDestroyExtSpec_mono (fun _ _ _ _ _ h => h)
    (sfL2_has_tc_state_destroy_ext api (sfCanonΓ1b_of_L1 deps modeV ro hL1Le) hndRt
      hfl hsc (Nat.le_refl _)) hPre

end ModeVCommon

/-- **`[P1-3]` `lkSfArenaAbiModeV` `hbodySpec` Bridge (8-Bounded, with `mvPtr = 0` Fallback!):**
handles BOTH `mvPtr ≠ 0#64` (Mode-V) AND `mvPtr = 0#64` (Plain fallback) with ZERO `hMvNe`
precondition, directly in `sfCanonΓ` with `Ψ := sfAdCodeSpec Γplain Γ`! -/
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
    (hnwi : ArenaNoWrap inBufs)
    (hMv8 : (inBufs[1]!).1 ≠ 0#64 → 8 ≤ ins[1]!.length)
    (hMvTl : (inBufs[1]!).1 ≠ 0#64 →
      ∀ tl rest, univDecU64 ins[1]! = some (tl, rest) → 32 ≤ tl → tl ≤ 16777216 →
        tl ≤ ins[1]!.length)
    (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m0)
    (hStreamPol : ∀ ds, sfDecodeFilePure ins[0]! = some ds →
      SfStreamPolicyOn CanonAxOk {} Spec.VEnv.empty ds)
    (hStep : ∀ (slabPtr hooks envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundB CanonAxOk sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn S_declOut
        slabPtr 0#64 stRaw envRaw declsPtr hooks)
    (hPre : lkSfModeVArenaSpec ro S_stDest S_declIn
      (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV slabLen).args.toList) m0
      (fun _ m' => ∃ (hits : BitVec 64) (Rh : Mem 64 → Prop),
        (cell64 (scrBufs[1]!).1 hits ⋆ Rh) m') (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      lk_sf_check_arena_native.body
      (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV slabLen).args.toList) m0
      (fun rets m' =>
        ∃ outs : Array (List UInt8),
          ArenaReadsOuts m' scrBufs (lkSfArenaAbiModeV slabLen).outs outs ∧
          LkSingleFileNativePostStd3 (fun xs => (sfDecodeFilePure xs[0]!).getD []) ins
            ⟨rets.1, outs⟩ ∧
          (rets.1 = 0#64 → SfBytesSoundB8 ins[0]! ∧
            ((inBufs[1]!).1 ≠ 0#64 → ∃ mvM, univDecodeModeVBlobPure ins[1]! = some mvM)))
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
  have hMkPost : ∀ (rc64 : BitVec 64) (m' : Mem 64),
      (∃ hits Rh, (cell64 hitsPtr hits ⋆ Rh) m') →
      (rc64 = 0#64 → SfBytesSoundB8 ins[0]! ∧
        (mvPtr ≠ 0#64 → ∃ mvM, univDecodeModeVBlobPure ins[1]! = some mvM)) →
      ∃ outs : Array (List UInt8),
        ArenaReadsOuts m' [(slabPtr, List.replicate slabLen 0), (hitsPtr, List.replicate 8 0)]
          (lkSfArenaAbiModeV slabLen).outs outs ∧
        LkSingleFileNativePostStd3 (fun xs => (sfDecodeFilePure xs[0]!).getD []) ins
          ⟨rc64, outs⟩ ∧
        (rc64 = 0#64 → SfBytesSoundB8 ins[0]! ∧
          (([(filePtr, ins[0]!), (mvPtr, ins[1]!)][1]!).1 ≠ 0#64 →
            ∃ mvM, univDecodeModeVBlobPure ins[1]! = some mvM)) := by
    intro rc64 m' ⟨hits, Rh, hmHits⟩ hRes
    have hmHits' : (Eq ((Int.toBytes 8 hits.toInt).At hitsPtr) ⋆ Rh) m' := hmHits
    have hld : m'.loadBytes hitsPtr 8 = some (Int.toBytes 8 hits.toInt) := by
      have h0 := loadBytes_sep_At (a := hitsPtr) (bs := Int.toBytes 8 hits.toInt)
        (by rw [Int.toBytes_length]; decide) hmHits'
      rwa [Int.toBytes_length] at h0
    refine ⟨#[Int.toBytes 8 hits.toInt],
      ArenaReadsOuts.singleton (j := 1) (len := 8) (bs := Int.toBytes 8 hits.toInt)
        (by simpa using hld),
      lkSingleFileNativePostStd3_of_seq fun hrc0 => ?_, by simpa using hRes⟩
    obtain ⟨⟨ds, hPure, _, lkenv', env', _, _, _, _, hSeq', _⟩, _⟩ := hRes hrc0
    exact ⟨lkenv', env', by simpa [hPure] using hSeq'⟩
  by_cases hmv0 : mvPtr = 0#64
  · subst hmv0
    have hFileBuf0 : (bytes filePtr ins[0]! ⋆ region slabPtr (BitVec.ofNat 64 slabLen).toNat ⋆
        (if hitsPtr = 0#64 then emp else fun m => ∃ old : BitVec 64, cell64 hitsPtr old m) ⋆
        (bytes 0#64 ins[1]! ⋆
          if hitsPtr = 0#64 then cell64 hitsPtr 0#64 else emp)) m0 := by fperm hBufs0
    have hDrv := lk_sf_check_arena_native_plain_driver_wp deps api hL2Sub modeV ro hL1Le hndRt hfl
      hsc hStDM hStDXf hStD hOutM hDeclOut hBsFit hFileBuf0 hStreamPol
      (fun eR sR dp => hStep slabPtr 0#64 eR sR dp) (lkSfModeVArenaSpec_to_plain_of_mvZero hPre)
    exact wpRoInd_mono (fun ⟨rc64, ⟨⟩⟩ m' ⟨hH, hR⟩ =>
      hMkPost rc64 m' hH fun h0 => ⟨hR h0, fun hne => absurd rfl hne⟩)
      (fun _ _ _ _ h => h) _ m0 hDrv
  · have hDrv := lk_sf_check_arena_native_modeV_driver_wp deps api hL2Sub modeV ro hL1Le hndRt hfl
      hsc hOutM hDeclOut hmv0 hBsFit (hMv8 (by simpa using hmv0)) hMvFit
      (hMvTl (by simpa using hmv0)) hBufs0 hStreamPol (fun blk eR sR dp => hStep slabPtr
        (blk + 400#64) eR sR dp) hStDM hStDXf hStD hPre
    exact wpRoInd_mono (fun ⟨rc64, ⟨⟩⟩ m' ⟨hH, hR⟩ =>
      hMkPost rc64 m' hH fun h0 => let ⟨a, b⟩ := hR h0; ⟨a, fun _ => b⟩)
      (fun _ _ _ _ h => h) _ m0 hDrv

/-- **`[P1-3]` Master 19-Rule `CastB` `lkSfArenaAbiModeV` `hbodySpec` Bridge (ZERO Bridge!):**
handles BOTH `mvPtr ≠ 0#64` (Mode-V) AND `mvPtr = 0#64` (Plain fallback), AND BOTH policy-abiding &
policy-violating streams, delivering the EXACT `sfDriverNativePostCastB CanonAxOk` (definitionally
identical to `UnivSingleFileTopWp.sfUnivNativePostCastB CanonAxOk`) directly in `sfCanonΓ` with
`Ψ := sfAdCodeSpec Γplain Γ` (liftable into `sfCanonΓWithNb` via `wpRoInd_sfCanonΓ_to_withNb`)! -/
theorem lk_sf_check_arena_native_modeV_hbody_castB_bridge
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
    (hnwi : ArenaNoWrap inBufs)
    (hMv8 : (inBufs[1]!).1 ≠ 0#64 → 8 ≤ ins[1]!.length)
    (hMvTl : (inBufs[1]!).1 ≠ 0#64 →
      ∀ tl rest, univDecU64 ins[1]! = some (tl, rest) → 32 ≤ tl → tl ≤ 16777216 →
        tl ≤ ins[1]!.length)
    (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m0)
    (hStep : ∀ (slabPtr hooks envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundCastB CanonAxOk sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn S_declOut
        slabPtr 0#64 stRaw envRaw declsPtr hooks)
    (hPrePol : sfDriverStreamPolicyOk CanonAxOk ins[0]! →
      lkSfModeVArenaSpec ro S_stDest S_declIn
        (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV slabLen).args.toList) m0
        (fun _ m' => ∃ (hits : BitVec 64) (Rh : Mem 64 → Prop),
          (cell64 (scrBufs[1]!).1 hits ⋆ Rh) m') (fun _ _ _ _ => False))
    (hPreNoPol : ¬ sfDriverStreamPolicyOk CanonAxOk ins[0]! →
      lkSfModeVArenaSpec ro S_stDest S_declOut
        (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV slabLen).args.toList) m0
        (fun _ m' => ∃ (hits : BitVec 64) (Rh : Mem 64 → Prop),
          (cell64 (scrBufs[1]!).1 hits ⋆ Rh) m') (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      lk_sf_check_arena_native.body
      (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV slabLen).args.toList) m0
      (fun rets m' =>
        ∃ outs : NativeOutputs,
          ArenaReadsOuts m' scrBufs (lkSfArenaAbiModeV slabLen).outs outs ∧
          sfDriverNativePostCastB CanonAxOk ins ⟨rets.1, outs⟩)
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
  have hget0 : ins[0]? = some ins[0]! := by
    rw [Array.getElem?_eq_getElem (by omega), getElem!_pos ins 0 (by omega)]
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
  rw [hArgs] at hPrePol hPreNoPol ⊢
  have hMkOut : ∀ (m' : Mem 64), (∃ hits Rh, (cell64 hitsPtr hits ⋆ Rh) m') →
      ∃ outs : NativeOutputs,
        ArenaReadsOuts m' [(slabPtr, List.replicate slabLen 0), (hitsPtr, List.replicate 8 0)]
          (lkSfArenaAbiModeV slabLen).outs outs := by
    intro m' ⟨hits, Rh, hmHits⟩
    have hmHits' : (Eq ((Int.toBytes 8 hits.toInt).At hitsPtr) ⋆ Rh) m' := hmHits
    have hld : m'.loadBytes hitsPtr 8 = some (Int.toBytes 8 hits.toInt) := by
      have h0 := loadBytes_sep_At (a := hitsPtr) (bs := Int.toBytes 8 hits.toInt)
        (by rw [Int.toBytes_length]; decide) hmHits'
      rwa [Int.toBytes_length] at h0
    exact ⟨#[Int.toBytes 8 hits.toInt],
      ArenaReadsOuts.singleton (j := 1) (len := 8) (bs := Int.toBytes 8 hits.toInt)
        (by simpa using hld)⟩
  by_cases hPol : sfDriverStreamPolicyOk CanonAxOk ins[0]!
  · have hCell0 : Eq ((List.replicate 8 (0 : UInt8)).At hitsPtr) = cell64 hitsPtr 0#64 := by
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
    by_cases hmv0 : mvPtr = 0#64
    · subst hmv0
      have hFileBuf0 : (bytes filePtr ins[0]! ⋆ region slabPtr (BitVec.ofNat 64 slabLen).toNat ⋆
          (if hitsPtr = 0#64 then emp else fun m => ∃ old : BitVec 64, cell64 hitsPtr old m) ⋆
          (bytes 0#64 ins[1]! ⋆
            if hitsPtr = 0#64 then cell64 hitsPtr 0#64 else emp)) m0 := by fperm hBufs0
      have hDrv := lk_sf_check_arena_native_plain_driver_castB_wp deps api hL2Sub modeV ro hL1Le
        hndRt hfl hsc hStDM hStDXf hStD hOutM hDeclOut hBsFit hFileBuf0 hPol
        (fun eR sR dp => hStep slabPtr 0#64 eR sR dp)
        (lkSfModeVArenaSpec_to_plain_of_mvZero (hPrePol hPol))
      refine wpRoInd_mono ?_ (fun _ _ _ _ h => h) _ m0 hDrv
      rintro ⟨rc64, ⟨⟩⟩ m' ⟨hH, hRes⟩
      obtain ⟨outs, hRO⟩ := hMkOut m' hH
      refine ⟨outs, hRO, ?_⟩; unfold sfDriverNativePostCastB; rw [hget0]
      intro _ hrc0
      obtain ⟨ds, hPure, budSub', bud', oc', lkenv', env', h1, h2, h3, h4, h5⟩ := hRes hrc0
      exact ⟨ds, budSub', bud', oc', lkenv', env', hPure, h1, h2, h3, h4, h5⟩
    · have hDrv := lk_sf_check_arena_native_modeV_driver_castB_wp deps api hL2Sub modeV ro hL1Le
        hndRt hfl hsc hOutM hDeclOut hmv0 hBsFit (hMv8 (by simpa using hmv0)) hMvFit
        (hMvTl (by simpa using hmv0)) hBufs0 hPol (fun blk eR sR dp => hStep slabPtr (blk + 400#64)
          eR sR dp) hStDM hStDXf hStD (hPrePol hPol)
      refine wpRoInd_mono ?_ (fun _ _ _ _ h => h) _ m0 hDrv
      rintro ⟨rc64, ⟨⟩⟩ m' ⟨hH, hRes⟩
      obtain ⟨outs, hRO⟩ := hMkOut m' hH
      refine ⟨outs, hRO, ?_⟩; unfold sfDriverNativePostCastB; rw [hget0]
      intro _ hrc0
      obtain ⟨⟨ds, hPure, budSub', bud', oc', lkenv', env', h1, h2, h3, h4, h5⟩, _⟩ := hRes hrc0
      exact ⟨ds, budSub', bud', oc', lkenv', env', hPure, h1, h2, h3, h4, h5⟩
  · refine wpRoInd_sf3bAdCode_to_sfAdCodeSpec deps modeV ro ?_
    have hFileM := lkSfCheckFileFromEmptySpec_mono c0MheapMallocSpec_mono_d2
      c0MheapFreeSpec_mono_d2 sfEnvInitSpec_mono_d2 lkEnvDestroyExtSpec_mono
      (lkSfCheckDeclsHooksSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
        lkTcStateInitExtSpec_mono hStDM hOutM)
    have hMvM := lkSfCheckFileModeVSpec_mono ro lkTcStateInitExtSpec_mono hStDM hFileM
    have hStI := sfL2_has_tc_state_init_ext api (sfCanonΓ1b_of_L1 deps modeV ro hL1Le) hndRt
      hfl hsc (Nat.le_refl _)
    have hModeV := sf3b_has_check_file_mode_v_gen deps api hL2Sub modeV ro hL1Le hndRt
      lkTcStateInitExtSpec_mono (fun _ _ _ _ _ h => h) hStI hStDM hStDXf hStD hOutM hDeclOut
    have hRun := sfCanonΓ_has_run_arena_decoded_gen deps api hL2Sub modeV ro hL1Le hndRt
      lkTcStateInitExtSpec_mono (fun _ _ _ _ _ h => h) hStI hStDM hStDXf hStD hOutM hDeclOut
      hMvM hModeV
    have hWp := lk_sf_check_arena_native_wp ro _
      (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      lkRtInitSpec_mono_d2 lkRtAddRegionSpec_mono_d2
      (lkSfRunArenaDecodedSpec_mono_p hMvM hFileM) lkRtDestroySpec_mono_d2
      (sfCanonΓ_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_rt_init ro hndRt)
        (by decide) (by decide) (by decide) (by decide))
      (sfCanonΓ_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_rt_add_region ro hndRt)
        (by decide) (by decide) (by decide) (by decide))
      hRun
      (sfCanonΓ_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_rt_destroy ro hndRt)
        (by decide) (by decide) (by decide) (by decide)) _ m0 _ _ (hPreNoPol hPol)
    refine wpRoInd_mono ?_ (fun _ _ _ _ h => h) _ m0 hWp
    rintro ⟨rc64, ⟨⟩⟩ m' hH
    obtain ⟨outs, hRO⟩ := hMkOut m' hH
    refine ⟨outs, hRO, ?_⟩; unfold sfDriverNativePostCastB; rw [hget0]
    exact fun hp _ => absurd hp hPol

end ModeVDrivers

/-- **`[P1-1]` Lift ANY Pass-2 `sfCanonΓ ... true ro` derivation into `sfCanonΓWithNb`:**
lifts `Func.wpRoInd` from `sfCanonΓ ... true ro` (with `sfAdCodeSpec Γplain Γ`) into
`sfCanonΓWithNb ... bins ro` (with `sfAdCodeSpec Γplain ΓWithNb`, where Pass-2 `L1b` dispatches
BOTH `lk_sf_mode_v_cb` AND `lk_sf_native_bin_cb`)! -/
theorem wpRoInd_sfCanonΓ_to_withNb {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) (ro : RoState)
    (bins : List VerifiedNativeBin) {as rs : List Ty}
    {e : Func as rs} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 true) ro) e xs m Q X) :
    Func.wpRoInd ro (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins) ro) e xs m Q X := by
  have hle := sfCanonΓ_le_withNb deps bins ro
  refine wpRoInd_conseq (RoState.CodeExtends.refl ro) hle (fun _ _ _ _ _ _ _ hc => ?_)
    (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m h
  rcases hc with ⟨cb, hcb, ha, hb, hca, hG⟩ | ⟨ha, hb, hca, hG⟩ | ⟨ha, hb, hca, hG⟩ | hMv
  · exact Or.inl ⟨cb, hcb, ha, hb, hca, hle _ _ _ _ _ _ _ hG⟩
  · exact Or.inr (Or.inl ⟨ha, hb, hca, hle _ _ _ _ _ _ _ hG⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨ha, hb, hca, hle _ _ _ _ _ _ _ hG⟩))
  · exact Or.inr (Or.inr (Or.inr hMv))

/-! ## 4. `[P1-2]` Direct Mode-V Driver Concrete Finite-`Mem 64` Non-Vacuity Witnesses -/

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

/-- Concrete `lkSfModeVArenaSpec ro lkTcStateDestroyExtSpec (fun _ _ _ _ => False)` precondition
witness on `nvModeVArenaMem nvEmptyLksfBytes nvValidLkmvBlob` (discharging `lkTcStateInitExtSpec`,
`lkEnvDestroyExtSpec`, and `lkTcStateDestroyExtSpec` directly!). -/
theorem nv_modeV_arena_ext_pre (ro : RoState) {pCb pExec : BitVec 64}
    (hCb : ro.codeAddr "lk_sf_mode_v_cb" = some pCb)
    (hEx : ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec) :
    lkSfModeVArenaSpec ro lkTcStateDestroyExtSpec (fun _ _ _ _ => False)
      (0x100000#64, BitVec.ofNat 64 sfSlabLen, 0x140008#64,
        BitVec.ofNat 64 nvEmptyLksfBytes.length, 0x14001C#64, 0x140000#64, ())
      (nvModeVArenaMem nvEmptyLksfBytes nvValidLkmvBlob)
      (fun _ m' => ∃ Rh, (cell64 0x140000#64 0#64 ⋆ Rh) m') (fun _ _ _ _ => False) := by
  let slabPtr : BitVec 64 := 0x100000#64; let hitsPtr : BitVec 64 := 0x140000#64
  let filePtr : BitVec 64 := 0x140008#64; let mvPtr : BitVec 64 := 0x14001C#64
  let m0 := nvModeVArenaMem nvEmptyLksfBytes nvValidLkmvBlob
  have hm0 : (region slabPtr sfSlabLen ⋆ cell64 hitsPtr 0#64 ⋆
      bytes filePtr nvEmptyLksfBytes ⋆ bytes mvPtr nvValidLkmvBlob) m0 := by
    have h := nvModeVArenaMem_split (bs := nvEmptyLksfBytes) (mvBs := nvValidLkmvBlob) (by decide)
    rwa [show (0x140008#64 : BitVec 64) + BitVec.ofNat 64 nvEmptyLksfBytes.length = mvPtr by
      decide] at h
  dsimp only [lkSfModeVArenaSpec, lkSfCheckArenaNativeSpec, sfWriteOptU64, lkCps]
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
    exact ⟨by rw [hSubLen] at hm2; fperm hm2, fun m' hm' => ⟨_, (by
      dsimp only [Rbufs] at hm'
      fperm hm' : (cell64 hitsPtr 0#64 ⋆ (MultiHeapInv slabPtr [] AllocMap.empty ⋆
        lkRtMetaMem slabPtr rm0 ⋆ region (slabPtr + 1600#64) (sfSlabLen - 1600) ⋆
        bytes filePtr nvEmptyLksfBytes ⋆ bytes mvPtr nvValidLkmvBlob)) m')⟩⟩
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
      exact ⟨by simp only [List.nil_append] at hm3; fperm hm3, fun m' hm' => ⟨_, (by
        dsimp only [Rbufs] at hm'
        fperm hm' : (cell64 hitsPtr 0#64 ⋆ (MultiHeapInv slabPtr _
          AllocMap.empty ⋆ lkRtMetaMem slabPtr rm0 ⋆ bytes filePtr nvEmptyLksfBytes ⋆
          bytes mvPtr nvValidLkmvBlob)) m')⟩⟩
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
      have hFreeAb : ∀ (stX : DecodeSt) (rtsX : Bag) (mX : Mem 64),
          lkDecodeModel.rawLive stX ab 88 abCap →
          (lkDecodeModel.inv slabPtr stX rtsX ⋆ cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆ zeroMv ⋆
           lkDecodeModel.rawSlack ab 88 abCap ⋆ Rbufs) mX →
          lkCps c0MheapFreeSpec (slabPtr, ab, ()) (fun () mF =>
            ∃ leaked Rl, (cell64 (slabPtr + 1576#64) leaked ⋆ Rl) mF ∧
              lkCps lkRtDestroySpec (slabPtr, ()) (fun () mG =>
                ∃ Rh, (cell64 hitsPtr 0#64 ⋆ Rh) mG) mF) mX := by
        intro stX rtsX mX habX hmX
        have hreg := sep_mono (P' := region ab 88) (fun _ h => lkSfArenaBuf_to_region88 h)
          (by fperm hmX : ((cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆ zeroMv) ⋆
            (lkDecodeModel.inv slabPtr stX rtsX ⋆ lkDecodeModel.rawSlack ab 88 abCap ⋆ Rbufs)) mX)
        exact lkDecodeInv_mheap_free ⟨stX, rtsX, 88, abCap, Rbufs, habX, by fperm hreg,
          fun stF mF _ hmF => lkDecodeInv_rt_destroy_keep_m (st := stF) (roots := rtsX)
            (R := bytes filePtr nvEmptyLksfBytes ⋆ bytes mvPtr nvValidLkmvBlob)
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
        exact hFreeAb stE (bagAdd exE bagEmpty) m5 (hpE.2 ab 88 abCap habLive0) (by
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
              exact hFreeAb stE _ mF (hpE.2 ab 88 abCap hab5) (by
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
          have hAfterMv : ∀ (stM : DecodeSt) (exM : Bag) (mM : Mem 64),
              lkDecodeModel.PreservesRoots st6 stM rts6 →
              (lkDecodeModel.inv slabPtr stM (bagAdd exM rts6) ⋆ R_mv6) mM →
              lkCps (univFreeModeVSpecSpec lkDecodeModel) (slabPtr, ab + 16#64, ()) (fun () mF =>
                ∃ d5 n5 Rd5, (cell64 ab d5 ⋆ cell64 (ab + 8#64) n5 ⋆ Rd5) mF ∧
                  lkCps (univFreeObjArraySpec lkDecodeModel) (slabPtr, d5, n5, ()) (fun () mG =>
                    lkCps c0MheapFreeSpec (slabPtr, ab, ()) (fun () mH =>
                      ∃ leaked Rl, (cell64 (slabPtr + 1576#64) leaked ⋆ Rl) mH ∧
                        lkCps lkRtDestroySpec (slabPtr, ()) (fun () mI =>
                          ∃ Rh, (cell64 hitsPtr 0#64 ⋆ Rh) mI) mH) mG) mF) mM := by
            intro stM exM mM hpM hmM; dsimp only [lkCps, univFreeModeVSpecSpec]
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
                exact hFreeAb stD _ mE (hpD.2 ab 88 abCap hPinsNeAb (hpM.2 ab 88 abCap hab6)) (by
                  dsimp only [Rbufs, zeroMv]; unfold FullWpDecode.sfModeVSpecMem at hmE
                  unfold lkSfModeVSpecMem; fperm hmE)⟩
          dsimp only [lkSfCheckFileModeVSpec, lkCps]
          rw [ite_eq_right (not_or.mpr ⟨by decide, habOffNe 16 (by decide) (by decide)⟩)]
          refine ⟨1#32, _, by unfold FullWpDecode.sfModeVSpecMem at hm6; fperm hm6, ?_⟩
          rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32)]
          refine lkDecodeInv_mheap_malloc ⟨by decide, st6, rts6, R_mv6, by fperm hm6,
            fun stO mO hpO hmO => by
              dsimp only; rw [ite_eq_left rfl]
              exact hAfterMv stO bagEmpty mO hpO (by rw [bagAdd_empty_left]; exact hmO),
            fun blk st7 tokB m7 hblkNe hp7 hBlkLive hBlkFresh hm7 => ?_⟩
          dsimp only; rw [ite_eq_right hblkNe]
          rw [show (448#64 : BitVec 64).toNat = 448 from rfl] at hBlkLive hm7
          have hm7sp : (lkDecodeModel.inv slabPtr st7 rts6 ⋆ region blk 216 ⋆
              (region (blk + 216#64) 184 ⋆ region (blk + 400#64) 48 ⋆
               lkDecodeModel.rawSlack blk 448 tokB ⋆ R_mv6)) m7 := by
            have s1 := sf_region_split (a := blk) (n₁ := 216) (n₂ := 232) (by decide) (by fperm hm7)
            have s2 := sf_region_split (a := blk + 216#64) (n₁ := 184) (n₂ := 48) (by decide)
              (by fperm s1)
            simp only [BitVec.add_assoc] at s2; fperm s2
          refine lkTcStateInitExt_decode_witness (st0 := st7) (roots := rts6)
            (F := region (blk + 216#64) 184 ⋆ region (blk + 400#64) 48 ⋆
              lkDecodeModel.rawSlack blk 448 tokB ⋆ R_mv6) (Or.inl rfl) hm7sp
            (fun stO exO m8 hpO hm8 => by
              dsimp only; rw [ite_eq_left rfl]
              have h448 : (lkDecodeModel.inv slabPtr stO (bagAdd exO rts6) ⋆ region blk 448 ⋆
                  lkDecodeModel.rawSlack blk 448 tokB ⋆ R_mv6) m8 := by
                have h400 := sf_region_merge (a := blk) (n₁ := 216) (n₂ := 184) (by decide)
                  (by fperm hm8)
                fperm (sf_region_merge (a := blk) (n₁ := 400) (n₂ := 48) (by decide)
                  (by fperm h400))
              exact lkDecodeInv_mheap_free ⟨stO, bagAdd exO rts6, 448, tokB, R_mv6,
                hpO.2 blk 448 tokB hBlkLive, h448, fun stF mF hpF hmF =>
                  hAfterMv stF exO mF (lkDecode_preservesRoots_malloc_free_e hp7 hBlkFresh hpO
                    (hpF.mono fun _ hq => bagAdd_pos_right hq)) hmF⟩)
            (fun nm st8 ver m8 hp8 hm8 => by
              dsimp only; rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32)]
              obtain ⟨c0, c1, c2, c3, t0, t1, t2, t3, t4, t5, t6,
                u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, hm8Mid⟩ :=
                region184_to_modeVBlkMid_m (blk := blk) (m := m8) (by fperm hm8)
              refine ⟨rsl, ev, roH, pm, cw, cs, pins, np, 1#32, 0#32, pCb, pExec,
                c0, c1, c2, c3, t0, t1, t2, t3, t4, t5, t6,
                u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, _, hCb, hEx,
                by dsimp only [R_mv6, rBufTail] at hm8Mid
                   unfold FullWpDecode.sfModeVSpecMem at hm8Mid
                   unfold lkSfModeVSpecMem; fperm hm8Mid, fun m9 hm9 => ?_⟩
              refine ⟨_, by fperm hm9, fun m10 hm10 => ?_⟩
              refine lkSfCheckFileEmptyExt_decode_witness (by decide)
                (st0 := st8) (roots := bagAdd (bagSingle nm) rts6)
                (by fperm hm10) fun rc st9 ex9 m11 hp9 hm11 => ?_
              rw [ite_eq_right (by decide : ¬ hitsPtr = 0#64)]
              let tcZ := lkTcStateMem blk slabPtr 0#64 0#64 nm 0#64 0#64 0#64 0#64 0#64 0#64 0#64
                0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
                (lkTcEnvVerTag 0#64 ver)
              let rts9 := bagAdd ex9 (bagAdd (bagSingle nm) rts6)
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
              have hm11' : (cell64 (blk + 424#64) 0#64 ⋆ cell64 hitsPtr 0#64 ⋆
                  (lkDecodeModel.inv slabPtr st9 rts9 ⋆ tcZ ⋆ Rrest13)) m11 := by
                unfold lkAccelHooksMem at hm11; dsimp only [tcZ, rts9, Rrest13]
                rw [← show (blk + 400#64) + 24#64 = blk + 424#64 by rw [BitVec.add_assoc]; rfl]
                fperm hm11
              refine ⟨0#64, 0#64, _, hm11', fun m12 hm12 => ?_⟩
              have hm12Ng : (lkDecodeModel.inv slabPtr st9
                  (bagAdd (bagSingle nm) (bagAdd ex9 rts6)) ⋆ tcZ ⋆
                  (cell64 (blk + 424#64) 0#64 ⋆ cell64 hitsPtr 0#64 ⋆ Rrest13)) m12 := by
                rw [show rts9 = bagAdd (bagSingle nm) (bagAdd ex9 rts6) by
                  funext q; dsimp only [rts9, bagAdd]; omega] at hm12; fperm hm12
              refine lkTcStateDestroyExt_decode_emptyCaches (st0 := st9)
                (roots := bagAdd ex9 rts6) hm12Ng fun st10 ex10 m13 hp10 hm13 => ?_
              have hm13Reg : (lkDecodeModel.inv slabPtr st10 (bagAdd ex10 (bagAdd ex9 rts6)) ⋆
                  region blk 448 ⋆ lkDecodeModel.rawSlack blk 448 tokB ⋆ R_mv6) m13 := by
                dsimp only [Rrest13] at hm13
                have h184 := lkSfModeVBlockMid_to_region184 (blk := blk) (m := m13) (by fperm hm13)
                have h48 := lkAccelHooksMem_to_region48 (p := blk + 400#64) (m := m13) (by
                  unfold lkAccelHooksMem
                  rw [show (blk + 400#64) + 24#64 = blk + 424#64 by rw [BitVec.add_assoc]; rfl]
                  fperm h184)
                have h448m := sf_region_merge (a := blk) (n₁ := 400) (n₂ := 48) (by decide)
                  (by fperm (sf_region_merge (a := blk) (n₁ := 216) (n₂ := 184) (by decide)
                    (by fperm h48)))
                dsimp only [R_mv6, rBufTail]; unfold FullWpDecode.sfModeVSpecMem
                unfold lkSfModeVSpecMem at h448m; fperm h448m
              exact lkDecodeInv_mheap_free ⟨st10, bagAdd ex10 (bagAdd ex9 rts6), 448, tokB, R_mv6,
                hp10.2 blk 448 tokB (hp9.2 blk 448 tokB (hp8.2 blk 448 tokB hBlkLive)), hm13Reg,
                fun stF mF hpF hmF => by
                  have hpS := lkDecode_preservesRoots_malloc_free_e hp7 hBlkFresh
                    (hp8.trans ((hp9.mono fun _ hq => bagAdd_pos_right hq).trans
                      (hp10.mono fun _ hq => bagAdd_pos_right hq)))
                    (hpF.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))
                  rw [show bagAdd ex10 (bagAdd ex9 rts6) = bagAdd (bagAdd ex10 ex9) rts6 by
                    funext q; dsimp only [bagAdd]; omega] at hmF
                  exact hAfterMv stF (bagAdd ex10 ex9) mF hpS hmF⟩)

/-- **`[P1-2]` Direct Mode-V Driver Concrete Finite-`Mem 64` Non-Vacuity Witness:**
DIRECTLY instantiates **`lk_sf_check_arena_native_modeV_driver_ext_wp`** on
`nvModeVArenaMem nvEmptyLksfBytes nvValidLkmvBlob`! -/
theorem nv_modeV_driver_ext_direct_concrete_mem {L1Mod L2PlainMod L2Mod : Module}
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
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      lk_sf_check_arena_native.body
      (0x100000#64, BitVec.ofNat 64 sfSlabLen, 0x140008#64,
        BitVec.ofNat 64 nvEmptyLksfBytes.length, 0x14001C#64, 0x140000#64, ()) m0
      (fun (rc64, ()) m' =>
        (∃ Rh, (cell64 0x140000#64 0#64 ⋆ Rh) m') ∧
        (rc64 = 0#64 → SfBytesSoundB8 nvEmptyLksfBytes ∧
          ∃ mvM, univDecodeModeVBlobPure nvValidLkmvBlob = some mvM))
      (fun _ _ _ _ => False) := by
  have hm0 : (region 0x100000#64 sfSlabLen ⋆ cell64 0x140000#64 0#64 ⋆
      bytes 0x140008#64 nvEmptyLksfBytes ⋆ bytes 0x14001C#64 nvValidLkmvBlob)
      (nvModeVArenaMem nvEmptyLksfBytes nvValidLkmvBlob) := by
    have h := nvModeVArenaMem_split (bs := nvEmptyLksfBytes) (mvBs := nvValidLkmvBlob) (by decide)
    rwa [show (0x140008#64 : BitVec 64) + BitVec.ofNat 64 nvEmptyLksfBytes.length = 0x14001C#64 by
      decide] at h
  have hBufs0 : (bytes 0x140008#64 nvEmptyLksfBytes ⋆ bytes 0x14001C#64 nvValidLkmvBlob ⋆
      region 0x100000#64 (BitVec.ofNat 64 sfSlabLen).toNat ⋆
      (if (0x140000#64 : BitVec 64) = 0#64 then emp
       else fun m => ∃ old : BitVec 64, cell64 0x140000#64 old m) ⋆ emp)
      (nvModeVArenaMem nvEmptyLksfBytes nvValidLkmvBlob) := by
    rw [show (BitVec.ofNat 64 sfSlabLen).toNat = sfSlabLen by decide,
      ite_eq_right (by decide), sep_emp]
    have t := sep_mono (P := cell64 0x140000#64 0#64)
      (P' := fun m => ∃ old : BitVec 64, cell64 0x140000#64 old m) (fun _ hc => ⟨0#64, hc⟩)
      (by fperm hm0 : (cell64 0x140000#64 0#64 ⋆ (bytes 0x140008#64 nvEmptyLksfBytes ⋆
        bytes 0x14001C#64 nvValidLkmvBlob ⋆ region 0x100000#64 sfSlabLen))
        (nvModeVArenaMem nvEmptyLksfBytes nvValidLkmvBlob))
    fperm t
  have hMvTl0 : ∀ tl rest, univDecU64 nvValidLkmvBlob = some (tl, rest) →
      32 ≤ tl → tl ≤ 16777216 → tl ≤ nvValidLkmvBlob.length := by
    intro tl rest h; simp only [nvValidLkmvBlob, univDecU64] at h
    rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, _⟩; decide
  refine ⟨hm0, lk_sf_check_arena_native_modeV_driver_ext_wp
    (CanonAxOk := fun _ => True) deps api hL2Sub modeV ro hL1Le hndRt hfl hsc
    (S_declIn := fun _ _ _ _ => False) (S_declOut := fun _ _ _ _ => False)
    (fun _ _ _ _ _ _ h _ => False.elim h) (fun _ _ _ _ h => False.elim h)
    (by decide) (by decide) (by decide) (by decide) hMvTl0 (F_init := emp) hBufs0
    (fun ds hd => by rw [nvEmptyLksfBytes_decode] at hd; cases hd; exact trivial)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h)
    (nv_modeV_arena_ext_pre ro hCb hEx)⟩

/-- **`[P1-2, P1-3]` Direct 19-Rule `CastB` Mode-V Driver Concrete Finite-`Mem 64` Witness:**
DIRECTLY instantiates **`lk_sf_check_arena_native_modeV_driver_ext_castB_wp`** on
`nvModeVArenaMem nvEmptyLksfBytes nvValidLkmvBlob`! -/
theorem nv_modeV_driver_ext_castB_direct_concrete_mem {L1Mod L2PlainMod L2Mod : Module}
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
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      lk_sf_check_arena_native.body
      (0x100000#64, BitVec.ofNat 64 sfSlabLen, 0x140008#64,
        BitVec.ofNat 64 nvEmptyLksfBytes.length, 0x14001C#64, 0x140000#64, ()) m0
      (fun (rc64, ()) m' =>
        (∃ Rh, (cell64 0x140000#64 0#64 ⋆ Rh) m') ∧
        (rc64 = 0#64 → SfBytesSoundCastB8 nvEmptyLksfBytes ∧
          ∃ mvM, univDecodeModeVBlobPure nvValidLkmvBlob = some mvM))
      (fun _ _ _ _ => False) := by
  have hm0 : (region 0x100000#64 sfSlabLen ⋆ cell64 0x140000#64 0#64 ⋆
      bytes 0x140008#64 nvEmptyLksfBytes ⋆ bytes 0x14001C#64 nvValidLkmvBlob)
      (nvModeVArenaMem nvEmptyLksfBytes nvValidLkmvBlob) := by
    have h := nvModeVArenaMem_split (bs := nvEmptyLksfBytes) (mvBs := nvValidLkmvBlob) (by decide)
    rwa [show (0x140008#64 : BitVec 64) + BitVec.ofNat 64 nvEmptyLksfBytes.length = 0x14001C#64 by
      decide] at h
  have hBufs0 : (bytes 0x140008#64 nvEmptyLksfBytes ⋆ bytes 0x14001C#64 nvValidLkmvBlob ⋆
      region 0x100000#64 (BitVec.ofNat 64 sfSlabLen).toNat ⋆
      (if (0x140000#64 : BitVec 64) = 0#64 then emp
       else fun m => ∃ old : BitVec 64, cell64 0x140000#64 old m) ⋆ emp)
      (nvModeVArenaMem nvEmptyLksfBytes nvValidLkmvBlob) := by
    rw [show (BitVec.ofNat 64 sfSlabLen).toNat = sfSlabLen by decide,
      ite_eq_right (by decide), sep_emp]
    have t := sep_mono (P := cell64 0x140000#64 0#64)
      (P' := fun m => ∃ old : BitVec 64, cell64 0x140000#64 old m) (fun _ hc => ⟨0#64, hc⟩)
      (by fperm hm0 : (cell64 0x140000#64 0#64 ⋆ (bytes 0x140008#64 nvEmptyLksfBytes ⋆
        bytes 0x14001C#64 nvValidLkmvBlob ⋆ region 0x100000#64 sfSlabLen))
        (nvModeVArenaMem nvEmptyLksfBytes nvValidLkmvBlob))
    fperm t
  have hMvTl0 : ∀ tl rest, univDecU64 nvValidLkmvBlob = some (tl, rest) →
      32 ≤ tl → tl ≤ 16777216 → tl ≤ nvValidLkmvBlob.length := by
    intro tl rest h; simp only [nvValidLkmvBlob, univDecU64] at h
    rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, _⟩; decide
  refine ⟨hm0, lk_sf_check_arena_native_modeV_driver_ext_castB_wp
    (CanonAxOk := fun _ => True) deps api hL2Sub modeV ro hL1Le hndRt hfl hsc
    (S_declIn := fun _ _ _ _ => False) (S_declOut := fun _ _ _ _ => False)
    (fun _ _ _ _ _ _ h _ => False.elim h) (fun _ _ _ _ h => False.elim h)
    (by decide) (by decide) (by decide) (by decide) hMvTl0 (F_init := emp) hBufs0
    (fun ds hd d hmem => by rw [nvEmptyLksfBytes_decode] at hd; cases hd; cases hmem)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h)
    (nv_modeV_arena_ext_pre ro hCb hEx)⟩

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
#assert_std3 sfNativeBinPlainΓ_has_native_bin_cb
#assert_std3 lkSfModeVBlockMid_to_region184
#assert_std3 lkAccelHooksMem_to_region48
#assert_std3 lkSfCheckFileModeVSpec_sound_bounded_ext
#assert_std3 lkSfCheckFileModeVSpec_castB_sound_bounded_ext
#assert_std3 lkSfModeVArenaSpec
#assert_std3 lk_sf_check_arena_native_modeV_driver_wp
#assert_std3 lk_sf_check_arena_native_modeV_driver_ext_wp
#assert_std3 lk_sf_check_arena_native_modeV_driver_castB_wp
#assert_std3 lk_sf_check_arena_native_modeV_driver_ext_castB_wp
#assert_std3 wpRoInd_sfCanonΓ_to_withNb
#assert_std3 lk_sf_check_arena_native_modeV_hbody_bridge
#assert_std3 lk_sf_check_arena_native_modeV_hbody_castB_bridge
#assert_std3 nv_modeV_arena_ext_pre
#assert_std3 nv_modeV_driver_ext_direct_concrete_mem
#assert_std3 nv_modeV_driver_ext_castB_direct_concrete_mem

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpModeV
