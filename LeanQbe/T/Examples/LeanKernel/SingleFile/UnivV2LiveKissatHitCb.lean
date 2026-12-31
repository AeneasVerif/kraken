/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatSoundCb
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverCbNb5
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpBadHdr
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpModeV
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundScc
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverCbL1
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugOps
import LeanQbe.T.Examples.LeanKernel.Core.FullCert
import LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpCert
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Live Kissat HIT+MISS Callback Soundness on `sfCanonΓ2Plain`
(`SingleFile/UnivV2LiveKissatHitCb`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option framecalc.check true`, `set_option autoImplicit false`, `XPost := False`,
`<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`,
**ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

Eliminates ALL `25` `.Has` base-env hypotheses AND `hΓ₀` from `lkSfV2AccelCb_kissat_live_sound`
by wiring `sfCanonΓ2Plain_has_kissatCb_all25` + `sfCanonΓL1_has_verify_env_pinned` +
`v2Drv_nb5CheckProof_mr128` (Pass-1 Plain TC directly over `sfCanonΓ1bPlain lkSfRtLiveMod ro`,
ZERO `hΓ₀`!) directly into real compiled 3-tier `lk_sf_v2_accel_cb` live HIT+MISS+OOM soundness:
1. **`v2KissatHit_canonΓ2Plain_has_std3_and_pin`**: lifts `lkSfCheckExprStd3Mr128Spec` and
   `lkSfVerifyEnvPinnedRealSpec` directly onto `sfCanonΓ2Plain`.
2. **`v2KissatHit_nb5Cb_live_sound`**: ZERO-`hΓ₀` Tier-2 `lk_sf_v2_native_bin5_cb` live soundness
   returning `V2KissatLiveNb5Hit` on every hit (`res ≠ 0#64`), invoking real `bv_solve_bytes_buf`
   via `lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]`.
3. **`v2KissatHit_accelCb_live_sound`**: ZERO-`hΓ₀`, ZERO-25-`.Has`, ZERO-`hJitExec`,
   ZERO-global-pin 3-tier `sfV2AccelCbEnv ro Ψ (sfCanonΓ2Plain ...) "lk_sf_v2_accel_cb"` live
   HIT+MISS+OOM soundness!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatHitCb

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open Runtime.Spec Runtime.RbMap Runtime.ProofsTwoZoneExt
open Core.Spec Core.ExprMap Core.Abstract Core.FullCert Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.Std3CleanCacheC0 Env.Std3CleanCacheWp
open Env.WhnfCore Env.C0pp1Prelude Env.Quot
open TypeChecker.LocalCtx TypeChecker.Spec TypeChecker.Proofs
open TypeChecker.LocalCtxProofs (lkNameGenMem)
open TypeChecker.EngineProofs (lkTcInitSpec)
open TypeChecker.EngineWpState
  hiding lkFieldGetSpec_mono lkListHeadSpec_mono lkIncSpec_mono
open Accel.Qbe3WpKernelSound
open Accel.Hook.Spec Accel.Hook.Codec Accel.Hook.EnvPinned Accel.Hook.ProofGate
open Accel.Hook.ProofGateSpec Accel.Hook.DispatchWp Accel.Hook.Cert Accel.Hook.DispatchWpCert
open Decode Kernel KernelV2 Wp Wp2 WpDecode FullWpCanon FullWpEmbed FullWpL1Env FullWpL1Check
  FullWpL2Api FullWpBadHdr
open NativeBinCb NativeBinWpCore NativeBinWp NativeBinMulti
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeHelpersWp8
open UnivDecodeBridgeWpBase (lkDecodeModel)
open UnivArenaDriverWpBase
open UnivArenaDriverWpModeV (lkSfVerifyEnvPinnedRealSpec sfCanonΓL1_has_verify_env_pinned
  sfCanonΓL1_has_env_clean_valid_full sfCanonΓL1_has_sf_env_find_local)
open UnivArenaTotalSafetyWpLoop (SfModeVRootsIn sfModeVRootsBag modeVBlobDen_preserve_of_den)
open UnivModeVTotalSafeGates (lkSfNbStrEqSliceRealSpec)
open UnivTcCicEnvWpInv (SfTcCaches)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec)
open UnivTcCicEnvWpCtors
  (lkLitMkExtSpec lkExprMkLitExtSpec lkExprMkAppExtSpec lkExprMkConstExtSpec)
open UnivTcCicUnifiedWpBase (rcUnit lkEnvLiveMemVerCov lkEnvLiveMemVerCov_mono_on sfTcCachesMapRc)
open UnivTcCicUnifiedWpExprEq (lkExprEqualHeapSpec)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull heapReach_mono_root)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open UnivTcTotalTermBase (SfMemSafeCachesWf sfMemSafeCachesWf_extFramed sfMemSafeCachesWf_mono_on)
open UnivMpzBoundLeBase UnivMpzBoundLeReach
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivTcBudgetStepSoundScc (sfBudSccCovers_b sfCheckDisj5)
open UnivLeafQuotSafeBase (sfCanonΓL1_has_env_is_entry_clean_q)
open UnivLeafQuotSafeWitness (lkSfRtLiveMod_fns_nodup)
open UnivV2SimpleIndSafeSpecs (v2TcClearCachesSpec)
open UnivV2AccelTcSafeBase (lkSfV2AccelCtxMem)
open UnivV2AccelTcSafeTopBridgeBase (lkTcDestroyExtCoreSpec)
open UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open UnivV2AccelTcSafeModeVWp (lkSfV2AccelCbSpec)
open UnivV2AccelTcSafeNb5Wp (lkSfV2NbVerifyExpTySpec lkSfV2NativeBinCbSpec
  lkSfV2Nb5TableFindSpec lkSfV2IsBaMkNameSpec lkSfV2IsBaMkNameSpec_mono)
open UnivV2AccelTcSafeNb5Wp2 (lkSfV2Nb5RecognizeSpec lkSfV2Nb5CheckProofSpec
  lkSfV2Nb5RunBinSpec lkSfV2NativeBin5CbSpec)
open UnivV2AccelTcPlugRo UnivV2AccelTcPlugRo2 UnivV2AccelTcPlugRo3 UnivV2AccelTcPlugStd3
open UnivV2AccelTcPlugBridge UnivV2AccelTcPlugOps UnivV2AccelTcPlugNb4
open UnivV2PinRoDecode
open UnivV2LoopInvAlignKissatCb (sfV2AccelCbEnv_has_accel_cb_kissat_mr128)
open UnivV2LoopAlignDriverCbL1 (sfCanonΓ2Plain_has_kissatCb_all25)
open UnivV2LoopAlignDriverCbNb5 (v2Drv_nb5CheckProof_mr128)
open UnivV2KissatSoundCbRecog UnivV2KissatSoundCbExec UnivV2KissatSoundCb
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / RiscV imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2LiveKissatHitCb leaked arch imports: {arch.toList}"

/-! ## 1. `lkSfCheckExprStd3Mr128Spec` & `lkSfVerifyEnvPinnedRealSpec` on `sfCanonΓ2Plain` -/

private theorem kh_sub_filt {xs : List Fn} (p : Fn → Bool) {ys : List Fn}
    (h : xs.filter p = ys) : List.Sublist ys xs :=
  h ▸ List.filter_sublist

private theorem kh_wpHook_has (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (f : Fn) (S : Spec f.as f.rs) (hf : f ∈ lkWpHookMod.fns)
    (hspec : (⟨f.name, f.as, f.rs, S, false⟩ : SpecEntry) ∈ lkWpHookFullSpecs)
    (hlive : sfIsLiveName f.name = true) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name S :=
  fun xs m Q X hs => sfCanonΓL1_embeds_wpHook ro hnd f hf hlive xs m Q X X
    (Env.Sat.has_of_noExit_false lkWpHookFullEnv_sat hspec rfl xs m Q X hs)

private theorem kh_rtCoreEnv_sub6 {c d e s w dec : List Fn}
    (hc : List.Sublist c lkCoreFullMod.fns) (hd : List.Sublist d lkDecl_fns)
    (he : List.Sublist e lkSfEnvLocalCore_fns) (hs : List.Sublist s lkStd3CleanCache_fns)
    (hw : List.Sublist w lkWpHookMod.fns) (hdec : List.Sublist dec lkSfDecodeLayer1_fns) :
    List.Sublist (c ++ d ++ e ++ s ++ w ++ dec) lkSfRtCoreEnv_fns := by
  dsimp only [lkSfRtCoreEnv_fns]
  have h1 := hc.append hd
  have h2 := h1.append he
  have h3 := h2.append (List.nil_sublist lkSfEnvLocalRt_fns)
  have h4 := h3.append hs
  have h5 := h4.append (List.nil_sublist lkWhnfCore_fns)
  have h6 := h5.append (List.nil_sublist lkC0pp1Util_fns)
  have h7 := h6.append (List.nil_sublist lkRbMap_fns)
  have h8 := h7.append (List.nil_sublist lkSfBufferCore_fns)
  have h9 := h8.append (List.nil_sublist lkExprMap_fns)
  have h10 := h9.append (List.nil_sublist lkLocalCtx_fns)
  have h11 := h10.append (List.nil_sublist lkQuot_fns)
  have h12 := h11.append hw
  have h13 := h12.append hdec
  simpa only [List.append_nil, List.append_assoc] using h13

private theorem kh_wpHook_sub_rtCoreEnv {fs : List Fn} (h : List.Sublist fs lkWpHookMod.fns) :
    List.Sublist fs lkSfRtCoreEnv_fns := by
  dsimp only [lkSfRtCoreEnv_fns]
  exact ((List.nil_sublist _).append h).trans (List.sublist_append_left _ _)

private theorem kh_memCodec {s : SpecEntry} (h : s ∈ lkHookCodecSpecs) :
    s ∈ lkWpHookFullSpecs :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_append_left _ h))))

private theorem kh_memEnv {s : SpecEntry} (h : s ∈ lkHookEnvSpecs) :
    s ∈ lkWpHookFullSpecs :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_append_right _ h))))

private theorem kh_memPG {s : SpecEntry} (h : s ∈ lkHookProofGateSpecs) :
    s ∈ lkWpHookFullSpecs :=
  List.mem_append_left _ (List.mem_append_right _ h)

local macro "kh_mem_spec" id:ident : tactic =>
  `(tactic| (dsimp only [$id:ident]
             repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

private theorem kh_has_check_expr_std3_mr128 (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_check_expr_std3" lkSfCheckExprStd3Mr128Spec := by
  have hW_isSc : List.Sublist [lk_ro_is_scalar] lkWpHookMod.fns :=
    kh_sub_filt (·.name == "lk_ro_is_scalar") (by t_kernel_rfl)
  have hW_isPtr : List.Sublist [lk_ro_is_ptr] lkWpHookMod.fns :=
    kh_sub_filt (·.name == "lk_ro_is_ptr") (by t_kernel_rfl)
  have hW_tag : List.Sublist [lk_ro_obj_tag] lkWpHookMod.fns :=
    kh_sub_filt (·.name == "lk_ro_obj_tag") (by t_kernel_rfl)
  have hW_get : List.Sublist [lk_ro_ctor_get] lkWpHookMod.fns :=
    kh_sub_filt (·.name == "lk_ro_ctor_get") (by t_kernel_rfl)
  have hW_mpz : List.Sublist [lk_ro_mpz_valid] lkWpHookMod.fns :=
    kh_sub_filt (·.name == "lk_ro_mpz_valid") (by t_kernel_rfl)
  have hW_str : List.Sublist [lk_ro_string_eq] lkWpHookMod.fns :=
    kh_sub_filt (·.name == "lk_ro_string_eq") (by t_kernel_rfl)
  have hW_nh : List.Sublist [lk_ro_name_hash] lkWpHookMod.fns :=
    kh_sub_filt (·.name == "lk_ro_name_hash") (by t_kernel_rfl)
  have hW_ed : List.Sublist [lk_ro_expr_data] lkWpHookMod.fns :=
    kh_sub_filt (·.name == "lk_ro_expr_data") (by t_kernel_rfl)
  have hW_gnd : List.Sublist [lk_ro_expr_is_ground] lkWpHookMod.fns :=
    kh_sub_filt (·.name == "lk_ro_expr_is_ground") (by t_kernel_rfl)
  have hW_sp : List.Sublist [lk_ro_str_eq_packed] lkWpHookMod.fns :=
    kh_sub_filt (·.name == "lk_ro_str_eq_packed") (by t_kernel_rfl)
  have hW_safe : List.Sublist [lk_ro_cinfo_is_safe_decl] lkWpHookMod.fns :=
    kh_sub_filt (·.name == "lk_ro_cinfo_is_safe_decl") (by t_kernel_rfl)
  have hIsSc := kh_wpHook_has ro hnd lk_ro_is_scalar lkRoIsScalarSpec
    (hW_isSc.subset List.mem_cons_self) (kh_memCodec (by kh_mem_spec lkHookCodecSpecs))
    (by t_kernel_rfl)
  have hIsPtr := kh_wpHook_has ro hnd lk_ro_is_ptr lkRoIsPtrSpec
    (hW_isPtr.subset List.mem_cons_self) (kh_memCodec (by kh_mem_spec lkHookCodecSpecs))
    (by t_kernel_rfl)
  have hTag := kh_wpHook_has ro hnd lk_ro_obj_tag lkRoObjTagSpec
    (hW_tag.subset List.mem_cons_self) (kh_memCodec (by kh_mem_spec lkHookCodecSpecs))
    (by t_kernel_rfl)
  have hGet := kh_wpHook_has ro hnd lk_ro_ctor_get lkRoCtorGetSpec
    (hW_get.subset List.mem_cons_self) (kh_memCodec (by kh_mem_spec lkHookCodecSpecs))
    (by t_kernel_rfl)
  have hMpz := kh_wpHook_has ro hnd lk_ro_mpz_valid lkRoMpzValidSpec
    (hW_mpz.subset List.mem_cons_self) (kh_memCodec (by kh_mem_spec lkHookCodecSpecs))
    (by t_kernel_rfl)
  have hStr := kh_wpHook_has ro hnd lk_ro_string_eq lkRoStringEqSpec
    (hW_str.subset List.mem_cons_self) (kh_memCodec (by kh_mem_spec lkHookCodecSpecs))
    (by t_kernel_rfl)
  have hNh := kh_wpHook_has ro hnd lk_ro_name_hash lkRoNameHashSpec
    (hW_nh.subset List.mem_cons_self) (kh_memEnv (by kh_mem_spec lkHookEnvSpecs))
    (by t_kernel_rfl)
  have hEd := kh_wpHook_has ro hnd lk_ro_expr_data lkRoExprDataSpec
    (hW_ed.subset List.mem_cons_self) (kh_memEnv (by kh_mem_spec lkHookEnvSpecs))
    (by t_kernel_rfl)
  have hGnd := kh_wpHook_has ro hnd lk_ro_expr_is_ground lkRoExprIsGroundSpec
    (hW_gnd.subset List.mem_cons_self) (kh_memEnv (by kh_mem_spec lkHookEnvSpecs))
    (by t_kernel_rfl)
  have hSp := kh_wpHook_has ro hnd lk_ro_str_eq_packed lkRoStrEqPackedSpec
    (hW_sp.subset List.mem_cons_self) (kh_memPG (by kh_mem_spec lkHookProofGateSpecs))
    (by t_kernel_rfl)
  have hSafe := kh_wpHook_has ro hnd lk_ro_cinfo_is_safe_decl lkRoCinfoIsSafeDeclSpec
    (hW_safe.subset List.mem_cons_self) (kh_memPG (by kh_mem_spec lkHookProofGateSpecs))
    (by t_kernel_rfl)
  have hNatEq : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_nat_eq" lkRoNatEqSafeSpec :=
    sfL1_has_of_sub_d2 ro hnd (callees := [lk_ro_is_scalar, lk_ro_mpz_valid]) (f := lk_ro_nat_eq)
      (kh_wpHook_sub_rtCoreEnv (kh_sub_filt (fun f => f.name == "lk_ro_is_scalar" ||
        f.name == "lk_ro_mpz_valid" || f.name == "lk_ro_nat_eq") (by t_kernel_rfl)))
      (by t_kernel_rfl) lk_ro_nat_eq_wf (by t_kernel_rfl) (by t_kernel_rfl)
      lkRoNatEqSafeSpec_xfree (fun xs m Q hs => lk_ro_nat_eq_safe_wp _ hIsSc hMpz xs m Q _ hs)
  have hLast : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_name_last_part_eq"
      lkRoNameLastPartEqSafeSpec :=
    sfL1_has_of_sub_d2 ro hnd
      (callees := [lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get, lk_ro_nat_eq, lk_ro_string_eq])
      (f := lk_ro_name_last_part_eq)
      (kh_wpHook_sub_rtCoreEnv (kh_sub_filt (fun f => f.name == "lk_ro_is_ptr" ||
        f.name == "lk_ro_obj_tag" || f.name == "lk_ro_ctor_get" || f.name == "lk_ro_nat_eq" ||
        f.name == "lk_ro_string_eq" || f.name == "lk_ro_name_last_part_eq") (by t_kernel_rfl)))
      (by t_kernel_rfl) lk_ro_name_last_part_eq_wf (by t_kernel_rfl) (by t_kernel_rfl)
      lkRoNameLastPartEqSafeSpec_xfree
      (fun xs m Q hs => lk_ro_name_last_part_eq_safe_wp _ hIsPtr hTag hGet hNatEq hStr xs m Q _ hs)
  have hNeq : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_name_eq" lkRoNameEqSafeSpec :=
    sfL1_has_of_sub_d2 ro hnd
      (callees := [lk_ro_is_ptr, lk_ro_ctor_get, lk_ro_name_hash, lk_ro_name_last_part_eq])
      (f := lk_ro_name_eq)
      (kh_wpHook_sub_rtCoreEnv (kh_sub_filt (fun f => f.name == "lk_ro_is_ptr" ||
        f.name == "lk_ro_ctor_get" || f.name == "lk_ro_name_hash" ||
        f.name == "lk_ro_name_last_part_eq" || f.name == "lk_ro_name_eq") (by t_kernel_rfl)))
      (by t_kernel_rfl) lk_ro_name_eq_wf (by t_kernel_rfl) (by t_kernel_rfl)
      lkRoNameEqSafeSpec_xfree
      (fun xs m Q hs => lk_ro_name_eq_safe_wp _ hIsPtr hGet hNh hLast xs m Q _ hs)
  have hQt : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_std_quot_tag" lkRoStdQuotTagSafeSpec :=
    sfL1_has_of_sub_d2 ro hnd
      (callees := [lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get, lk_ro_str_eq_packed])
      (f := lk_ro_std_quot_tag)
      (kh_wpHook_sub_rtCoreEnv (kh_sub_filt (fun f => f.name == "lk_ro_is_ptr" ||
        f.name == "lk_ro_obj_tag" || f.name == "lk_ro_ctor_get" ||
        f.name == "lk_ro_str_eq_packed" || f.name == "lk_ro_std_quot_tag") (by t_kernel_rfl)))
      (by t_kernel_rfl) lk_ro_std_quot_tag_wf (by t_kernel_rfl) (by t_kernel_rfl)
      lkRoStdQuotTagSafeSpec_xfree
      (fun xs m Q hs => lk_ro_std_quot_tag_safe_wp _ hIsPtr hTag hGet hSp xs m Q _ hs)
  have hQuot : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_name_is_std_quot"
      lkRoNameIsStdQuotSafeSpec :=
    sfL1_has_of_sub_d2 ro hnd (callees := [lk_ro_std_quot_tag]) (f := lk_ro_name_is_std_quot)
      (kh_wpHook_sub_rtCoreEnv (kh_sub_filt (fun f => f.name == "lk_ro_std_quot_tag" ||
        f.name == "lk_ro_name_is_std_quot") (by t_kernel_rfl)))
      (by t_kernel_rfl) lk_ro_name_is_std_quot_wf (by t_kernel_rfl) (by t_kernel_rfl)
      lkRoNameIsStdQuotSafeSpec_xfree
      (fun xs m Q hs => lk_ro_name_is_std_quot_safe_wp _ hQt xs m Q _ hs)
  have hVisC : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_vis_contains" lkRoVisContainsSafeSpec :=
    sfL1_has_of_sub_d2 ro hnd (callees := [lk_ro_name_eq]) (f := lk_ro_vis_contains)
      (kh_wpHook_sub_rtCoreEnv (kh_sub_filt (fun f => f.name == "lk_ro_name_eq" ||
        f.name == "lk_ro_vis_contains") (by t_kernel_rfl)))
      (by t_kernel_rfl) lk_ro_vis_contains_wf (by t_kernel_rfl) (by t_kernel_rfl)
      lkRoVisContainsSafeSpec_xfree
      (fun xs m Q hs => lk_ro_vis_contains_safe_wp _ hNeq xs m Q _ hs)
  have hVisE : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_vis_enqueue" lkRoVisEnqueueSafeSpec :=
    sfL1_has_of_sub_d2 ro hnd (callees := [lk_ro_vis_contains]) (f := lk_ro_vis_enqueue)
      (kh_wpHook_sub_rtCoreEnv (kh_sub_filt (fun f => f.name == "lk_ro_vis_contains" ||
        f.name == "lk_ro_vis_enqueue") (by t_kernel_rfl)))
      (by t_kernel_rfl) lk_ro_vis_enqueue_wf (by t_kernel_rfl) (by t_kernel_rfl)
      lkRoVisEnqueueSafeSpec_xfree
      (fun xs m Q hs => lk_ro_vis_enqueue_safe_wp _ hVisC xs m Q _ hs)
  have hEnqL : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_enqueue_name_list"
      lkRoEnqueueNameListSafeSpec :=
    sfL1_has_of_sub_d2 ro hnd
      (callees := [lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get, lk_ro_vis_enqueue])
      (f := lk_ro_enqueue_name_list)
      (kh_wpHook_sub_rtCoreEnv (kh_sub_filt (fun f => f.name == "lk_ro_is_ptr" ||
        f.name == "lk_ro_obj_tag" || f.name == "lk_ro_ctor_get" ||
        f.name == "lk_ro_vis_enqueue" || f.name == "lk_ro_enqueue_name_list") (by t_kernel_rfl)))
      (by t_kernel_rfl) lk_ro_enqueue_name_list_wf (by t_kernel_rfl) (by t_kernel_rfl)
      lkRoEnqueueNameListSafeSpec_xfree
      (fun xs m Q hs => lk_ro_enqueue_name_list_safe_wp _ hIsPtr hTag hGet hVisE xs m Q _ hs)
  have hEnqR : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_enqueue_rec_ctors"
      lkRoEnqueueRecCtorsSafeSpec :=
    sfL1_has_of_sub_d2 ro hnd
      (callees := [lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get, lk_ro_vis_enqueue])
      (f := lk_ro_enqueue_rec_ctors)
      (kh_wpHook_sub_rtCoreEnv (kh_sub_filt (fun f => f.name == "lk_ro_is_ptr" ||
        f.name == "lk_ro_obj_tag" || f.name == "lk_ro_ctor_get" ||
        f.name == "lk_ro_vis_enqueue" || f.name == "lk_ro_enqueue_rec_ctors") (by t_kernel_rfl)))
      (by t_kernel_rfl) lk_ro_enqueue_rec_ctors_wf (by t_kernel_rfl) (by t_kernel_rfl)
      lkRoEnqueueRecCtorsSafeSpec_xfree
      (fun xs m Q hs => lk_ro_enqueue_rec_ctors_safe_wp _ hIsPtr hTag hGet hVisE xs m Q _ hs)
  have hEnqCi : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_enqueue_cinfo_names"
      lkRoEnqueueCinfoNamesSafeSpec :=
    sfL1_has_of_sub_d2 ro hnd
      (callees := [lk_ro_obj_tag, lk_ro_ctor_get, lk_ro_vis_enqueue, lk_ro_enqueue_name_list,
        lk_ro_enqueue_rec_ctors])
      (f := lk_ro_enqueue_cinfo_names)
      (kh_wpHook_sub_rtCoreEnv (kh_sub_filt (fun f => f.name == "lk_ro_obj_tag" ||
        f.name == "lk_ro_ctor_get" || f.name == "lk_ro_vis_enqueue" ||
        f.name == "lk_ro_enqueue_name_list" || f.name == "lk_ro_enqueue_rec_ctors" ||
        f.name == "lk_ro_enqueue_cinfo_names") (by t_kernel_rfl)))
      (by t_kernel_rfl) lk_ro_enqueue_cinfo_names_wf (by t_kernel_rfl) (by t_kernel_rfl)
      lkRoEnqueueCinfoNamesSafeSpec_xfree
      (fun xs m Q hs => lk_ro_enqueue_cinfo_names_safe_wp _ hTag hGet hVisE hEnqL hEnqR xs m Q _ hs)
  have hPushR : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_push_rec_rules"
      lkRoPushRecRulesSafeSpec :=
    sfL1_has_of_sub_d2 ro hnd (callees := [lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get])
      (f := lk_ro_push_rec_rules)
      (kh_wpHook_sub_rtCoreEnv (kh_sub_filt (fun f => f.name == "lk_ro_is_ptr" ||
        f.name == "lk_ro_obj_tag" || f.name == "lk_ro_ctor_get" ||
        f.name == "lk_ro_push_rec_rules") (by t_kernel_rfl)))
      (by t_kernel_rfl) lk_ro_push_rec_rules_wf (by t_kernel_rfl) (by t_kernel_rfl)
      lkRoPushRecRulesSafeSpec_xfree
      (fun xs m Q hs => lk_ro_push_rec_rules_safe_wp _ hIsPtr hTag hGet xs m Q _ hs)
  have hPushCi : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_push_cinfo_exprs"
      lkRoPushCinfoExprsSafeSpec :=
    sfL1_has_of_sub_d2 ro hnd (callees := [lk_ro_obj_tag, lk_ro_ctor_get, lk_ro_push_rec_rules])
      (f := lk_ro_push_cinfo_exprs)
      (kh_wpHook_sub_rtCoreEnv (kh_sub_filt (fun f => f.name == "lk_ro_obj_tag" ||
        f.name == "lk_ro_ctor_get" || f.name == "lk_ro_push_rec_rules" ||
        f.name == "lk_ro_push_cinfo_exprs") (by t_kernel_rfl)))
      (by t_kernel_rfl) lk_ro_push_cinfo_exprs_wf (by t_kernel_rfl) (by t_kernel_rfl)
      lkRoPushCinfoExprsSafeSpec_xfree
      (fun xs m Q hs => lk_ro_push_cinfo_exprs_safe_wp _ hTag hGet hPushR xs m Q _ hs)
  have hScan : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_scan_expr_stk" lkRoScanExprStkSafeSpec :=
    sfL1_has_of_sub_d2 ro hnd
      (callees := [lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get, lk_ro_expr_data,
        lk_ro_vis_enqueue])
      (f := lk_ro_scan_expr_stk)
      (kh_wpHook_sub_rtCoreEnv (kh_sub_filt (fun f => f.name == "lk_ro_is_ptr" ||
        f.name == "lk_ro_obj_tag" || f.name == "lk_ro_ctor_get" || f.name == "lk_ro_expr_data" ||
        f.name == "lk_ro_vis_enqueue" || f.name == "lk_ro_scan_expr_stk") (by t_kernel_rfl)))
      (by t_kernel_rfl) lk_ro_scan_expr_stk_wf (by t_kernel_rfl) (by t_kernel_rfl)
      lkRoScanExprStkSafeSpec_xfree
      (fun xs m Q hs => lk_ro_scan_expr_stk_safe_wp _ hIsPtr hTag hGet hEd hVisE xs m Q _ hs)
  have hNeqM : SpecMono lkRoNameEqSafeSpec := lkRoNameEqSafeSpec_mono
  have hSfind : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_seen_find"
      (lkSfSeenFindSpec lkRoNameEqSafeSpec) := by
    have hW : List.Sublist [lk_ro_name_eq] lkWpHookMod.fns :=
      kh_sub_filt (·.name == "lk_ro_name_eq") (by t_kernel_rfl)
    have hDec : List.Sublist [lk_sf_seen_find] lkSfDecodeLayer1_fns :=
      kh_sub_filt (·.name == "lk_sf_seen_find") (by t_kernel_rfl)
    have hSub : List.Sublist ([lk_ro_name_eq] ++ [lk_sf_seen_find]) lkSfRtCoreEnv_fns := by
      have h := kh_rtCoreEnv_sub6 (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
        (List.nil_sublist _) hW hDec
      simpa only [List.nil_append, List.append_nil] using h
    exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_ro_name_eq]) (f := lk_sf_seen_find) hSub
      (by t_kernel_rfl) lk_sf_seen_find_wf (by t_kernel_rfl) (by t_kernel_rfl)
      (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_sf_seen_find_wp _ hNeqM hNeq xs m Q _ hs)
  have hSfindM : SpecMono (lkSfSeenFindSpec lkRoNameEqSafeSpec) := by
    have go : ∀ xs idx sn nm sl m (Q1 Q2 : Post [i64]), (∀ r m', Q1 r m' → Q2 r m') →
        lkSfSeenFindLoopSpec lkRoNameEqSafeSpec sn nm sl idx xs m Q1 →
        lkSfSeenFindLoopSpec lkRoNameEqSafeSpec sn nm sl idx xs m Q2 := by
      intro xs; induction xs with
      | nil => intro _ _ _ _ _ _ _ hi hq; exact hi _ _ hq
      | cons x xs ih =>
        intro idx sn nm sl m Q1 Q2 hi ⟨hcell, hbr⟩; refine ⟨hcell, ?_⟩
        by_cases he : x = nm
        · rw [ite_eq_left he] at hbr ⊢; exact hi _ _ hbr
        · rw [ite_eq_right he] at hbr ⊢
          refine hNeqM _ _ _ _ _ _ hbr fun ⟨eq, ⟨⟩⟩ m' h' => ?_
          dsimp only at h' ⊢; by_cases heq : eq ≠ 0#32
          · rw [ite_eq_left heq] at h' ⊢; exact hi _ _ h'
          · rw [ite_eq_right heq] at h' ⊢; exact ih (idx + 1) sn nm sl m' Q1 Q2 hi h'
    rintro ⟨sn, sl, nm, ⟨⟩⟩ m Q1 Q2 _ _ ⟨xs, hl, hf, hlp⟩ hi
    exact ⟨xs, hl, hf, go xs 0 sn nm sl m Q1 Q2 hi hlp⟩
  have hPdepsM : SpecMono (lkSfDfsPushDepsSpec (lkSfSeenFindSpec lkRoNameEqSafeSpec)) := by
    have go : ∀ fuel raw n sl ds k m (Q1 Q2 : Post [i32]), (∀ r m', Q1 r m' → Q2 r m') →
        lkSfDfsPushLoopSpec (lkSfSeenFindSpec lkRoNameEqSafeSpec) raw n fuel sl ds k m Q1 →
        lkSfDfsPushLoopSpec (lkSfSeenFindSpec lkRoNameEqSafeSpec) raw n fuel sl ds k m Q2 := by
      intro fuel; induction fuel with
      | zero =>
        intro _ _ _ _ _ _ _ _ hi ⟨hu, o1, o2, R, hm, hk⟩
        exact ⟨hu, o1, o2, R, hm, fun m' hm' => hi _ _ (hk m' hm')⟩
      | succ fuel ih =>
        intro raw n sl ds k m Q1 Q2 hi hbr
        dsimp only [lkSfDfsPushLoopSpec] at hbr ⊢
        by_cases hu : k.ult n = false
        · rw [ite_eq_left hu] at hbr ⊢; rcases hbr with ⟨o1, o2, R, hm, hk⟩
          exact ⟨o1, o2, R, hm, fun m' hm' => hi _ _ (hk m' hm')⟩
        · rw [ite_eq_right hu] at hbr ⊢; rcases hbr with ⟨dep, Rd, hmd, hsf⟩
          refine ⟨dep, Rd, hmd, hSfindM _ _ _ _ _ _ hsf fun ⟨j, ⟨⟩⟩ m1 h1 => ?_⟩
          dsimp only at h1 ⊢
          by_cases hj : j.ult sl = true
          · rw [ite_eq_left hj] at h1 ⊢; rcases h1 with ⟨st, Rs, hms, hst⟩
            refine ⟨st, Rs, hms, ?_⟩
            by_cases hs1 : st = 1#64
            · rw [ite_eq_left hs1] at hst ⊢; exact hi _ _ hst
            · rw [ite_eq_right hs1] at hst ⊢
              by_cases hs0 : st = 0#64
              · rw [ite_eq_left hs0] at hst ⊢
                by_cases hc : (512#64 : BitVec 64).ule ds = true
                · rw [ite_eq_left hc] at hst ⊢; exact hi _ _ hst
                · rw [ite_eq_right hc] at hst ⊢; rcases hst with ⟨od, Rk, hmk, hk2⟩
                  exact ⟨od, Rk, hmk, fun m2 hm2 => ih _ _ _ _ _ m2 _ _ hi (hk2 m2 hm2)⟩
              · rw [ite_eq_right hs0] at hst ⊢; exact ih _ _ _ _ _ m1 _ _ hi hst
          · rw [ite_eq_right hj] at h1 ⊢
            by_cases hc : (256#64 : BitVec 64).ule sl = true ∨ (512#64 : BitVec 64).ule ds = true
            · rw [ite_eq_left hc] at h1 ⊢; exact hi _ _ h1
            · rw [ite_eq_right hc] at h1 ⊢; rcases h1 with ⟨o1, o2, o3, Rn, hmn, hk2⟩
              exact ⟨o1, o2, o3, Rn, hmn, fun m2 hm2 => ih _ _ _ _ _ m2 _ _ hi (hk2 m2 hm2)⟩
    rintro ⟨raw, n, ⟨⟩⟩ m Q1 Q2 _ _ ⟨sl, ds, R, fuel, hm, hlp⟩ hi
    exact ⟨sl, ds, R, fuel, hm, go fuel raw n sl ds 0#64 m Q1 Q2 hi hlp⟩
  have hPdeps : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_dfs_push_deps"
      (lkSfDfsPushDepsSpec (lkSfSeenFindSpec lkRoNameEqSafeSpec)) := by
    have hGt : List.Sublist [lk_sf_seen_find, lk_sf_dfs_push_deps] lkSfGateSrc_fns :=
      kh_sub_filt (fun f => f.name == "lk_sf_seen_find" || f.name == "lk_sf_dfs_push_deps")
        (by t_kernel_rfl)
    have hDec : List.Sublist [lk_sf_seen_find, lk_sf_dfs_push_deps] lkSfDecodeLayer1_fns :=
      ((List.nil_sublist _).append hGt).trans (List.sublist_append_left _ _) |>.trans
        (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _)
    have hSub : List.Sublist ([lk_sf_seen_find] ++ [lk_sf_dfs_push_deps]) lkSfRtCoreEnv_fns := by
      have h := kh_rtCoreEnv_sub6 (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
        (List.nil_sublist _) (List.nil_sublist _) hDec
      simpa only [List.nil_append, List.append_nil, List.cons_append] using h
    exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_sf_seen_find]) (f := lk_sf_dfs_push_deps)
      hSub (by t_kernel_rfl) lk_sf_dfs_push_deps_wf (by t_kernel_rfl) (by t_kernel_rfl)
      (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_sf_dfs_push_deps_wp _ hSfindM hSfind xs m Q _ hs)
  have hCgetM : SpecMono lkRoCtorGetSpec :=
    fun _ _ _ _ _ _ ⟨v, R, hm, hq⟩ hi => ⟨v, R, hm, hi _ _ hq⟩
  have hScanCi : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_dfs_scan_cinfo"
      (lkSfDfsScanCinfoSpec lkSfDfsScanMr128Specs) := by
    have hW : List.Sublist [lk_ro_ctor_get, lk_ro_enqueue_cinfo_names, lk_ro_push_cinfo_exprs,
        lk_ro_scan_expr_stk] lkWpHookMod.fns :=
      kh_sub_filt (fun f => f.name == "lk_ro_ctor_get" || f.name == "lk_ro_enqueue_cinfo_names" ||
        f.name == "lk_ro_push_cinfo_exprs" || f.name == "lk_ro_scan_expr_stk") (by t_kernel_rfl)
    have hGt : List.Sublist [lk_sf_dfs_push_deps, lk_sf_dfs_scan_cinfo] lkSfGateSrc_fns :=
      kh_sub_filt (fun f => f.name == "lk_sf_dfs_push_deps" || f.name == "lk_sf_dfs_scan_cinfo")
        (by t_kernel_rfl)
    have hDec : List.Sublist [lk_sf_dfs_push_deps, lk_sf_dfs_scan_cinfo] lkSfDecodeLayer1_fns :=
      ((List.nil_sublist _).append hGt).trans (List.sublist_append_left _ _) |>.trans
        (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _)
    have hSub : List.Sublist ([lk_ro_ctor_get, lk_ro_enqueue_cinfo_names, lk_ro_push_cinfo_exprs,
        lk_ro_scan_expr_stk, lk_sf_dfs_push_deps] ++ [lk_sf_dfs_scan_cinfo]) lkSfRtCoreEnv_fns := by
      have h := kh_rtCoreEnv_sub6 (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
        (List.nil_sublist _) hW hDec
      simpa only [List.nil_append, List.append_nil, List.cons_append] using h
    have hDfsEnv : LkSfDfsScanEnvOk (sfCanonΓL1 lkSfRtLiveMod ro) lkSfDfsScanMr128Specs :=
      ⟨lkRoEnqueueCinfoNamesSafeSpec_mono, lkRoPushCinfoExprsSafeSpec_mono,
       hCgetM, lkRoScanExprStkSafeSpec_mono, hPdepsM,
       hEnqCi, hPushCi, hGet, hScan, hPdeps⟩
    exact sfL1_has_of_sub_d2 ro hnd
      (callees := [lk_ro_ctor_get, lk_ro_enqueue_cinfo_names, lk_ro_push_cinfo_exprs,
        lk_ro_scan_expr_stk, lk_sf_dfs_push_deps])
      (f := lk_sf_dfs_scan_cinfo) hSub (by t_kernel_rfl) lk_sf_dfs_scan_cinfo_wf
      (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_sf_dfs_scan_cinfo_wp _ lkSfDfsScanMr128Specs hDfsEnv xs m Q _ hs)
  have hCore : List.Sublist [c0_mheap_malloc, c0_mheap_free] lkCoreFullMod.fns :=
    kh_sub_filt (fun f => f.name == "c0_mheap_malloc" || f.name == "c0_mheap_free")
      (by t_kernel_rfl)
  have hDl : List.Sublist [lk_cinfo_name] lkDecl_fns :=
    kh_sub_filt (·.name == "lk_cinfo_name") (by t_kernel_rfl)
  have hEnv : List.Sublist [lk_sf_env_find_local] lkSfEnvLocalCore_fns :=
    kh_sub_filt (·.name == "lk_sf_env_find_local") (by t_kernel_rfl)
  have hScF : List.Sublist [lk_env_clean_valid, lk_env_is_entry_clean] lkStd3CleanFlags_fns :=
    kh_sub_filt (fun f => f.name == "lk_env_clean_valid" || f.name == "lk_env_is_entry_clean")
      (by t_kernel_rfl)
  have hSc : List.Sublist [lk_env_clean_valid, lk_env_is_entry_clean] lkStd3CleanCache_fns :=
    hScF.trans (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _)
  have hWp : List.Sublist [lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get, lk_ro_name_eq,
      lk_ro_expr_is_ground, lk_ro_name_is_std_quot, lk_ro_cinfo_is_safe_decl, lk_ro_scan_expr_stk]
      lkWpHookMod.fns :=
    kh_sub_filt (fun f => f.name == "lk_ro_is_ptr" || f.name == "lk_ro_obj_tag" ||
      f.name == "lk_ro_ctor_get" || f.name == "lk_ro_name_eq" || f.name == "lk_ro_expr_is_ground" ||
      f.name == "lk_ro_name_is_std_quot" || f.name == "lk_ro_cinfo_is_safe_decl" ||
      f.name == "lk_ro_scan_expr_stk") (by t_kernel_rfl)
  have hAx : List.Sublist [lk_sf_check_canon_std3_axiom] lkSfCanonAxiomSrc_fns :=
    kh_sub_filt (·.name == "lk_sf_check_canon_std3_axiom") (by t_kernel_rfl)
  have hGt2 : List.Sublist [lk_sf_dfs_scan_cinfo, lk_sf_check_expr_std3] lkSfGateSrc_fns :=
    kh_sub_filt (fun f => f.name == "lk_sf_dfs_scan_cinfo" || f.name == "lk_sf_check_expr_std3")
      (by t_kernel_rfl)
  have hDec : List.Sublist [lk_sf_check_canon_std3_axiom, lk_sf_dfs_scan_cinfo,
      lk_sf_check_expr_std3] lkSfDecodeLayer1_fns :=
    (hAx.append hGt2).trans (List.sublist_append_left _ _) |>.trans
      (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _)
  have hSub : List.Sublist ([c0_mheap_malloc, c0_mheap_free, lk_cinfo_name, lk_sf_env_find_local,
      lk_env_clean_valid, lk_env_is_entry_clean, lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get,
      lk_ro_name_eq, lk_ro_expr_is_ground, lk_ro_name_is_std_quot, lk_ro_cinfo_is_safe_decl,
      lk_ro_scan_expr_stk, lk_sf_check_canon_std3_axiom, lk_sf_dfs_scan_cinfo] ++
      [lk_sf_check_expr_std3]) lkSfRtCoreEnv_fns := by
    have h := kh_rtCoreEnv_sub6 hCore hDl hEnv hSc hWp hDec
    simpa only [List.append_nil, List.nil_append, List.cons_append] using h
  have hStd3Env : LkSfStd3EnvOk (sfCanonΓL1 lkSfRtLiveMod ro) lkSfStd3Mr128Specs := by
    refine ⟨fun _ _ _ _ _ _ h hi => hi _ _ h,
      fun _ _ _ _ _ _ h hi => by
        rcases h with ⟨h1, hq⟩ | ⟨a, b, c, d, e, f, hq⟩ | ⟨a, b, c, d, e, f, g, hq⟩
        · exact Or.inl ⟨h1, hi _ _ hq⟩
        · exact Or.inr (Or.inl ⟨a, b, c, d, e, f, hi _ _ hq⟩)
        · exact Or.inr (Or.inr ⟨a, b, c, d, e, f, g, hi _ _ hq⟩),
      lkEnvCleanValidSpec_mono, hCgetM, lkEnvIsEntryCleanSpec_mono,
      c0MheapMallocSpec_mono_d2, c0MheapFreeSpec_mono_d2, lkRoScanExprStkSafeSpec_mono,
      lkSfEnvFindLocalSpec_mono,
      fun _ _ _ _ _ _ ⟨mr, ci, qk, R, h1, h2, hm, hq⟩ hi => ⟨mr, ci, qk, R, h1, h2, hm, hi _ _ hq⟩,
      lkCinfoCValFieldSpec_mono 0, lkRoNameEqSafeSpec_mono,
      fun _ _ _ _ _ _ h hi => by
        rcases h with ⟨h1, hq⟩ | ⟨h1, hq⟩ | ⟨a, b, c, d, e, hq⟩
        · exact Or.inl ⟨h1, hi _ _ hq⟩
        · exact Or.inr (Or.inl ⟨h1, hi _ _ hq⟩)
        · exact Or.inr (Or.inr ⟨a, b, c, d, e, hi _ _ hq⟩),
      fun _ _ _ _ _ _ h hi => by
        rcases h with ⟨h1, hq⟩ | ⟨mr, hd, R, h1, h2, h3, h4, hm, hq⟩ | ⟨mr, cv, iu, R, h1, hm, hq⟩
        · exact Or.inl ⟨h1, hi _ _ hq⟩
        · exact Or.inr (Or.inl ⟨mr, hd, R, h1, h2, h3, h4, hm, hi _ _ hq⟩)
        · exact Or.inr (Or.inr ⟨mr, cv, iu, R, h1, hm,
            fun r h1' h2' h3' => hi _ _ (hq r h1' h2' h3')⟩),
      lkRoNameIsStdQuotSafeSpec_mono, ?_,
      hIsPtr, hGnd, sfCanonΓL1_has_env_clean_valid_full ro hnd, hGet,
      sfCanonΓL1_has_env_is_entry_clean_q ro hnd, sfCanonΓL1_has_mheap_malloc ro hnd,
      sfCanonΓL1_has_mheap_free ro hnd, hScan, sfCanonΓL1_has_sf_env_find_local ro hnd,
      hSafe, sfCanonΓL1_has_cinfo_name ro hnd, hNeq, hTag,
      sfCanonΓL1_has_check_canon_std3_axiom_ro ro hnd, hQuot, hScanCi⟩
    rintro ⟨raw, ci, steps, ⟨⟩⟩ m Q1 Q2 _ _ ⟨oldVl, Rvl, hmvl, hkC1⟩ hi
    refine ⟨oldVl, Rvl, hmvl, fun mC1 hmC1 =>
      TypeChecker.EngineWpState.lkCps_mono lkRoEnqueueCinfoNamesSafeSpec_mono (hkC1 mC1 hmC1)
        fun ⟨eok, ⟨⟩⟩ mE hE => ?_⟩
    dsimp only at hE ⊢; by_cases he1 : eok = 0#32
    · rw [ite_eq_left he1] at hE ⊢; exact hi _ _ hE
    · rw [ite_eq_right he1] at hE ⊢; rcases hE with ⟨oldSp, Rsp, hmsp, hkE1⟩
      refine ⟨oldSp, Rsp, hmsp, fun mE1 hmE1 =>
        TypeChecker.EngineWpState.lkCps_mono lkRoPushCinfoExprsSafeSpec_mono (hkE1 mE1 hmE1)
          fun ⟨pok, ⟨⟩⟩ mP hP => ?_⟩
      dsimp only at hP ⊢; by_cases he2 : pok = 0#32
      · rw [ite_eq_left he2] at hP ⊢; exact hi _ _ hP
      · rw [ite_eq_right he2] at hP ⊢
        refine TypeChecker.EngineWpState.lkCps_mono hCgetM hP fun ⟨v, ⟨⟩⟩ mV hV =>
          TypeChecker.EngineWpState.lkCps_mono hCgetM hV fun ⟨cval, ⟨⟩⟩ mCv hCv =>
            TypeChecker.EngineWpState.lkCps_mono hCgetM hCv fun ⟨lps, ⟨⟩⟩ mLp hLp =>
              TypeChecker.EngineWpState.lkCps_mono lkRoScanExprStkSafeSpec_mono hLp
                fun ⟨steps2, ⟨⟩⟩ mSc hSc => ?_
        dsimp only at hSc ⊢; rcases hSc with ⟨esp2, Re2, hme2, hbr⟩
        refine ⟨esp2, Re2, hme2, ?_⟩
        by_cases he3 : esp2 ≠ 0#64
        · rw [ite_eq_left he3] at hbr ⊢; exact hi _ _ hbr
        · rw [ite_eq_right he3] at hbr ⊢; rcases hbr with ⟨vl2, Rvl2, hmvl2, hpd⟩
          refine ⟨vl2, Rvl2, hmvl2,
            TypeChecker.EngineWpState.lkCps_mono hPdepsM hpd fun ⟨dok, ⟨⟩⟩ mD hD => ?_⟩
          dsimp only at hD ⊢; by_cases hd : dok = 0#32
          · rw [ite_eq_left hd] at hD ⊢; exact hi _ _ hD
          · rw [ite_eq_right hd] at hD ⊢; exact hi _ _ hD
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [c0_mheap_malloc, c0_mheap_free, lk_cinfo_name, lk_sf_env_find_local,
      lk_env_clean_valid, lk_env_is_entry_clean, lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get,
      lk_ro_name_eq, lk_ro_expr_is_ground, lk_ro_name_is_std_quot, lk_ro_cinfo_is_safe_decl,
      lk_ro_scan_expr_stk, lk_sf_check_canon_std3_axiom, lk_sf_dfs_scan_cinfo])
    (f := lk_sf_check_expr_std3) hSub (by t_kernel_rfl) lk_sf_check_expr_std3_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sf_check_expr_std3_wp _ lkSfStd3Mr128Specs hStd3Env xs m Q _ hs)

public section

/-- Lifts BOTH `lkSfCheckExprStd3Mr128Spec` AND `lkSfVerifyEnvPinnedRealSpec` directly onto
Pass-1 `sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro` (`0` extra hyps!). -/
theorem v2KissatHit_canonΓ2Plain_has_std3_and_pin
    (semL2Plain : Env → Env) (ro : RoState) :
    let Γbase := sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro
    Γbase.Has "lk_sf_check_expr_std3" lkSfCheckExprStd3Mr128Spec ∧
    Γbase.Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec := by
  have hnd := lkSfRtLiveMod_fns_nodup
  have hL1to1b : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓ1bPlain lkSfRtLiveMod ro) := by
    have hD := sfBudSccCovers_b.2; simp only [sfCheckDisj5, Bool.and_eq_true] at hD
    have hdom1 : EnvDomSub (sfCanonΓL1 lkSfRtLiveMod ro) (lkSfRtLiveMod.fns.map Fn.name) := by
      unfold sfCanonΓL1
      simpa only [List.append_nil] using
        envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec) (fns := lkSfRtLiveMod.fns) envDomSub_bot
    have hx1 : EnvXFree (sfCanonΓL1 lkSfRtLiveMod ro) := by
      unfold sfCanonΓL1; exact foldFnEnv_xFree _ _ _ _
    have hNotLive : ∀ nm ∈ lkSfAccHookMod.fns.map Fn.name,
        nm ∉ lkSfRtLiveMod.fns.map Fn.name := by
      intro nm hnm hlive
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hlive
      have h1 := List.all_eq_true.mp hD.1.1.1.2 f.name hnm
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
      have h2 := List.all_eq_true.mp hD.1.1.1.1.1.1.1 f.name
        (List.contains_iff_mem.mp (List.mem_filter.mp hf).2)
      rw [h1.1] at h2; cases h2
    unfold sfCanonΓ1bPlain
    exact foldFnEnv_le hx1 hdom1 (listNodup_nodup hD.1.1.1.1.1.2) hNotLive
  have hL1Lift : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      nm ∉ lkSfTcEngineSccMod.fns.map Fn.name → S.XFree →
      (sfCanonΓL1 lkSfRtLiveMod ro).Has nm S →
      (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro).Has nm S :=
    fun hnin hxf hHas xs m Q X hs => by
      unfold sfCanonΓ2Plain extendSemEnv; rw [ite_eq_right hnin]
      exact hL1to1b _ _ _ xs m Q _ (hHas xs m Q _ (hxf xs m Q X _ hs))
  have hNotTc : ∀ s : Sym, (lkSfTcEngineSccMod.fns.map Fn.name).contains s = false →
      s ∉ lkSfTcEngineSccMod.fns.map Fn.name := fun s hc hm => by
    rw [List.contains_iff_mem.mpr hm] at hc; cases hc
  exact ⟨hL1Lift (hNotTc _ (by t_kernel_rfl)) (fun _ _ _ _ _ h => h)
      (kh_has_check_expr_std3_mr128 ro hnd),
    hL1Lift (hNotTc _ (by t_kernel_rfl)) (fun _ _ _ _ _ h => h)
      (sfCanonΓL1_has_verify_env_pinned ro hnd)⟩

end

/-! ## 2. Private Helpers for Zero-`hΓ₀` Tier-2 Soundness -/

private theorem kh_table_split_one_exact {ro : RoState} {tbl : BitVec 64} {m : Mem 64}
    {P : Mem 64 → Prop} (hm : (SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆ P) m) :
    ∃ (fnPtr : BitVec 64) (F_tbl : Mem 64 → Prop),
      ro.codeAddr bvSolveVerifiedBin.fn = some fnPtr ∧
      (cell64 (tbl + 0#64 * 40#64 + 16#64) fnPtr ⋆ F_tbl ⋆ P) m ∧
      ∀ m' (Q : Mem 64 → Prop),
        (cell64 (tbl + 0#64 * 40#64 + 16#64) fnPtr ⋆ F_tbl ⋆ Q) m' →
        (SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆ Q) m' := by
  obtain ⟨mT, mP, hu, hd, ⟨hLen, entries, hEl, hOk, hmT⟩, hmP⟩ := sep_iff.mp hm
  rcases entries with _ | ⟨⟨ent, trigBs⟩, _ | _⟩ <;> try (simp at hEl)
  have hAddr : ro.codeAddr bvSolveVerifiedBin.fn = some ent.fnPtr :=
    (hOk 0 (by decide) (by simp)).1
  have hmT1 : (cell64 (tbl + 0#64 * 40#64 + 16#64) ent.fnPtr ⋆
      (cell64 tbl ent.trigPtr ⋆ cell64 (tbl + 8#64) ent.trigLen ⋆
       cell64 (tbl + 24#64) ent.maxWork ⋆ cell64 (tbl + 32#64) ent.outLen ⋆
       bytes ent.trigPtr trigBs)) mT := by
    simp only [List.map_cons, List.map_nil, lkSfNativeBinTableMem, lkSfNativeBinEntryMem,
      UnivModeVRootedCbSafeGate4.SfNativeBinTrigsMem, sep_emp] at hmT
    rw [show tbl + 0#64 * 40#64 + 16#64 = tbl + 16#64 by bv_omega]; fperm hmT
  let F_tbl : Mem 64 → Prop :=
    cell64 tbl ent.trigPtr ⋆ cell64 (tbl + 8#64) ent.trigLen ⋆
    cell64 (tbl + 24#64) ent.maxWork ⋆ cell64 (tbl + 32#64) ent.outLen ⋆
    bytes ent.trigPtr trigBs
  refine ⟨ent.fnPtr, F_tbl, hAddr, ?_, fun m' Q hm' => ?_⟩
  · have h1 := sep_iff.mpr ⟨mT, mP, hu, hd, hmT1, hmP⟩; dsimp only [F_tbl]; fperm h1
  · obtain ⟨mT', mQ, hu', hd', hmT', hmQ⟩ := sep_iff.mp (by fperm hm' :
      ((cell64 (tbl + 0#64 * 40#64 + 16#64) ent.fnPtr ⋆ F_tbl) ⋆ Q) m')
    refine sep_iff.mpr ⟨mT', mQ, hu', hd', ⟨hLen, [(ent, trigBs)], rfl, hOk, ?_⟩, hmQ⟩
    simp only [List.map_cons, List.map_nil, lkSfNativeBinTableMem, lkSfNativeBinEntryMem,
      UnivModeVRootedCbSafeGate4.SfNativeBinTrigsMem, sep_emp]
    rw [show tbl + 0#64 * 40#64 + 16#64 = tbl + 16#64 by bv_omega] at hmT'
    dsimp only [F_tbl] at hmT'; fperm hmT'

private theorem kh_pinsDen_idx {H : LkHeapMap} (pes : List PinEntryTuple)
    (specs : List UnivPinSpec) (h : PinsDen lkDecodeModel (H, AllocMap.empty) pes specs) :
    pes.length = specs.length ∧
    ∀ (j : Nat) (hj : j < pes.length),
      LiveNameIn H (pes[j]'hj).1 (specs[j]'(by rw [← h.1]; exact hj)).name :=
  ⟨h.1, fun j hj => (h.2 j hj (by rw [← h.1]; exact hj)).2.2.2.2.1.2⟩

private theorem kh_pin_nm_in_roots {H : LkHeapMap} {rsl ev csH : BitVec 64}
    {pes : List PinEntryTuple} {specs : List UnivPinSpec} {rest : Bag}
    (hPins : PinsDen lkDecodeModel (H, AllocMap.empty) pes specs)
    (hRoots : SfModeVRootsIn rsl ev 0#64 0#64 0#64 csH pes rest)
    {j : Nat} (hj : j < pes.length) : 0 < rest (pes[j]'hj).1 := by
  have hne : (pes[j]'hj).1 ≠ 0#64 := (hPins.2 j hj (by rw [← hPins.1]; exact hj)).1
  have hpos := (bagOfPins_pos_of_getElem hj).1 hne
  exact hRoots (pes[j]'hj).1 (by unfold sfModeVRootsBag bagAdd; omega)

private theorem kh_pin_ci_in_roots {H : LkHeapMap} {rsl ev csH : BitVec 64}
    {pes : List PinEntryTuple} {specs : List UnivPinSpec} {rest : Bag}
    (hPins : PinsDen lkDecodeModel (H, AllocMap.empty) pes specs)
    (hRoots : SfModeVRootsIn rsl ev 0#64 0#64 0#64 csH pes rest)
    {pe : PinEntryTuple} (hmem : pe ∈ pes) : 0 < rest pe.2.1 := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem
  have hne : (pes[j]'hj).2.1 ≠ 0#64 := (hPins.2 j hj (by rw [← hPins.1]; exact hj)).2.1
  have hpos := (bagOfPins_pos_of_getElem hj).2 hne
  exact hRoots (pes[j]'hj).2.1 (by unfold sfModeVRootsBag bagAdd; omega)

private theorem kh_pinScan_to_tcSafe {S_isBa : Spec [i64] [i32]}
    (hBaM : SpecMono S_isBa) {nctx pins nPins : BitVec 64} {pes : List PinEntryTuple}
    {m : Mem 64} {F : Mem 64 → Prop} {K : BitVec 64 → Mem 64 → Prop}
    (hPinsM : (cell64 (nctx + 8#64) pins ⋆ cell64 (nctx + 16#64) nPins ⋆
      univPinArrayMem pins pes ⋆ F) m)
    (hRo : ∀ {nm : BitVec 64} {Q1 : Post [i32]},
      S_isBa (nm, ()) m Q1 (fun _ _ _ _ => False) →
      S_isBa (nm, ()) m (fun r m' => m' = m ∧ Q1 r m') (fun _ _ _ _ => False)) :
    ∀ {idx : Nat}, idx ≤ pes.length →
      UnivV2AccelSoundNb5.lkSfV2Nb5PinScanLoopSpec S_isBa nctx pins nPins idx
        ((pes.map Prod.fst).drop idx) m K →
      UnivV2AccelTcSafeNb5Wp2.lkSfV2Nb5PinScanLoopSpec S_isBa nctx pins nPins idx
        ((pes.map Prod.fst).drop idx) m K := by
  have hAt : ∀ (idx : Nat) (h : idx < pes.length),
      ∃ Rp, (cell64 (nctx + 8#64) pins ⋆ cell64 (nctx + 16#64) nPins ⋆
             cell64 (pins + BitVec.ofNat 64 (idx * 32)) (pes[idx]'h).1 ⋆ Rp) m := by
    intro idx h
    have hAt0 : ∀ (k : Nat) (ps : List PinEntryTuple) (j : Nat) (hj : j < ps.length)
        (Fp : Mem 64 → Prop),
        (univPinArrayMem (pins + BitVec.ofNat 64 (k * 32)) ps ⋆ Fp) m →
        ∃ R0, (cell64 (pins + BitVec.ofNat 64 ((k + j) * 32)) (ps[j]'hj).1 ⋆ R0 ⋆ Fp) m := by
      intro k ps; induction ps generalizing k with
      | nil => intro _ hj; simp at hj
      | cons e rest ih =>
        intro j hj Fp hmP; unfold univPinArrayMem univPinEntryMem at hmP
        cases j with
        | zero =>
          simp only [Nat.add_zero, List.getElem_cons_zero]
          exact ⟨cell64 (pins + BitVec.ofNat 64 (k * 32) + 8#64) e.2.1 ⋆
            cell (t := i32) (pins + BitVec.ofNat 64 (k * 32) + 16#64) e.2.2.1 ⋆
            cell (t := i32) (pins + BitVec.ofNat 64 (k * 32) + 20#64) e.2.2.2.1 ⋆
            cell64 (pins + BitVec.ofNat 64 (k * 32) + 24#64) e.2.2.2.2 ⋆
            univPinArrayMem (pins + BitVec.ofNat 64 (k * 32) + 32#64) rest, by framecalc using hmP⟩
        | succ j' =>
          have hnext : pins + BitVec.ofNat 64 (k * 32) + 32#64 =
              pins + BitVec.ofNat 64 ((k + 1) * 32) := by
            rw [BitVec.add_assoc]; congr 1
            rw [show (k + 1) * 32 = k * 32 + 32 by omega, BitVec.ofNat_add]
          rw [hnext] at hmP
          obtain ⟨Rt, hRt⟩ := ih (k + 1) j' (by simp at hj; omega)
            (cell64 (pins + BitVec.ofNat 64 (k * 32)) e.1 ⋆
             cell64 (pins + BitVec.ofNat 64 (k * 32) + 8#64) e.2.1 ⋆
             cell (t := i32) (pins + BitVec.ofNat 64 (k * 32) + 16#64) e.2.2.1 ⋆
             cell (t := i32) (pins + BitVec.ofNat 64 (k * 32) + 20#64) e.2.2.2.1 ⋆
             cell64 (pins + BitVec.ofNat 64 (k * 32) + 24#64) e.2.2.2.2 ⋆ Fp)
            (by framecalc using hmP)
          refine ⟨Rt ⋆ cell64 (pins + BitVec.ofNat 64 (k * 32)) e.1 ⋆
             cell64 (pins + BitVec.ofNat 64 (k * 32) + 8#64) e.2.1 ⋆
             cell (t := i32) (pins + BitVec.ofNat 64 (k * 32) + 16#64) e.2.2.1 ⋆
             cell (t := i32) (pins + BitVec.ofNat 64 (k * 32) + 20#64) e.2.2.2.1 ⋆
             cell64 (pins + BitVec.ofNat 64 (k * 32) + 24#64) e.2.2.2.2, ?_⟩
          simp only [List.getElem_cons_succ]
          rw [show (k + (j' + 1)) * 32 = (k + 1 + j') * 32 by omega]; fperm hRt
    obtain ⟨Ra, hRa⟩ := hAt0 0 pes idx h
      (cell64 (nctx + 8#64) pins ⋆ cell64 (nctx + 16#64) nPins ⋆ F)
      (by rw [show BitVec.ofNat 64 (0 * 32) = 0#64 from rfl, BitVec.add_zero]; fperm hPinsM)
    rw [Nat.zero_add] at hRa; exact ⟨Ra ⋆ F, by fperm hRa⟩
  have hrec : ∀ k idx, idx ≤ pes.length → pes.length - idx ≤ k →
      UnivV2AccelSoundNb5.lkSfV2Nb5PinScanLoopSpec S_isBa nctx pins nPins idx
        ((pes.map Prod.fst).drop idx) m K →
      UnivV2AccelTcSafeNb5Wp2.lkSfV2Nb5PinScanLoopSpec S_isBa nctx pins nPins idx
        ((pes.map Prod.fst).drop idx) m K := by
    intro k; induction k with
    | zero =>
      intro idx _ hk h
      rw [List.drop_eq_nil_of_le (by simp; omega)] at h ⊢; exact h
    | succ k ih =>
      intro idx _ hk h
      by_cases hlt : idx < pes.length
      · have hltM : idx < (pes.map Prod.fst).length := by simpa using hlt
        rw [List.drop_eq_getElem_cons hltM] at h ⊢
        have hElem : (pes.map Prod.fst)[idx]'hltM = (pes[idx]'hlt).1 := by simp
        rw [hElem] at h ⊢
        obtain ⟨Rp, hmP⟩ := hAt idx hlt
        refine ⟨⟨Rp, hmP⟩, lkCps_mono hBaM (hRo h.2) fun ⟨ok, ⟨⟩⟩ m1 ⟨hm1Eq, h1⟩ => ?_⟩
        subst hm1Eq; dsimp only at h1 ⊢
        by_cases hok : ok ≠ 0#32
        · rw [ite_eq_left hok] at h1 ⊢
          rcases h1 with ⟨_, _, _, _, hK⟩
          exact ⟨⟨cell64 (nctx + 16#64) nPins ⋆ Rp, by fperm hmP⟩, hK⟩
        · rw [ite_eq_right hok] at h1 ⊢
          exact ih (idx + 1) (by omega) (by omega) h1
      · rw [List.drop_eq_nil_of_le (by simp; omega)] at h ⊢; exact h
  intro idx hle h; exact hrec (pes.length - idx) idx hle (Nat.le_refl _) h

private theorem kh_isBaMkName_ro_eq {ro : RoState} {nm : BitVec 64} {m : Mem 64} {Q1 : Post [i32]}
    (h : lkSfV2IsBaMkNameSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoCtorGetSpec (nm, ()) m Q1
      (fun _ _ _ _ => False)) :
    lkSfV2IsBaMkNameSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoCtorGetSpec (nm, ()) m
      (fun r m' => m' = m ∧ Q1 r m') (fun _ _ _ _ => False) := by
  have hP : ∀ {p : BitVec 64} {K : Post [i32]},
      lkCps lkRoIsPtrSpec (p, ()) K m →
      lkCps lkRoIsPtrSpec (p, ()) (fun r m' => m' = m ∧ K r m') m := fun hp => ⟨rfl, hp⟩
  have hT : ∀ {p : BitVec 64} {K : Post [i32]},
      lkCps lkRoObjTagSpec (p, ()) K m →
      lkCps lkRoObjTagSpec (p, ()) (fun r m' => m' = m ∧ K r m') m := by
    intro p K ht; rcases ht with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b, c, d, e, f⟩
    · exact Or.inl ⟨a, rfl, b⟩
    · exact Or.inr (Or.inl ⟨a, rfl, b⟩)
    · exact Or.inr (Or.inr ⟨a, b, c, d, e, rfl, f⟩)
  have hG : ∀ {p : BitVec 64} {i : BitVec 32} {K : Post [i64]},
      lkCps lkRoCtorGetSpec (p, i, ()) K m →
      lkCps lkRoCtorGetSpec (p, i, ()) (fun r m' => m' = m ∧ K r m') m := by
    intro p i K ⟨v, R, hm, hk⟩; exact ⟨v, R, hm, rfl, hk⟩
  have hPM : SpecMono lkRoIsPtrSpec := fun _ _ _ _ _ _ h1 hi => hi _ _ h1
  have hTM : SpecMono lkRoObjTagSpec := fun _ _ _ _ _ _ h2 hi => by
    rcases h2 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b, c, d, e, f⟩
    · exact Or.inl ⟨a, hi _ _ b⟩
    · exact Or.inr (Or.inl ⟨a, hi _ _ b⟩)
    · exact Or.inr (Or.inr ⟨a, b, c, d, e, hi _ _ f⟩)
  have hGM : SpecMono lkRoCtorGetSpec := fun _ _ _ _ _ _ ⟨v, R, hm, hk⟩ hi => ⟨v, R, hm, hi _ _ hk⟩
  dsimp only [lkSfV2IsBaMkNameSpec] at h ⊢
  refine lkCps_mono hPM (hP h) fun ⟨p, ⟨⟩⟩ m1 ⟨hm1, h1⟩ => ?_; subst hm1; dsimp only at h1 ⊢
  by_cases hp0 : p = 0#32; · rw [ite_eq_left hp0] at h1 ⊢; exact ⟨rfl, h1⟩
  rw [ite_eq_right hp0] at h1 ⊢
  refine lkCps_mono hTM (hT h1) fun ⟨tg, ⟨⟩⟩ m2 ⟨hm2, h2⟩ => ?_; subst hm2; dsimp only at h2 ⊢
  by_cases htg1 : tg ≠ 1#32; · rw [ite_eq_left htg1] at h2 ⊢; exact ⟨rfl, h2⟩
  rw [ite_eq_right htg1] at h2 ⊢
  refine lkCps_mono hGM (hG h2) fun ⟨pre, ⟨⟩⟩ m3 ⟨hm3, h3⟩ => ?_; subst hm3; dsimp only at h3 ⊢
  refine lkCps_mono hGM (hG h3) fun ⟨s1, ⟨⟩⟩ m4 ⟨hm4, h4⟩ => ?_; subst hm4; dsimp only at h4 ⊢
  refine lkCps_mono hPM (hP h4) fun ⟨pp, ⟨⟩⟩ m5 ⟨hm5, h5⟩ => ?_; subst hm5; dsimp only at h5 ⊢
  by_cases hpp : pp = 0#32; · rw [ite_eq_left hpp] at h5 ⊢; exact ⟨rfl, h5⟩
  rw [ite_eq_right hpp] at h5 ⊢
  refine lkCps_mono hTM (hT h5) fun ⟨tgP, ⟨⟩⟩ m6 ⟨hm6, h6⟩ => ?_; subst hm6; dsimp only at h6 ⊢
  by_cases htgP : tgP ≠ 1#32; · rw [ite_eq_left htgP] at h6 ⊢; exact ⟨rfl, h6⟩
  rw [ite_eq_right htgP] at h6 ⊢
  refine lkCps_mono hGM (hG h6) fun ⟨pre0, ⟨⟩⟩ m7 ⟨hm7, h7⟩ => ?_; subst hm7; dsimp only at h7 ⊢
  by_cases hp0' : pre0 ≠ 1#64; · rw [ite_eq_left hp0'] at h7 ⊢; exact ⟨rfl, h7⟩
  rw [ite_eq_right hp0'] at h7 ⊢
  refine lkCps_mono hGM (hG h7) fun ⟨s0, ⟨⟩⟩ m8 ⟨hm8, h8⟩ => ?_; subst hm8; dsimp only at h8 ⊢
  refine lkCps_mono hPM (hP h8) fun ⟨ps1, ⟨⟩⟩ m9 ⟨hm9, h9⟩ => ?_; subst hm9; dsimp only at h9 ⊢
  by_cases hps1 : ps1 = 0#32; · rw [ite_eq_left hps1] at h9 ⊢; exact ⟨rfl, h9⟩
  rw [ite_eq_right hps1] at h9 ⊢
  refine lkCps_mono hTM (hT h9) fun ⟨ts1, ⟨⟩⟩ m10 ⟨hm10, h10⟩ => ?_; subst hm10; dsimp only at h10 ⊢
  by_cases hts1 : ts1 ≠ 249#32; · rw [ite_eq_left hts1] at h10 ⊢; exact ⟨rfl, h10⟩
  rw [ite_eq_right hts1] at h10 ⊢
  rcases h10 with ⟨sz1, Rsz1, hmSz1, h11⟩; refine ⟨sz1, Rsz1, hmSz1, ?_⟩
  by_cases hsz1 : sz1 ≠ 3#64; · rw [ite_eq_left hsz1] at h11 ⊢; exact ⟨rfl, h11⟩
  rw [ite_eq_right hsz1] at h11 ⊢
  rcases h11 with ⟨b0, b1, b2, Rb1, hmB1, h12⟩; refine ⟨b0, b1, b2, Rb1, hmB1, ?_⟩
  by_cases hb1 : b0 ≠ 109 ∨ b1 ≠ 107 ∨ b2 ≠ 0; · rw [ite_eq_left hb1] at h12 ⊢; exact ⟨rfl, h12⟩
  rw [ite_eq_right hb1] at h12 ⊢
  refine lkCps_mono hPM (hP h12) fun ⟨ps0, ⟨⟩⟩ m13 ⟨hm13, h13⟩ => ?_
  subst hm13; dsimp only at h13 ⊢
  by_cases hps0 : ps0 = 0#32; · rw [ite_eq_left hps0] at h13 ⊢; exact ⟨rfl, h13⟩
  rw [ite_eq_right hps0] at h13 ⊢
  refine lkCps_mono hTM (hT h13) fun ⟨ts0, ⟨⟩⟩ m14 ⟨hm14, h14⟩ => ?_
  subst hm14; dsimp only at h14 ⊢
  by_cases hts0 : ts0 ≠ 249#32; · rw [ite_eq_left hts0] at h14 ⊢; exact ⟨rfl, h14⟩
  rw [ite_eq_right hts0] at h14 ⊢
  rcases h14 with ⟨sz0, Rsz0, hmSz0, h15⟩; refine ⟨sz0, Rsz0, hmSz0, ?_⟩
  by_cases hsz0 : sz0 ≠ 10#64; · rw [ite_eq_left hsz0] at h15 ⊢; exact ⟨rfl, h15⟩
  rw [ite_eq_right hsz0] at h15 ⊢
  rcases h15 with ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, Rb0, hmB0, h16⟩
  refine ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, Rb0, hmB0, ?_⟩
  by_cases hc0 : c0 ≠ 66 ∨ c1 ≠ 121 ∨ c2 ≠ 116 ∨ c3 ≠ 101 ∨ c4 ≠ 65 ∨ c5 ≠ 114 ∨
      c6 ≠ 114 ∨ c7 ≠ 97 ∨ c8 ≠ 121 ∨ c9 ≠ 0
  · rw [ite_eq_left hc0] at h16 ⊢; exact ⟨rfl, h16⟩
  · rw [ite_eq_right hc0] at h16 ⊢; exact ⟨rfl, h16⟩

private theorem kh_isBaMkName_mono (ro : RoState) :
    SpecMono (lkSfV2IsBaMkNameSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoCtorGetSpec) :=
  lkSfV2IsBaMkNameSpec_mono ro (fun _ _ _ _ _ _ h hi => hi _ _ h)
    (fun _ _ _ _ _ _ h hi => by
      rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b, c, d, e, f⟩
      · exact Or.inl ⟨a, hi _ _ b⟩
      · exact Or.inr (Or.inl ⟨a, hi _ _ b⟩)
      · exact Or.inr (Or.inr ⟨a, b, c, d, e, hi _ _ f⟩))
    (fun _ _ _ _ _ _ ⟨v, R, hm, hk⟩ hi => ⟨v, R, hm, hi _ _ hk⟩)

private theorem kh_nb5_exec_sound
    {semL2P : Env → Env} {stepCostP minFloorP maxBP : Nat} {semAtP : Env → Nat → Env}
    (apiP : SfL2BudgetApi semL2P lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ : CodeSpecEnv)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ p a b xs m Q X)
    {rt pool envP envVer hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev csH pExec wctx e e1P e2P e3P e4P aSymP aWP proofE b0N b1N
      baMkNm mvEnv mvEnvVer ngPfx ngIdx : BitVec 64}
    {wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64} {inHook uc pi cpi : BitVec 32}
    {hits misses rej t2 t3 t4 t5 t6 u8 u9 u10 u11 u12 nbMrd nbFl nbRsv : BitVec 64}
    {t0 t1 : BitVec 32}
    {lkenv : LkEnv} {R_env R_loc0 R_ext R R_pin : BitVec 64 → Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {exBag rest : Bag}
    {rawBase A_ext A rawOuter : AllocMap} {tcCs : SfTcCaches}
    {pfxNm evNm : LkName} {H : LkHeapMap} {symBs : List UInt8}
    {b0 b1 : ByteArray} {workCap n0 n1 : Nat} {eE proofExpr : LkExpr}
    {mEnv mEnv2 mF0 mW0 m3 : Mem 64} {F_outer F_rest : Mem 64 → Prop} {Q : Post [i64]}
    (hBP : minFloorP + tcMemSafeDagConst 0 * 129 * stepCostP ≤ maxBP)
    (hrt0 : rt ≠ 0#64) (htc0 : tcSt ≠ 0#64) (hcs0 : csH ≠ 0#64) (hba0 : baMkNm ≠ 0#64)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hPinsMatch : LkEnvPinsMatch lkenv mvM.pins)
    (hEvEq : mvM.evalWpName = some evNm)
    (hSymMatch : UnivV2AccelSoundBase.V2SymMatchesBin symBs bvSolveVerifiedBin)
    (heEq : eE = lkMkAppSpine (.const evNm [])
      [.lit (.strVal symBs), UnivV2AccelSoundBase.lkV2BaMkApp (.lit (.natVal n0)),
       UnivV2AccelSoundBase.lkV2BaMkApp (.lit (.natVal n1)), .lit (.natVal workCap), proofExpr])
    (hGrE : lkDataIsGround eE.data = true) (hGrPrf : lkDataIsGround proofExpr.data = true)
    (hfit : b0.size + b1.size + workCap ≤ qbe3MaxBytes)
    (hwLe : workCap ≤ bvSolveVerifiedBin.maxWorkCap)
    (hb0L : LiveNatIn H b0N n0) (hb1L : LiveNatIn H b1N n1)
    (hRb0 : HeapReach H (rcSupp (fun q => R_loc0 q + rcFull R_env R q)) b0N)
    (hRb1 : HeapReach H (rcSupp (fun q => R_loc0 q + rcFull R_env R q)) b1N)
    (hEnc0 : Native.NatBytes.encodeBytesU8 b0.data.toList = n0)
    (hEnc1 : Native.NatBytes.encodeBytesU8 b1.data.toList = n1)
    (hSymL : LiveExprIn H aSymP (.lit (.strVal symBs)))
    (hRSym : HeapReach H (rcSupp (fun q => R_loc0 q + rcFull R_env R q)) aSymP)
    (hWL : LiveExprIn H aWP (.lit (.natVal workCap)))
    (hRW : HeapReach H (rcSupp (fun q => R_loc0 q + rcFull R_env R q)) aWP)
    (hPrfL : LiveExprIn H proofE proofExpr)
    (hRPrf : HeapReach H (rcSupp (fun q => R_loc0 q + rcFull R_env R q)) proofE)
    (hBaL : LiveNameIn H baMkNm UnivV2AccelSoundBase.lkV2BaMkName) (hBaRest : 0 < rest baMkNm)
    (hct0 : LkTwoZoneCtor H LkPersistMap.empty e 5 [e1P, proofE] (scalarToBytes i64 eE.data))
    (hct1 : ∃ s1, LkTwoZoneCtor H LkPersistMap.empty e1P 5 [e2P, aWP] s1)
    (hct2 : ∃ s2 b1p, LkTwoZoneCtor H LkPersistMap.empty e2P 5 [e3P, b1p] s2)
    (hct3 : ∃ s3 b0p, LkTwoZoneCtor H LkPersistMap.empty e3P 5 [e4P, b0p] s3)
    (hct4 : ∃ s4 hd, LkTwoZoneCtor H LkPersistMap.empty e4P 5 [hd, aSymP] s4)
    (hFrO : LkExtFramed rawOuter F_outer)
    (hMpzClRest : LkMpzAllocClosedOn H (rcSupp rest))
    (hRextEq : R_ext = bagAdd exBag
      (bagAdd (fun p => rcUnit 1#64 p + sfTcCachesMapRc tcCs p + R_pin p + rcUnit ngPfx p) rest))
    (hAextEq : A_ext = allocMapUnion tcCs.bufLive rawOuter)
    (hCsWf : SfMemSafeCachesWf H R_pin tcCs)
    (hNgL : LiveNameIn H ngPfx pfxNm) (hNgIdx : ngIdx.toNat ≤ 0xFFFFFFFF)
    (hCsDen : csH ≠ 0#64 → ∃ shE : LkExpr, lkDecodeModel.den (H, AllocMap.empty) csH (.expr shE))
    (hRootsIn : SfModeVRootsIn rsl ev 0#64 0#64 0#64 csH pes rest)
    (hDisjCO : ∀ p, tcCs.bufLive p = none ∨ rawOuter p = none)
    (hDisjBE : ∀ p, rawBase p = none ∨ A_ext p = none) (hDisjEA : ∀ p, A_ext p = none ∨ A p = none)
    (hmW0 : TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
      uc pi cpi cenv cver mW0) (hmF0 : F_rest mF0)
    (hmOrigWF : (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
      uc pi cpi cenv cver ⋆ Eq mEnv ⋆ F_rest) (mW0.union (mEnv.union mF0)))
    (hFrRest : LkExtFramed (allocMapUnion rawBase A)
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆ F_rest))
    (hmEnv2 : lkEnvLiveMemVerCov H R_env envP envVer lkenv mEnv2)
    (hCache2 : lkEnvCovPinsCacheSound lkenv envP pins np pes mvM.pins mEnv2)
    (hEnvDom2 : ∀ q, q ∈ mEnv → q ∈ mEnv2)
    (hAlg : LkAlgHeapInvLe 0 H (fun q => (R_loc0 q + R_ext q) + rcFull R_env R q))
    (hMpzR : LkHeapMpzBoundWfOnReach H (rcSupp (fun q => (R_loc0 q + R_ext q) + rcFull R_env R q)))
    (hm3 : (LkTwoZoneExtInv rt H LkPersistMap.empty
        (allocMapUnion rawBase (allocMapUnion A_ext A)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv2 ⋆
      lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
      cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) mvEnv ⋆
      lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ tcCs.mem tcSt ⋆
      cell64 (tcSt + 208#64) mvEnvVer ⋆
      lkSfHookCfgMem hkCfg rsl ev pins np ⋆
      lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
      lkSfModeVCtxMem mctx tcSt hkCfg mvTrig 0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
      lkSfNativeBinTrigMem nbTrig 0#64 b0N b1N (BitVec.ofNat 64 b0.size)
        (BitVec.ofNat 64 b1.size) (BitVec.ofNat 64 workCap) proofE ⋆
      lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
        0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
      lkSfV2AccelCtxMem actx mctx nbCtx ⋆
      SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH [csH] ⋆
      univPinArrayMem pins pes ⋆ F_outer ⋆ Eq mF0) m3)
    (hPackNb : ∀ (w0 w1 w2 w3 w4 w5 w6 mvE' mvV' : BitVec 64)
        (tcCs' : SfTcCaches) (R_pin' : BitVec 64 → Nat) (ngPfx' ngIdx' : BitVec 64)
        (pfxNm' : LkName) (H' : LkHeapMap) (mX : Mem 64) (P_other : Mem 64 → Prop),
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp rest))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkMpzAllocClosedOn H' (rcSupp rest) →
      SfMemSafeCachesWf H' R_pin' tcCs' → LiveNameIn H' ngPfx' pfxNm' →
      ngIdx'.toNat ≤ 0xFFFFFFFF →
      (lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) mvE' ⋆
        lkNameGenMem (tcSt + 24#64) ngPfx' ngIdx' ⋆ tcCs'.mem tcSt ⋆
        cell64 (tcSt + 208#64) mvV' ⋆
        lkSfHookCfgMem hkCfg rsl ev pins np ⋆
        lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
        lkSfModeVCtxMem mctx tcSt hkCfg mvTrig 0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
        lkSfNativeBinTrigMem nbTrig w0 w1 w2 w3 w4 w5 w6 ⋆
        lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
          0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
        lkSfV2AccelCtxMem actx mctx nbCtx ⋆
        SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH [csH] ⋆
        univPinArrayMem pins pes ⋆ F_outer ⋆ Eq mF0 ⋆ P_other) mX →
      ∃ mExt',
        SfV2KissatSoundExtInv ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
          pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer inHook H'
          (bagAdd exBag (bagAdd (fun p => rcUnit 1#64 p + sfTcCachesMapRc tcCs' p + R_pin' p +
            rcUnit ngPfx' p) rest))
          (allocMapUnion tcCs'.bufLive rawOuter) mExt' ∧
        (Eq mExt' ⋆ F_rest ⋆ P_other) mX)
    (hRetZero : ∀ w0 w1 w2 w3 w4 w5 w6 mvE' mvV' (werr' : BitVec 32) (H' : LkHeapMap)
        (cs' : SfTcCaches) (R_pin' : BitVec 64 → Nat) (ngPfx' ngIdx' : BitVec 64)
        (pfxNm' : LkName) (mEnv' mX : Mem 64),
      let R_tc' := fun p => rcUnit 1#64 p + sfTcCachesMapRc cs' p + R_pin' p + rcUnit ngPfx' p
      let R_ext' := bagAdd exBag (bagAdd R_tc' rest)
      let A_ext' := allocMapUnion cs'.bufLive rawOuter
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp (fun q => R_loc0 q + rcFull R_env R q)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp rest))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkMpzAllocClosedOn H' (rcSupp rest) →
      LkAlgHeapInvLe 0 H' (fun q => (R_loc0 q + R_ext' q) + rcFull R_env R q) →
      LkHeapMpzBoundWfOnReach H' (rcSupp (fun q => (R_loc0 q + R_ext' q) + rcFull R_env R q)) →
      SfMemSafeCachesWf H' R_pin' cs' → LiveNameIn H' ngPfx' pfxNm' → ngIdx'.toNat ≤ 0xFFFFFFFF →
      lkEnvLiveMemVerCov H' R_env envP envVer lkenv mEnv' →
      lkEnvCovPinsCacheSound lkenv envP pins np pes mvM.pins mEnv' →
      (∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnv') →
      (∀ p, rawBase p = none ∨ A_ext' p = none) →
      (∀ p, A_ext' p = none ∨ A p = none) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty (allocMapUnion rawBase (allocMapUnion A_ext' A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆ Eq mEnv' ⋆
        lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) mvE' ⋆
        lkNameGenMem (tcSt + 24#64) ngPfx' ngIdx' ⋆ cs'.mem tcSt ⋆
        cell64 (tcSt + 208#64) mvV' ⋆
        lkSfHookCfgMem hkCfg rsl ev pins np ⋆
        lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
        lkSfModeVCtxMem mctx tcSt hkCfg mvTrig 0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
        lkSfNativeBinTrigMem nbTrig w0 w1 w2 w3 w4 w5 w6 ⋆
        lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
          0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
        lkSfV2AccelCtxMem actx mctx nbCtx ⋆
        SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH [csH] ⋆
        univPinArrayMem pins pes ⋆ F_outer ⋆ Eq mF0) mX → Q (0#64, ()) mX)
    (hOut : ∀ (res : BitVec 64) (werr' : BitVec 32) (H' : LkHeapMap) (R_ext' : BitVec 64 → Nat)
        (A_ext' : AllocMap) (mEnv' mExt' m' : Mem 64),
      let R_tot' := fun q => (R_loc0 q + R_ext' q) +
        rcFull R_env (if res = 0#64 then R else rcAdd1 R res) q
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H)
          (rcSupp (fun q => R_loc0 q + rcFull R_env R q)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkAlgHeapInvLe 0 H' R_tot' → LkHeapMpzBoundWfOnReach H' (rcSupp R_tot') →
      SfV2KissatSoundExtInv ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
        pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer inHook H'
        R_ext' A_ext' mExt' →
      lkEnvLiveMemVerCov H' R_env envP envVer lkenv mEnv' →
      lkEnvCovPinsCacheSound lkenv envP pins np pes mvM.pins mEnv' →
      (∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnv') →
      (∀ p, rawBase p = none ∨ A_ext' p = none) →
      (∀ p, A_ext' p = none ∨ A p = none) →
      (werr' ≠ 0#32 → res = 0#64) →
      (res ≠ 0#64 → V2KissatLiveNb5Hit lkenv mvM H' eE res) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty
          (allocMapUnion rawBase (allocMapUnion A_ext' A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆ Eq mEnv' ⋆ Eq mExt' ⋆ F_rest) m' → Q (res, ()) m') :
    let S_ml := lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec
    let S_bn := lkSfNbMkAppBorrowedNatSpec lkIncSpec S_ml lkExprMkAppExtSpec
    let S_fp := lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
      (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec
    let S_ver := lkSfV2NbVerifyExpTySpec S_fp (lkSfSyncCtxEnvSpec v2TcClearCachesSpec)
      c0MheapMallocSpec c0MheapFreeSpec lkTcInitSpec lkTcDestroyExtCoreSpec
      (semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check" [i64, i64, i64] [i64])
      (semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq" [i64, i64, i64] [i32])
      lkDecExtCoreSpec
    let S_chk5 := lkSfV2Nb5CheckProofSpec lkRoCtorGetSpec lkIncSpec lkExprMkConstExtSpec S_bn
      lkExprMkAppExtSpec lkDecExtCoreSpec S_ver
    let S_run5 := lkSfV2Nb5RunBinSpec ro Ψ
      (lkSfNbAllocCopyBufSpec c0MheapMallocSpec c0MheapFreeSpec lkRoSizedBytesCopySafeSpec)
      (lkSfNbAllocZeroWorkSpec c0MheapMallocSpec lkSfNbZeroBytesSpec) c0MheapFreeSpec
      lkNatFromU64Spec S_ml
    lkCps S_chk5 (rt, wctx, nbCtx, e, baMkNm, ())
      (fun (prfOk, ()) m4 =>
        if prfOk = 0#32 then Q (0#64, ()) m4
        else lkCps S_run5 (rt, wctx, nbCtx, ()) Q m4) m3 := by
  let R_tc0 : BitVec 64 → Nat :=
    fun p => rcUnit 1#64 p + sfTcCachesMapRc tcCs p + R_pin p + rcUnit ngPfx p
  let R_keep : BitVec 64 → Nat := fun q => R_loc0 q + exBag q + rest q + R q
  have hBagEq : (fun q => (R_loc0 q + R_ext q) + rcFull R_env R q) =
      (fun p => R_tc0 p + rcFull R_env R_keep p) := by
    funext q; dsimp only [R_tc0, R_keep]; rw [hRextEq]; simp only [bagAdd, rcFull]; omega
  have hFrRest2 : LkExtFramed (allocMapUnion rawBase A)
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv2 ⋆ Eq mF0) := fun q c hq mx hmx =>
    plug_fr_replace_env (P := TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL
        dcE dcC dcL fuel0 0#32 uc pi cpi cenv cver ⋆ Eq mF0)
      (fun q' c' hq' mx' hmx' => hFrRest q' c' hq' mx'
        (sep_mono (P := Eq mF0) (fun _ hx => hx ▸ hmF0)
          (by fperm hmx' : (Eq mF0 ⋆ (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL
            dcE dcC dcL fuel0 0#32 uc pi cpi cenv cver ⋆ Eq mEnv)) mx') |> fun h => by fperm h))
      hEnvDom2 q c hq mx (by fperm hmx)
  let F_ext5 : Mem 64 → Prop :=
    lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
    lkSfHookCfgMem hkCfg rsl ev pins np ⋆
    lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
    lkSfModeVCtxMem mctx tcSt hkCfg mvTrig 0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
    lkSfNativeBinTrigMem nbTrig 0#64 b0N b1N (BitVec.ofNat 64 b0.size)
      (BitVec.ofNat 64 b1.size) (BitVec.ofNat 64 workCap) proofE ⋆
    lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
      0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
    lkSfV2AccelCtxMem actx mctx nbCtx ⋆
    SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH [csH] ⋆
    univPinArrayMem pins pes ⋆ F_outer
  have hFrO5 : ∀ q c, rawOuter q = some c → q = tcSt ∨ ∀ mx, F_ext5 mx → q ∈ mx :=
    fun q c hq => Or.inr fun mx hmx => by
      obtain ⟨m1, _, hu, _, h1, _⟩ := sep_iff.mp (by dsimp only [F_ext5] at hmx; fperm hmx :
        (F_outer ⋆ _) mx)
      rw [← hu]; exact plug_mem_union_iff.mpr (Or.inl (hFrO q c hq m1 h1))
  obtain ⟨shE, ⟨_, hShL⟩⟩ := hCsDen hcs0
  have hSubK : ∀ q, 0 < R_loc0 q + rcFull R_env R q → 0 < R_env q + R_keep q := fun q hq => by
    dsimp only [R_keep]; unfold rcFull at hq; omega
  have hSubRestK : ∀ q, 0 < rest q → 0 < R_env q + R_keep q := fun q hq => by
    dsimp only [R_keep]; omega
  have hCsRestPos : 0 < rest csH := hRootsIn csH (by
    unfold sfModeVRootsBag bagOfOpt bagAdd bagSingle; rw [ite_eq_right hcs0]; simp; omega)
  refine v2Drv_nb5CheckProof_mr128 apiP ro (eE := eE) hBP hrt0 htc0 hcs0 hba0 hRecAr
    (hAextEq ▸ hDisjBE) (hAextEq ▸ hDisjEA) hDisjCO hFrO5 hFrRest2
    (by dsimp only; rw [← hBagEq]; exact hAlg) (by dsimp only; rw [← hBagEq]; exact hMpzR)
    hmEnv2 hCsWf hNgL hNgIdx hShL (TwoZoneReach.root (hSubRestK _ hCsRestPos))
    hBaL (TwoZoneReach.root (hSubRestK _ hBaRest))
    hSymL (heapReach_mono_root hSubK _ hRSym) hWL (heapReach_mono_root hSubK _ hRW)
    hPrfL (heapReach_mono_root hSubK _ hRPrf)
    hb0L (heapReach_mono_root hSubK _ hRb0) hb1L (heapReach_mono_root hSubK _ hRb1)
    hct0 hct1 hct2 hct3 hct4
    (fun mx hmx => ⟨lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
        lkSfHookCfgMem hkCfg rsl ev pins np ⋆
        lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
        lkSfModeVCtxMem mctx tcSt hkCfg mvTrig 0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
        cell64 (nbTrig + 24#64) (BitVec.ofNat 64 b0.size) ⋆
        cell64 (nbTrig + 32#64) (BitVec.ofNat 64 b1.size) ⋆
        cell64 (nbTrig + 40#64) (BitVec.ofNat 64 workCap) ⋆
        cell64 (nbCtx + 8#64) pins ⋆ cell64 (nbCtx + 16#64) np ⋆
        cell64 (nbCtx + 24#64) tbl ⋆ cell64 (nbCtx + 32#64) 1#64 ⋆
        cell64 (nbCtx + 56#64) 0#64 ⋆ cell64 (nbCtx + 64#64) 0#64 ⋆
        cell64 (nbCtx + 72#64) 0#64 ⋆ cell64 (nbCtx + 80#64) nbMrd ⋆
        cell64 (nbCtx + 88#64) nbFl ⋆ cell64 (nbCtx + 96#64) nbRsv ⋆
        lkSfV2AccelCtxMem actx mctx nbCtx ⋆ SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆
        univPinArrayMem pins pes ⋆ F_outer,
      by dsimp only [F_ext5] at hmx
         unfold lkSfNativeBinCtxMem lkSfNativeBinTrigMem at hmx
         simp only [array64, sep_emp] at hmx; fperm hmx⟩)
    (by dsimp only [F_ext5]; rw [← hAextEq]; fperm hm3)
    fun prfOk werr4 mvE4 mvV4 H4 cs4 R_pin4 ngPfx4 ngIdx4 pfxNm4 mEnv4 m4
      hle04 _ hSt4 hB4 hCs4 hNg4 hNgI4 hmEnv4 hEqE4 hDomE4 hDBE4 hDEA4 hPrfWerr hm4 => ?_
  dsimp only
  let R_tc4 : BitVec 64 → Nat :=
    fun p => rcUnit 1#64 p + sfTcCachesMapRc cs4 p + R_pin4 p + rcUnit ngPfx4 p
  let R_ext4 : BitVec 64 → Nat := bagAdd exBag (bagAdd R_tc4 rest)
  let A_ext4 : AllocMap := allocMapUnion cs4.bufLive rawOuter
  let R_tot4 : BitVec 64 → Nat := fun q => (R_loc0 q + R_ext4 q) + rcFull R_env R q
  have hBagEq4 : (fun p => R_tc4 p + rcFull R_env R_keep p) = R_tot4 := by
    funext q; dsimp only [R_tot4, R_ext4, R_keep, R_tc4]; simp only [bagAdd, rcFull]; omega
  dsimp only at hSt4 hB4; rw [hBagEq4] at hSt4 hB4
  have hleMask04 : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H)
      (rcSupp (fun q => R_loc0 q + rcFull R_env R q)))
      (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H4) :=
    hle04.anti (heapReach_mono_root hSubK)
  have hleRestMask04 : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp rest))
      (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H4) :=
    hle04.anti (heapReach_mono_root hSubRestK)
  have hCache4 : lkEnvCovPinsCacheSound lkenv envP pins np pes mvM.pins mEnv4 := fun qi up _ _
      hmQ hmU h1 h2 hc hu => by
    have hE' : mEnv4 = mEnv2 := hEqE4
    subst hE'
    exact hCache2 qi up _ _ (by fperm hmQ) (by fperm hmU) h1 h2 hc hu
  have hDomE04 : ∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnv4 :=
    fun q c hqc hq => hDomE4 q c hqc (hEnvDom2 q hq)
  by_cases hpo : prfOk = 0#32
  · rw [ite_eq_left hpo]
    exact hRetZero 0#64 b0N b1N (BitVec.ofNat 64 b0.size) (BitVec.ofNat 64 b1.size)
      (BitVec.ofNat 64 workCap) proofE mvE4 mvV4 werr4 H4 cs4 R_pin4 ngPfx4 ngIdx4 pfxNm4 mEnv4 m4
      hleMask04 hleRestMask04 (plug_lkMpzAllocClosedOn_mono_mask hleRestMask04 hMpzClRest) hSt4 hB4
      hCs4 hNg4 hNgI4 hmEnv4 hCache4 hDomE04 hDBE4 hDEA4 (by dsimp only [F_ext5] at hm4; fperm hm4)
  rw [ite_eq_right hpo]
  have hw40 : werr4 = 0#32 := hPrfWerr hpo; subst hw40
  have hb0_4 : LiveNatIn H4 b0N n0 := plug_liveNatIn_mono_on_mask hleMask04 hRb0 hb0L
  have hb1_4 : LiveNatIn H4 b1N n1 := plug_liveNatIn_mono_on_mask hleMask04 hRb1 hb1L
  obtain ⟨fnPtr4, F_tbl4, hAddr4, hm4Tbl, hRepTbl4⟩ := kh_table_split_one_exact
    (by dsimp only [F_ext5] at hm4; fperm hm4 :
      (SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆ _) m4)
  have hFr4 : LkExtFramed (allocMapUnion rawBase (allocMapUnion A_ext4 A))
      (cell64 (tbl + 0#64 * 40#64 + 16#64) fnPtr4 ⋆ cell64 (nbCtx + 40#64) nbTrig ⋆
       cell64 (nbCtx + 24#64) tbl ⋆ cell64 nbTrig 0#64 ⋆
       cell64 (nbTrig + 8#64) b0N ⋆ cell64 (nbTrig + 16#64) b1N ⋆
       cell64 (nbTrig + 24#64) (BitVec.ofNat 64 b0.size) ⋆
       cell64 (nbTrig + 32#64) (BitVec.ofNat 64 b1.size) ⋆
       cell64 (nbTrig + 40#64) (BitVec.ofNat 64 workCap) ⋆
       (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
          uc pi cpi cenv cver ⋆ Eq mEnv4 ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) mvE4 ⋆
        lkNameGenMem (tcSt + 24#64) ngPfx4 ngIdx4 ⋆ cs4.mem tcSt ⋆
        cell64 (tcSt + 208#64) mvV4 ⋆
        lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
        lkSfHookCfgMem hkCfg rsl ev pins np ⋆
        lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
        lkSfModeVCtxMem mctx tcSt hkCfg mvTrig 0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
        cell64 (nbTrig + 48#64) proofE ⋆
        cell64 nbCtx tcSt ⋆ cell64 (nbCtx + 8#64) pins ⋆ cell64 (nbCtx + 16#64) np ⋆
        cell64 (nbCtx + 32#64) 1#64 ⋆ cell64 (nbCtx + 48#64) singH ⋆
        cell64 (nbCtx + 56#64) 0#64 ⋆ cell64 (nbCtx + 64#64) 0#64 ⋆
        cell64 (nbCtx + 72#64) 0#64 ⋆ cell64 (nbCtx + 80#64) nbMrd ⋆
        cell64 (nbCtx + 88#64) nbFl ⋆ cell64 (nbCtx + 96#64) nbRsv ⋆
        lkSfV2AccelCtxMem actx mctx nbCtx ⋆ F_tbl4 ⋆ array64 singH [csH] ⋆
        univPinArrayMem pins pes ⋆ F_outer ⋆ Eq mF0)) := by
    intro q c hq mx hmx; unfold allocMapUnion at hq
    cases hr : rawBase q with
    | some cr =>
      have hOld := hFrRest q cr (by unfold allocMapUnion; rw [hr]) _ hmOrigWF
      rcases plug_mem_union_iff.mp hOld with hqW | hqEF
      · obtain ⟨mW', _, huW', _, hmW', _⟩ := sep_iff.mp (by fperm hmx :
          (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
            uc pi cpi cenv cver ⋆ _) mx)
        rw [← huW', plug_whnfCtx_det hmW' hmW0]; exact plug_mem_union_iff.mpr (Or.inl hqW)
      · rcases plug_mem_union_iff.mp hqEF with hqE | hqF
        · obtain ⟨mE', _, huE', _, hmE', _⟩ := sep_iff.mp (by fperm hmx : (Eq mEnv4 ⋆ _) mx)
          subst hmE'; rw [← huE']
          exact plug_mem_union_iff.mpr (Or.inl (hDomE04 q cr (by simp [allocMapUnion, hr]) hqE))
        · obtain ⟨mF', _, huF', _, hmF', _⟩ := sep_iff.mp (by fperm hmx : (Eq mF0 ⋆ _) mx)
          subst hmF'; rw [← huF']; exact plug_mem_union_iff.mpr (Or.inl hqF)
    | none =>
      rw [hr] at hq
      cases hae : A_ext4 q with
      | some cae =>
        dsimp only [A_ext4] at hae; unfold allocMapUnion at hae
        cases hcs : cs4.bufLive q with
        | some ccs =>
          obtain ⟨m1, _, hu, _, h1, _⟩ := sep_iff.mp (by fperm hmx : (cs4.mem tcSt ⋆ _) mx)
          rw [← hu]
          exact plug_mem_union_iff.mpr (Or.inl
            (sfMemSafeCachesWf_extFramed (st := tcSt) hCs4 q ccs hcs m1 h1))
        | none =>
          rw [hcs] at hae
          obtain ⟨m1, _, hu, _, h1, _⟩ := sep_iff.mp (by fperm hmx : (F_outer ⋆ _) mx)
          rw [← hu]; exact plug_mem_union_iff.mpr (Or.inl (hFrO q cae hae m1 h1))
      | none =>
        rw [hae] at hq
        have hOld := hFrRest q c (by unfold allocMapUnion; rw [hr, hq]) _ hmOrigWF
        rcases plug_mem_union_iff.mp hOld with hqW | hqEF
        · obtain ⟨mW', _, huW', _, hmW', _⟩ := sep_iff.mp (by fperm hmx :
            (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
              uc pi cpi cenv cver ⋆ _) mx)
          rw [← huW', plug_whnfCtx_det hmW' hmW0]
          exact plug_mem_union_iff.mpr (Or.inl hqW)
        · rcases plug_mem_union_iff.mp hqEF with hqE | hqF
          · obtain ⟨mE', _, huE', _, hmE', _⟩ := sep_iff.mp (by fperm hmx : (Eq mEnv4 ⋆ _) mx)
            subst hmE'; rw [← huE']
            exact plug_mem_union_iff.mpr
              (Or.inl (hDomE04 q c (by simp [allocMapUnion, hr, hq]) hqE))
          · obtain ⟨mF', _, huF', _, hmF', _⟩ := sep_iff.mp (by fperm hmx : (Eq mF0 ⋆ _) mx)
            subst hmF'; rw [← huF']; exact plug_mem_union_iff.mpr (Or.inl hqF)
  refine v2Kissat_nb5RunBin_sound hΨNb hAddr4 hfit hwLe hSt4 hB4 hFr4 hb0_4 hb1_4 hEnc0 hEnc1
    (by unfold lkSfNativeBinCtxMem lkSfNativeBinTrigMem at hm4Tbl; fperm hm4Tbl)
    (fun H5 v0' v1' m5 hle45 hSt5 hB5 hm5 => by
      refine ⟨0#32, _, by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hm5; fperm hm5,
        fun m6 hm6 => ?_⟩
      have hm6T := hRepTbl4 m6 _ (by fperm hm6)
      have hleRestMask05 := plug_heapLeOn_trans hleRestMask04
        ((lkHeapLeOn_mask (hle45.anti (heapReach_mono_root fun q hq => by
          simp only [rcSupp, R_tot4, R_ext4, bagAdd] at hq ⊢; omega))).anti
          fun _ h => heapReach_mask_iff.mp h)
      have hleEnv45 : LkHeapLeOn (HeapReach H4 (rcSupp R_env)) H4 H5 :=
        hle45.anti (heapReach_mono_root fun q hq => by
          simp only [rcSupp, R_tot4, rcFull] at hq ⊢; omega)
      have hmEnv5 := lkEnvLiveMemVerCov_mono_on hSt4.2.1 (fun q hq => hSt4.2.2.2.2.2.2.2 q (by
        simp only [rcSupp, R_tot4, rcFull] at hq ⊢; omega)) hleEnv45 hmEnv4
      have hCs5 := sfMemSafeCachesWf_mono_on hSt4.2.1 (fun q hq => hSt4.2.2.2.2.2.2.2 q (by
        simp only [rcSupp, R_tot4, R_ext4, R_tc4, bagAdd] at hq ⊢; omega))
        (hle45.anti (heapReach_mono_root fun q hq => by
          simp only [rcSupp, R_tot4, R_ext4, R_tc4, bagAdd] at hq ⊢; omega)) hCs4
      have hNg5 := liveNameIn_mono_on hle45 (heapClosed_reach H4 _) (TwoZoneReach.root (by
        simp only [rcSupp, R_tot4, R_ext4, R_tc4, bagAdd, rcUnit]; simp; omega)) hNg4
      have hleMask05 : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H)
          (rcSupp (fun q => R_loc0 q + rcFull R_env R q)))
          (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H5) :=
        plug_heapLeOn_trans hleMask04
          ((lkHeapLeOn_mask (hle45.anti (heapReach_mono_root fun q hq => by
            simp only [rcSupp, R_tot4] at hq ⊢; omega))).anti fun _ h => heapReach_mask_iff.mp h)
      exact hRetZero 0#64 b0N b1N v0' v1' (BitVec.ofNat 64 workCap) proofE mvE4 mvV4 1#32 H5 cs4
        R_pin4 ngPfx4 ngIdx4 pfxNm4 mEnv4 m6 hleMask05 hleRestMask05
        (plug_lkMpzAllocClosedOn_mono_mask hleRestMask05 hMpzClRest) hSt5 hB5 hCs5 hNg5 hNgI4 hmEnv5
        hCache4 hDomE04 hDBE4 hDEA4
        (by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem lkSfNativeBinCtxMem lkSfNativeBinTrigMem
            fperm hm6T))
    (fun outE H5 m5 hwp hout0 hle45 hSt5 hB5 houtL houtLC houtG hsi hUniq hUnsat hSat hm5 => by
      have hm5T := hRepTbl4 m5 _ (by fperm hm5)
      have hleRestMask05 := plug_heapLeOn_trans hleRestMask04
        ((lkHeapLeOn_mask (hle45.anti (heapReach_mono_root fun q hq => by
          simp only [rcSupp, R_tot4, R_ext4, bagAdd] at hq ⊢; omega))).anti
          fun _ h => heapReach_mask_iff.mp h)
      have hleEnv45 : LkHeapLeOn (HeapReach H4 (rcSupp R_env)) H4 H5 :=
        hle45.anti (heapReach_mono_root fun q hq => by
          simp only [rcSupp, R_tot4, rcFull] at hq ⊢; omega)
      have hmEnv5 := lkEnvLiveMemVerCov_mono_on hSt4.2.1 (fun q hq => hSt4.2.2.2.2.2.2.2 q (by
        simp only [rcSupp, R_tot4, rcFull] at hq ⊢; omega)) hleEnv45 hmEnv4
      have hCs5 := sfMemSafeCachesWf_mono_on hSt4.2.1 (fun q hq => hSt4.2.2.2.2.2.2.2 q (by
        simp only [rcSupp, R_tot4, R_ext4, R_tc4, bagAdd] at hq ⊢; omega))
        (hle45.anti (heapReach_mono_root fun q hq => by
          simp only [rcSupp, R_tot4, R_ext4, R_tc4, bagAdd] at hq ⊢; omega)) hCs4
      have hNg5 := liveNameIn_mono_on hle45 (heapClosed_reach H4 _) (TwoZoneReach.root (by
        simp only [rcSupp, R_tot4, R_ext4, R_tc4, bagAdd, rcUnit]; simp; omega)) hNg4
      have hleMask05 : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H)
          (rcSupp (fun q => R_loc0 q + rcFull R_env R q)))
          (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H5) :=
        plug_heapLeOn_trans hleMask04
          ((lkHeapLeOn_mask (hle45.anti (heapReach_mono_root fun q hq => by
            simp only [rcSupp, R_tot4] at hq ⊢; omega))).anti fun _ h => heapReach_mask_iff.mp h)
      have hEq5 : rcAdd1 R_tot4 outE =
          (fun q => (R_loc0 q + R_ext4 q) +
            rcFull R_env (if outE = 0#64 then R else rcAdd1 R outE) q) := by
        rw [ite_eq_right hout0]; funext q; dsimp only [R_tot4]; simp only [rcAdd1, rcFull]; omega
      rw [hEq5] at hSt5 hB5
      obtain ⟨mExt5, hP5, hmE5⟩ := hPackNb 0#64 b0N b1N (BitVec.ofNat 64 b0.size)
        (BitVec.ofNat 64 b1.size) (BitVec.ofNat 64 workCap) proofE mvE4 mvV4 cs4 R_pin4 ngPfx4
        ngIdx4 pfxNm4 H5 m5 _ hleRestMask05
        (plug_lkMpzAllocClosedOn_mono_mask hleRestMask05 hMpzClRest) hCs5 hNg5 hNgI4
        (by unfold lkSfNativeBinCtxMem lkSfNativeBinTrigMem; fperm hm5T)
      exact hOut outE 0#32 H5 R_ext4 A_ext4 mEnv4 mExt5 m5 hleMask05 hSt5 hB5 hP5 hmEnv5
        hCache4 hDomE04 hDBE4 hDEA4 (fun h => absurd rfl h)
        (fun _ => ⟨hPinsMatch, evNm, symBs, b0, b1, workCap, proofExpr, hwp, hEvEq, hSymMatch,
          by rwa [hEnc0, hEnc1], hfit, hGrE, hGrPrf, houtL, houtLC, houtG, hsi, hUniq, hUnsat,
          hSat⟩) (by fperm hmE5))

/-! ## 3. ZERO-`hΓ₀` Tier-2 & 3-Tier Compiled `lk_sf_v2_accel_cb` Live Dynamic Soundness -/

public section

/-- **ZERO-`hΓ₀` Live Tier-2 (`lk_sf_v2_native_bin5_cb`) Dynamic Soundness
(`v2KissatHit_nb5Cb_live_sound`):**
directly invokes `v2Drv_nb5CheckProof_mr128` over `semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro)`
(ZERO `hΓ₀`!), returning `V2KissatLiveNb5Hit` on every live Kissat hit (`res ≠ 0#64`)! -/
theorem v2KissatHit_nb5Cb_live_sound
    {semL2P : Env → Env} {stepCostP minFloorP maxBP : Nat} {semAtP : Env → Nat → Env}
    (apiP : SfL2BudgetApi semL2P lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ : CodeSpecEnv)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ p a b xs m Q X)
    {rt pool envP envVer hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev csH pExec wctx e : BitVec 64}
    {wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64} {inHook uc pi cpi : BitVec 32}
    {lkenv : LkEnv} {R_env R_loc0 R_ext R : BitVec 64 → Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rest : Bag} {rawBase A_ext A rawOuter : AllocMap}
    {H : LkHeapMap} {eE : LkExpr} {mEnv mExt m : Mem 64}
    {F_outer F_rest : Mem 64 → Prop} {Q : Post [i64]}
    (hBP : minFloorP + tcMemSafeDagConst 0 * 129 * stepCostP ≤ maxBP)
    (hrt0 : rt ≠ 0#64) (hwctx0 : wctx ≠ 0#64) (he0 : e ≠ 0#64)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hPlug : SfV2KissatSoundExtInv ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig
      nbCtx pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer inHook H R_ext
      A_ext mExt)
    (hmEnv : lkEnvLiveMemVerCov H R_env envP envVer lkenv mEnv)
    (hCache : lkEnvCovPinsCacheSound lkenv envP pins np pes mvM.pins mEnv)
    (hDisjBE : ∀ p, rawBase p = none ∨ A_ext p = none)
    (hDisjEA : ∀ p, A_ext p = none ∨ A p = none)
    (hFrRest : LkExtFramed (allocMapUnion rawBase A)
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆ F_rest))
    (hAlg : LkAlgHeapInvLe 0 H (fun q => (R_loc0 q + R_ext q) + rcFull R_env R q))
    (hMpzR : LkHeapMpzBoundWfOnReach H (rcSupp (fun q => (R_loc0 q + R_ext q) + rcFull R_env R q)))
    (hE : LiveExprIn H e eE) (hRE : HeapReach H (rcSupp (fun q => R_loc0 q + rcFull R_env R q)) e)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty
        (allocMapUnion rawBase (allocMapUnion A_ext A)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆ Eq mExt ⋆ F_rest) m)
    (hOut : ∀ (res : BitVec 64) (werr' : BitVec 32) (H' : LkHeapMap) (R_ext' : BitVec 64 → Nat)
        (A_ext' : AllocMap) (mEnv' mExt' m' : Mem 64),
      let R_tot' := fun q => (R_loc0 q + R_ext' q) +
        rcFull R_env (if res = 0#64 then R else rcAdd1 R res) q
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H)
          (rcSupp (fun q => R_loc0 q + rcFull R_env R q)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkAlgHeapInvLe 0 H' R_tot' → LkHeapMpzBoundWfOnReach H' (rcSupp R_tot') →
      SfV2KissatSoundExtInv ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
        pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer inHook H'
        R_ext' A_ext' mExt' →
      lkEnvLiveMemVerCov H' R_env envP envVer lkenv mEnv' →
      lkEnvCovPinsCacheSound lkenv envP pins np pes mvM.pins mEnv' →
      (∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnv') →
      (∀ p, rawBase p = none ∨ A_ext' p = none) →
      (∀ p, A_ext' p = none ∨ A p = none) →
      (werr' ≠ 0#32 → res = 0#64) →
      (res ≠ 0#64 → V2KissatLiveNb5Hit lkenv mvM H' eE res) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty
          (allocMapUnion rawBase (allocMapUnion A_ext' A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆ Eq mEnv' ⋆ Eq mExt' ⋆ F_rest) m' → Q (res, ()) m') :
    let S_ml := lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec
    let S_bn := lkSfNbMkAppBorrowedNatSpec lkIncSpec S_ml lkExprMkAppExtSpec
    let S_fp := lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
      (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec
    let S_ver := lkSfV2NbVerifyExpTySpec S_fp (lkSfSyncCtxEnvSpec v2TcClearCachesSpec)
      c0MheapMallocSpec c0MheapFreeSpec lkTcInitSpec lkTcDestroyExtCoreSpec
      (semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check" [i64, i64, i64] [i64])
      (semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq" [i64, i64, i64] [i32])
      lkDecExtCoreSpec
    let S_isBa := lkSfV2IsBaMkNameSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoCtorGetSpec
    let S_rec5 := lkSfV2Nb5RecognizeSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoExprIsGroundSpec
      lkRoCtorGetSpec Env.ProofsUpstreamBase.lkNameEqSpec
      (lkSfV2Nb5TableFindSpec ro (lkSfNbFindSegStartSpec ro) (lkSfNbStrEqSliceRealSpec ro))
      S_isBa lkRoNatToU64SafeSpec lkRoSizedBytesLenSafeSpec
    let S_chk5 := lkSfV2Nb5CheckProofSpec lkRoCtorGetSpec lkIncSpec lkExprMkConstExtSpec S_bn
      lkExprMkAppExtSpec lkDecExtCoreSpec S_ver
    let S_run5 := lkSfV2Nb5RunBinSpec ro Ψ
      (lkSfNbAllocCopyBufSpec c0MheapMallocSpec c0MheapFreeSpec lkRoSizedBytesCopySafeSpec)
      (lkSfNbAllocZeroWorkSpec c0MheapMallocSpec lkSfNbZeroBytesSpec) c0MheapFreeSpec
      lkNatFromU64Spec S_ml
    lkCps (lkSfV2NativeBin5CbSpec S_rec5 S_isBa lkSfCheckExprStd3Mr128Spec
        lkSfVerifyEnvPinnedRealSpec S_chk5 S_run5)
      (rt, wctx, e, nbCtx, ev, ()) Q m := by
  have hPlugSave := hPlug
  rcases hPlug with ⟨hFrO, hEnvSubRest, hMpzClRest, hNoMd, exBag, hits, misses, rej, mvEnv,
    mvEnvVer, tcCs, R_pin, ngPfx, ngIdx, pfxNm, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv,
    hRextEq, hAextEq, hactx0, htcSt0, hhkCfg0, hmvTrig0, hmctx0, hnbTrig0, hnbCtx0,
    hpins0, hnp1, hnpLe, hpesLen, htbl0, hsing0,
    hCsWf, hNgL, hNgIdx, hMvDen, hCsDen, hRootsIn, hmExtBody⟩
  have henv0 : envP ≠ 0#64 := hmEnv.1.1
  dsimp only [lkCps]; unfold lkSfV2NativeBin5CbSpec; dsimp only
  by_cases hev0 : ev = 0#64
  · rw [ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr hev0))))]
    exact hOut 0#64 0#32 H R_ext A_ext mEnv mExt m (LkHeapLeOn.refl _ _)
      (by rw [ite_eq_left rfl]; exact hAlg) (by rw [ite_eq_left rfl]; exact hMpzR) hPlugSave hmEnv
      hCache (fun _ _ _ hq => hq) hDisjBE hDisjEA (fun _ => rfl) (fun h => absurd rfl h) hm
  rw [ite_eq_right (by rintro (h | h | h | h | h); exact hrt0 h; exact hwctx0 h
                       exact hnbCtx0 h; exact he0 h; exact hev0 h)]
  obtain ⟨evNm, hEvEq, hEvL⟩ : ∃ nm, mvM.evalWpName = some nm ∧ LiveNameIn H ev nm := by
    have hE' := hMvDen.2.1; unfold OptDen at hE'
    cases hEq : mvM.evalWpName with
    | none => rw [hEq] at hE'; exact absurd hE' hev0
    | some nm => rw [hEq] at hE'; exact ⟨nm, rfl, hE'.2.2⟩
  have hmExtLift0 : (LkTwoZoneExtInv rt H LkPersistMap.empty
        (allocMapUnion rawBase (allocMapUnion A_ext A)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆
      lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
      cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) mvEnv ⋆
      lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ tcCs.mem tcSt ⋆
      cell64 (tcSt + 208#64) mvEnvVer ⋆
      lkSfHookCfgMem hkCfg rsl ev pins np ⋆
      lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
      lkSfModeVCtxMem mctx tcSt hkCfg mvTrig 0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
      lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
      lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
        0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
      lkSfV2AccelCtxMem actx mctx nbCtx ⋆
      SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH [csH] ⋆
      univPinArrayMem pins pes ⋆ F_outer ⋆ F_rest) m := by
    have h1 := sep_mono (P := Eq mExt) (fun _ hx => hx ▸ hmExtBody) (by fperm hm : (Eq mExt ⋆ _) m)
    fperm h1
  obtain ⟨mF0, mRemF0, huF0, hdF0, hmF0, hmRemF0⟩ := sep_iff.mp (by fperm hmExtLift0 :
    (F_rest ⋆ _) m)
  obtain ⟨mW0, mRemW0, huW0, hdW0, hmW0, hmRemW0⟩ := sep_iff.mp (by fperm hmRemF0 :
    (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ _) mRemF0)
  have hmOrigWF : (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆ F_rest) (mW0.union (mEnv.union mF0)) := by
    obtain ⟨mE0, _, huE0, _, hEqE0, _⟩ := sep_iff.mp (by fperm hmRemW0 : (Eq mEnv ⋆ _) mRemW0)
    subst hEqE0
    have hdEF : mEnv.inter mF0 = ∅ := plug_mem_disj_of fun k hkE hkF =>
      plug_mem_disj_not_both hdF0 hkF (by
        rw [← huW0, ← huE0]
        exact plug_mem_union_iff.mpr (Or.inr (plug_mem_union_iff.mpr (Or.inl hkE))))
    have hdWEF : mW0.inter (mEnv.union mF0) = ∅ := plug_mem_disj_of fun k hkW hkEF => by
      rcases plug_mem_union_iff.mp hkEF with hkE | hkF
      · exact plug_mem_disj_not_both hdW0 hkW (by
          rw [← huE0]; exact plug_mem_union_iff.mpr (Or.inl hkE))
      · exact plug_mem_disj_not_both hdF0 hkF (by
          rw [← huW0]; exact plug_mem_union_iff.mpr (Or.inl hkW))
    have h1 := sep_iff.mpr ⟨mW0, mEnv.union mF0, rfl, hdWEF, hmW0,
      sep_iff.mpr ⟨mEnv, mF0, rfl, hdEF, rfl, hmF0⟩⟩
    fperm h1
  have hmExtLift : (LkTwoZoneExtInv rt H LkPersistMap.empty
        (allocMapUnion rawBase (allocMapUnion A_ext A)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆
      lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
      cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) mvEnv ⋆
      lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ tcCs.mem tcSt ⋆
      cell64 (tcSt + 208#64) mvEnvVer ⋆
      lkSfHookCfgMem hkCfg rsl ev pins np ⋆
      lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
      lkSfModeVCtxMem mctx tcSt hkCfg mvTrig 0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
      lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
      lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
        0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
      lkSfV2AccelCtxMem actx mctx nbCtx ⋆
      SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH [csH] ⋆
      univPinArrayMem pins pes ⋆ F_outer ⋆ Eq mF0) m := by
    have h1 := sep_iff.mpr ⟨mF0, mRemF0, huF0, hdF0, rfl, hmRemF0⟩; fperm h1
  have hDisjCO : ∀ p, tcCs.bufLive p = none ∨ rawOuter p = none := fun p => by
    obtain ⟨mC, mRestC, _, hdC, hC, hRestC⟩ := sep_iff.mp (by fperm hmExtBody :
      (tcCs.mem tcSt ⋆ (F_outer ⋆ _)) mExt)
    obtain ⟨mO, _, huO, _, hO, _⟩ := sep_iff.mp hRestC
    cases hcs : tcCs.bufLive p with
    | none => exact Or.inl rfl
    | some c1 =>
      cases ho : rawOuter p with
      | none => exact Or.inr rfl
      | some c2 =>
        have h1' := sfMemSafeCachesWf_extFramed (st := tcSt) hCsWf p c1 hcs mC hC
        have h2' := hFrO p c2 ho mO hO
        exact False.elim (plug_mem_disj_not_both hdC h1'
          (by rw [← huO]; exact plug_mem_union_iff.mpr (Or.inl h2')))
  have hPackNb : ∀ (w0 w1 w2 w3 w4 w5 w6 mvE' mvV' : BitVec 64)
      (tcCs' : SfTcCaches) (R_pin' : BitVec 64 → Nat) (ngPfx' ngIdx' : BitVec 64)
      (pfxNm' : LkName) (H' : LkHeapMap) (mX : Mem 64) (P_other : Mem 64 → Prop),
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp rest))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkMpzAllocClosedOn H' (rcSupp rest) →
      SfMemSafeCachesWf H' R_pin' tcCs' → LiveNameIn H' ngPfx' pfxNm' →
      ngIdx'.toNat ≤ 0xFFFFFFFF →
      (lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) mvE' ⋆
        lkNameGenMem (tcSt + 24#64) ngPfx' ngIdx' ⋆ tcCs'.mem tcSt ⋆
        cell64 (tcSt + 208#64) mvV' ⋆
        lkSfHookCfgMem hkCfg rsl ev pins np ⋆
        lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
        lkSfModeVCtxMem mctx tcSt hkCfg mvTrig 0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
        lkSfNativeBinTrigMem nbTrig w0 w1 w2 w3 w4 w5 w6 ⋆
        lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
          0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
        lkSfV2AccelCtxMem actx mctx nbCtx ⋆
        SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH [csH] ⋆
        univPinArrayMem pins pes ⋆ F_outer ⋆ Eq mF0 ⋆ P_other) mX →
      ∃ mExt',
        SfV2KissatSoundExtInv ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
          pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer inHook H'
          (bagAdd exBag (bagAdd (fun p => rcUnit 1#64 p + sfTcCachesMapRc tcCs' p + R_pin' p +
            rcUnit ngPfx' p) rest))
          (allocMapUnion tcCs'.bufLive rawOuter) mExt' ∧
        (Eq mExt' ⋆ F_rest ⋆ P_other) mX :=
    fun w0 w1 w2 w3 w4 w5 w6 mvE' mvV' tcCs' R_pin' ngPfx' ngIdx' pfxNm' H' mX P_o
      hleRest hMpz' hCs' hNg' hNgI' hmX => by
    have hmXF := sep_mono (P := Eq mF0) (fun _ hx => hx ▸ hmF0) (by fperm hmX : (Eq mF0 ⋆ _) mX)
    obtain ⟨mExt', mO, hu, hd, hmE', hmO⟩ := sep_iff.mp (by fperm hmXF :
      ((lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) mvE' ⋆
        lkNameGenMem (tcSt + 24#64) ngPfx' ngIdx' ⋆ tcCs'.mem tcSt ⋆
        cell64 (tcSt + 208#64) mvV' ⋆
        lkSfHookCfgMem hkCfg rsl ev pins np ⋆
        lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
        lkSfModeVCtxMem mctx tcSt hkCfg mvTrig 0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
        lkSfNativeBinTrigMem nbTrig w0 w1 w2 w3 w4 w5 w6 ⋆
        lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
          0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
        lkSfV2AccelCtxMem actx mctx nbCtx ⋆
        SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH [csH] ⋆
        univPinArrayMem pins pes ⋆ F_outer) ⋆ (F_rest ⋆ P_o)) mX)
    have hDenMono : ∀ q v, 0 < rest q → lkDecodeModel.den (H, AllocMap.empty) q v →
        lkDecodeModel.den (H', AllocMap.empty) q v := fun q v hq hd =>
      plug_lkDecodeDenNz_mono_on_mask hleRest (TwoZoneReach.root hq) hd
    refine ⟨mExt', ⟨hFrO, hEnvSubRest, hMpz', hNoMd, exBag, hits, misses, rej, mvE', mvV', tcCs',
      R_pin', ngPfx', ngIdx', pfxNm', t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
      w0, w1, w2, w3, w4, w5, w6, nbMrd, nbFl, nbRsv, rfl, rfl,
      hactx0, htcSt0, hhkCfg0, hmvTrig0, hmctx0, hnbTrig0, hnbCtx0,
      hpins0, hnp1, hnpLe, hpesLen, htbl0, hsing0, hCs', hNg', hNgI',
      modeVBlobDen_preserve_of_den hMvDen hDenMono hRootsIn,
      fun hne => let ⟨e0, hd0⟩ := hCsDen hne
        have hCsPos : 0 < rest csH := hRootsIn csH (by
          unfold sfModeVRootsBag bagOfOpt bagAdd bagSingle; rw [ite_eq_right hne]; simp; omega)
        ⟨e0, hDenMono _ _ hCsPos hd0⟩,
      hRootsIn, hmE'⟩, by have h1 := sep_iff.mpr ⟨mExt', mO, hu, hd, rfl, hmO⟩; fperm h1⟩
  have hRetZero : ∀ w0 w1 w2 w3 w4 w5 w6 mvE' mvV' (werr' : BitVec 32) (H' : LkHeapMap)
      (cs' : SfTcCaches) (R_pin' : BitVec 64 → Nat) (ngPfx' ngIdx' : BitVec 64)
      (pfxNm' : LkName) (mEnv' mX : Mem 64),
      let R_tc' := fun p => rcUnit 1#64 p + sfTcCachesMapRc cs' p + R_pin' p + rcUnit ngPfx' p
      let R_ext' := bagAdd exBag (bagAdd R_tc' rest)
      let A_ext' := allocMapUnion cs'.bufLive rawOuter
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp (fun q => R_loc0 q + rcFull R_env R q)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp rest))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkMpzAllocClosedOn H' (rcSupp rest) →
      LkAlgHeapInvLe 0 H' (fun q => (R_loc0 q + R_ext' q) + rcFull R_env R q) →
      LkHeapMpzBoundWfOnReach H' (rcSupp (fun q => (R_loc0 q + R_ext' q) + rcFull R_env R q)) →
      SfMemSafeCachesWf H' R_pin' cs' → LiveNameIn H' ngPfx' pfxNm' → ngIdx'.toNat ≤ 0xFFFFFFFF →
      lkEnvLiveMemVerCov H' R_env envP envVer lkenv mEnv' →
      lkEnvCovPinsCacheSound lkenv envP pins np pes mvM.pins mEnv' →
      (∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnv') →
      (∀ p, rawBase p = none ∨ A_ext' p = none) →
      (∀ p, A_ext' p = none ∨ A p = none) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty (allocMapUnion rawBase (allocMapUnion A_ext' A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆ Eq mEnv' ⋆
        lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) mvE' ⋆
        lkNameGenMem (tcSt + 24#64) ngPfx' ngIdx' ⋆ cs'.mem tcSt ⋆
        cell64 (tcSt + 208#64) mvV' ⋆
        lkSfHookCfgMem hkCfg rsl ev pins np ⋆
        lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
        lkSfModeVCtxMem mctx tcSt hkCfg mvTrig 0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
        lkSfNativeBinTrigMem nbTrig w0 w1 w2 w3 w4 w5 w6 ⋆
        lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
          0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
        lkSfV2AccelCtxMem actx mctx nbCtx ⋆
        SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH [csH] ⋆
        univPinArrayMem pins pes ⋆ F_outer ⋆ Eq mF0) mX → Q (0#64, ()) mX :=
    fun w0 w1 w2 w3 w4 w5 w6 mvE' mvV' werr' H' cs' R_pin' ngPfx' ngIdx' pfxNm' mEnv' mX
      hle hleR hMpz' hA' hB' hCs' hNg' hNgI' hmEnv' hC' hDom' hDBE' hDEA' hmX => by
      obtain ⟨mExt', hP', hmE'⟩ := hPackNb w0 w1 w2 w3 w4 w5 w6 mvE' mvV' cs' R_pin' ngPfx' ngIdx'
        pfxNm' H' mX _ hleR hMpz' hCs' hNg' hNgI' (by fperm hmX)
      exact hOut 0#64 werr' H' _ _ mEnv' mExt' mX hle (by rw [ite_eq_left rfl]; exact hA')
        (by rw [ite_eq_left rfl]; exact hB') hP' hmEnv' hC' hDom' hDBE' hDEA' (fun _ => rfl)
        (fun h => absurd rfl h) (by fperm hmE')
  have hmUp0 : ∃ R0, (cell64 wctx envP ⋆ cell64 (envP + 48#64) 0#64 ⋆ R0) m := by
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmE0⟩, _, _⟩ := hmEnv
    unfold lkEnvStructMem at hmE0
    have h1 := sep_mono (P := Eq mEnv) (fun _ hx => hx ▸ hmE0) (by fperm hm : (Eq mEnv ⋆ _) m)
    unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at h1; exact ⟨_, by framecalc using h1⟩
  obtain ⟨R0, hm0E⟩ := hmUp0
  refine ⟨envP, 0#64, R0, by rw [ite_eq_right henv0]; exact hm0E, ?_⟩
  rw [ite_eq_right (by rintro (h | h); exact henv0 h; exact h rfl)]
  refine ⟨tcSt, pins, np, tbl, 1#64, nbTrig, singH, _,
    by unfold lkSfNativeBinCtxMem at hmExtLift; fperm hmExtLift, ?_⟩
  have hnp0 : np ≠ 0#64 := fun h => by rw [h] at hnp1; exact absurd hnp1 (by decide)
  rw [ite_eq_right (by
    rintro (h | h | h | h | h | h | h | h)
    · exact htcSt0 h
    · exact hpins0 h
    · exact hnp0 h
    · exact htbl0 h
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact hnbTrig0 h
    · exact hsing0 h)]
  refine v2Kissat_nb5Recognize_sound ro hev0 hAlg hE hRE hEvL (by fperm hmExtLift)
    (fun w0 w1 w2 w3 w4 w5 w6 m1 hm1 => by
      dsimp only; rw [ite_eq_left rfl]
      exact hRetZero w0 w1 w2 w3 w4 w5 w6 mvEnv mvEnvVer 0#32 H tcCs R_pin ngPfx ngIdx pfxNm mEnv
        m1 (LkHeapLeOn.refl _ _) (LkHeapLeOn.refl _ _) hMpzClRest (hRextEq ▸ hAlg) (hRextEq ▸ hMpzR)
        hCsWf hNgL hNgIdx hmEnv hCache (fun _ _ _ hq => hq) (hAextEq ▸ hDisjBE) (hAextEq ▸ hDisjEA)
        (by rw [hAextEq] at hm1; fperm hm1))
    (fun e1P e2P e3P e4P aSymP aWP proofE b0N b1N symBs b0 b1 workCap n0 n1 proofExpr m1
        hSymMatch heEq hGrE hGrPrf hfit hwLe hb0L hb1L hRb0 hRb1 hEnc0 hEnc1 hSymL hRSym hWL hRW
        hPrfL hRPrf hct0 hct1 hct2 hct3 hct4 hm1 => by
      dsimp only; rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
      refine ⟨0#64, 1#64, singH, _, by
        unfold lkSfNativeBinTrigMem lkSfNativeBinCtxMem at hm1; fperm hm1, ?_⟩
      rw [ite_eq_right (by decide : ¬ ((0#64 : BitVec 64).ult 1#64) = false)]
      refine ⟨csH, _, by
        rw [show singH + 0#64 * 8#64 = singH by bv_omega]; simp only [array64, sep_emp] at hm1
        fperm hm1, ?_⟩
      by_cases hcs0 : csH = 0#64
      · rw [ite_eq_left hcs0]
        exact hRetZero 0#64 b0N b1N (BitVec.ofNat 64 b0.size) (BitVec.ofNat 64 b1.size)
          (BitVec.ofNat 64 workCap) proofE mvEnv mvEnvVer 0#32 H tcCs R_pin ngPfx ngIdx pfxNm mEnv
          m1 (LkHeapLeOn.refl _ _) (LkHeapLeOn.refl _ _) hMpzClRest (hRextEq ▸ hAlg)
          (hRextEq ▸ hMpzR) hCsWf hNgL hNgIdx hmEnv hCache (fun _ _ _ hq => hq)
          (hAextEq ▸ hDisjBE) (hAextEq ▸ hDisjEA) (by rw [hAextEq] at hm1; fperm hm1)
      rw [ite_eq_right hcs0]
      obtain ⟨hPesML, hPesIdx⟩ := kh_pinsDen_idx pes mvM.pins hMvDen.2.2.2.2.2.2
      refine ⟨pins, np, pes.map Prod.fst, by simp [hpesLen], by omega, ?_⟩
      refine kh_pinScan_to_tcSafe (kh_isBaMkName_mono ro)
        (by unfold lkSfNativeBinCtxMem at hm1; fperm hm1)
        (fun h => kh_isBaMkName_ro_eq h) (Nat.zero_le _) ?_
      refine v2Kissat_nb5PinScan_sound ro hAlg hPesML
        (fun j hj => ⟨hPesIdx j hj, kh_pin_nm_in_roots hMvDen.2.2.2.2.2.2 hRootsIn hj⟩)
        (by unfold lkSfNativeBinCtxMem at hm1; fperm hm1)
        fun baMkNm hba => ?_
      by_cases hba0 : baMkNm = 0#64
      · rw [ite_eq_left hba0]
        exact hRetZero 0#64 b0N b1N (BitVec.ofNat 64 b0.size) (BitVec.ofNat 64 b1.size)
          (BitVec.ofNat 64 workCap) proofE mvEnv mvEnvVer 0#32 H tcCs R_pin ngPfx ngIdx pfxNm mEnv
          m1 (LkHeapLeOn.refl _ _) (LkHeapLeOn.refl _ _) hMpzClRest (hRextEq ▸ hAlg)
          (hRextEq ▸ hMpzR) hCsWf hNgL hNgIdx hmEnv hCache (fun _ _ _ hq => hq)
          (hAextEq ▸ hDisjBE) (hAextEq ▸ hDisjEA) (by rw [hAextEq] at hm1; fperm hm1)
      rw [ite_eq_right hba0]
      obtain ⟨hBaL, hBaRest⟩ := hba.resolve_left hba0
      refine ⟨proofE, _, by unfold lkSfNativeBinTrigMem at hm1; fperm hm1, ?_⟩
      refine plug_checkExprStd3_mr128 hrt0 hAlg hMpzClRest hEnvSubRest hmEnv hPrfL (by fperm hm1)
        fun stdOk m2 hm2 => ?_
      dsimp only
      by_cases hso : stdOk = 0#32
      · rw [ite_eq_left hso]
        exact hRetZero 0#64 b0N b1N (BitVec.ofNat 64 b0.size) (BitVec.ofNat 64 b1.size)
          (BitVec.ofNat 64 workCap) proofE mvEnv mvEnvVer 0#32 H tcCs R_pin ngPfx ngIdx pfxNm mEnv
          m2 (LkHeapLeOn.refl _ _) (LkHeapLeOn.refl _ _) hMpzClRest (hRextEq ▸ hAlg)
          (hRextEq ▸ hMpzR) hCsWf hNgL hNgIdx hmEnv hCache (fun _ _ _ hq => hq)
          (hAextEq ▸ hDisjBE) (hAextEq ▸ hDisjEA) (by rw [hAextEq] at hm2; fperm hm2)
      rw [ite_eq_right hso]
      refine ⟨pins, np, _, by unfold lkSfNativeBinCtxMem at hm2; fperm hm2, ?_⟩
      refine v2Kissat_verifyEnvPinned_sound hrt0 hnpLe hpesLen hMvDen.2.2.2.2.2.2 hNoMd hAlg
        hMpzClRest hEnvSubRest (fun pe hmem => kh_pin_ci_in_roots hMvDen.2.2.2.2.2.2 hRootsIn hmem)
        hmEnv hCache (by fperm hm2)
        fun pinOk mEnv2 m3 hmEnv2 hCache2 hEnvDom2 hPinOk hm3 => ?_
      dsimp only
      by_cases hpo : pinOk = 0#32
      · rw [ite_eq_left hpo]
        exact hRetZero 0#64 b0N b1N (BitVec.ofNat 64 b0.size) (BitVec.ofNat 64 b1.size)
          (BitVec.ofNat 64 workCap) proofE mvEnv mvEnvVer 0#32 H tcCs R_pin ngPfx ngIdx pfxNm mEnv2
          m3 (LkHeapLeOn.refl _ _) (LkHeapLeOn.refl _ _) hMpzClRest (hRextEq ▸ hAlg)
          (hRextEq ▸ hMpzR) hCsWf hNgL hNgIdx hmEnv2 hCache2 (fun q _ _ hq => hEnvDom2 q hq)
          (hAextEq ▸ hDisjBE) (hAextEq ▸ hDisjEA) (by rw [hAextEq] at hm3; fperm hm3)
      rw [ite_eq_right hpo]
      have hPinsMatch : LkEnvPinsMatch lkenv mvM.pins := (hPinOk hpo).2
      exact kh_nb5_exec_sound apiP ro Ψ hΨNb hBP hrt0 htcSt0 hcs0 hba0 hRecAr hPinsMatch
        hEvEq hSymMatch heEq hGrE hGrPrf hfit hwLe hb0L hb1L hRb0 hRb1 hEnc0 hEnc1 hSymL hRSym
        hWL hRW hPrfL hRPrf hBaL hBaRest hct0 hct1 hct2 hct3 hct4 hFrO hMpzClRest hRextEq hAextEq
        hCsWf hNgL hNgIdx hCsDen hRootsIn hDisjCO hDisjBE hDisjEA hmW0 hmF0 hmOrigWF
        hFrRest hmEnv2 hCache2 hEnvDom2 hAlg hMpzR (by fperm hm3) hPackNb hRetZero hOut)

/-- **ZERO-`hΓ₀`, ZERO-25-`.Has`, ZERO-`hJitExec`, ZERO-Global-Pin 3-Tier `lk_sf_v2_accel_cb`
Live HIT+MISS+OOM Soundness (`v2KissatHit_accelCb_live_sound`):**
discharges `sfV2AccelCbEnv ro Ψ (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2P ro)
"lk_sf_v2_accel_cb"` directly from `apiP` + `hBP`! -/
theorem v2KissatHit_accelCb_live_sound
    {semL2P : Env → Env} {stepCostP minFloorP maxBP : Nat} {semAtP : Env → Nat → Env}
    (apiP : SfL2BudgetApi semL2P lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ : CodeSpecEnv)
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ p a b xs m Q X)
    (hCkM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    {rt pool envP envVer hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev csH pExec wctx e : BitVec 64}
    {wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64} {inHook uc pi cpi : BitVec 32}
    {lkenv : LkEnv} {R_env R_loc0 R_ext R : BitVec 64 → Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rest : Bag} {rawBase A_ext A rawOuter : AllocMap}
    {H : LkHeapMap} {eE : LkExpr} {mEnv mExt m : Mem 64}
    {F_outer F_rest : Mem 64 → Prop} {Q : Post [i64]}
    (hBP : minFloorP + tcMemSafeDagConst 0 * 129 * stepCostP ≤ maxBP)
    (hrt0 : rt ≠ 0#64) (hwctx0 : wctx ≠ 0#64) (he0 : e ≠ 0#64)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hPlug : SfV2KissatSoundExtInv ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig
      nbCtx pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer inHook H R_ext
      A_ext mExt)
    (hmEnv : lkEnvLiveMemVerCov H R_env envP envVer lkenv mEnv)
    (hCache : lkEnvCovPinsCacheSound lkenv envP pins np pes mvM.pins mEnv)
    (hDisjBE : ∀ p, rawBase p = none ∨ A_ext p = none)
    (hDisjEA : ∀ p, A_ext p = none ∨ A p = none)
    (hFrRest : LkExtFramed (allocMapUnion rawBase A)
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆ F_rest))
    (hAlg : LkAlgHeapInvLe 0 H (fun q => (R_loc0 q + R_ext q) + rcFull R_env R q))
    (hMpzR : LkHeapMpzBoundWfOnReach H (rcSupp (fun q => (R_loc0 q + R_ext q) + rcFull R_env R q)))
    (hE : LiveExprIn H e eE) (hRE : HeapReach H (rcSupp (fun q => R_loc0 q + rcFull R_env R q)) e)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty
        (allocMapUnion rawBase (allocMapUnion A_ext A)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆ Eq mExt ⋆ F_rest) m)
    (hOut : ∀ (res : BitVec 64) (werr' : BitVec 32) (H' : LkHeapMap) (R_ext' : BitVec 64 → Nat)
        (A_ext' : AllocMap) (mEnv' mExt' m' : Mem 64),
      let R_tot' := fun q =>
        (R_loc0 q + R_ext' q) + rcFull R_env (if res = 0#64 then R else rcAdd1 R res) q
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H)
          (rcSupp (fun q => R_loc0 q + rcFull R_env R q)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkAlgHeapInvLe 0 H' R_tot' → LkHeapMpzBoundWfOnReach H' (rcSupp R_tot') →
      SfV2KissatSoundExtInv ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
        pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer inHook H' R_ext'
        A_ext' mExt' →
      lkEnvLiveMemVerCov H' R_env envP envVer lkenv mEnv' →
      lkEnvCovPinsCacheSound lkenv envP pins np pes mvM.pins mEnv' →
      (∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnv') →
      (∀ p, rawBase p = none ∨ A_ext' p = none) →
      (∀ p, A_ext' p = none ∨ A p = none) →
      (werr' ≠ 0#32 → res = 0#64) →
      (res ≠ 0#64 → V2KissatLiveNb5Hit lkenv mvM H' eE res) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty
          (allocMapUnion rawBase (allocMapUnion A_ext' A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆ Eq mEnv' ⋆ Eq mExt' ⋆ F_rest) m' → Q (res, ()) m') :
    sfV2AccelCbEnv ro Ψ (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2P ro)
      "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64]
      (rt, wctx, e, actx, ()) m Q (fun _ _ _ _ => False) := by
  have h2step : minFloorP + 2 * stepCostP ≤ maxBP := by
    have hd : 2 ≤ tcMemSafeDagConst 0 * 129 := by unfold tcMemSafeDagConst; decide
    exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right stepCostP hd) minFloorP) hBP
  obtain ⟨hxb, hIp, hTg, hGt, hGd, hNu, hSl, hSc, hNe, _, _, hFp, hClr, hMal, hFree, hInit,
    hTd, hChk, hDeq, hInc, hDec, hNat, hNil, hApp, hMc, hMkLit⟩ :=
    sfCanonΓ2Plain_has_kissatCb_all25 apiP ro h2step
  obtain ⟨hS3, hPi⟩ := v2KissatHit_canonΓ2Plain_has_std3_and_pin semL2P ro
  apply sfV2AccelCbEnv_has_accel_cb_kissat_mr128 ro Ψ _ hxb hΨM hCkM hDqM
    hIp hTg hGt hGd hNu hSl hSc hNe hS3 hPi hFp hClr hMal hFree hInit hTd hChk hDeq
    hInc hDec hNat hNil hApp hMc hMkLit
  dsimp only [lkSfV2AccelCbSpec]
  have hPlugCells : ∀ {Hx Rx Ax mEx},
      SfV2KissatSoundExtInv ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
        pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer inHook Hx Rx Ax mEx →
      actx ≠ 0#64 ∧ mctx ≠ 0#64 ∧ hkCfg ≠ 0#64 ∧ nbCtx ≠ 0#64 ∧
      ∃ (u8 u9 u10 u11 u12 nbMrd nbFl nbRsv : BitVec 64) (R0 : Mem 64 → Prop),
        (cell64 actx mctx ⋆ cell64 (actx + 8#64) nbCtx ⋆
         lkSfHookCfgMem hkCfg rsl ev pins np ⋆
         lkSfModeVCtxMem mctx tcSt hkCfg mvTrig 0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
         lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
           0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆ R0) mEx := fun hP => by
    rcases hP with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      u8, u9, u10, u11, u12, _, _, _, _, _, _, _, nbMrd, nbFl, nbRsv, _, _,
      hActx, _, hHk, _, hMctx, _, hNb, _, _, _, _, _, _, _, _, _, _, _, _, hmE⟩
    refine ⟨hActx, hMctx, hHk, hNb, u8, u9, u10, u11, u12, nbMrd, nbFl, nbRsv,
      _, by unfold lkSfV2AccelCtxMem at hmE; framecalc using hmE⟩
  obtain ⟨hActx0, hMctx0, hHkCfg0, hNbCtx0, u8, u9, u10, u11, u12, nbMrd, nbFl, nbRsv,
    Ract0, hmAct0⟩ := hPlugCells hPlug
  have hm0Cells := sep_mono (P := Eq mExt) (fun _ hx => hx ▸ hmAct0) (by fperm hm : (Eq mExt ⋆ _) m)
  rw [ite_eq_right (by
    rintro (h | h | h | h); exact hrt0 h; exact hwctx0 h; exact hActx0 h; exact he0 h)]
  refine ⟨nbCtx, _, by fperm hm0Cells, ?_⟩
  rw [ite_eq_right hNbCtx0]
  have henv0 : envP ≠ 0#64 := hmEnv.1.1
  have hmUp0 : ∃ R0, (cell64 wctx envP ⋆ cell64 (envP + 48#64) 0#64 ⋆ R0) m := by
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmE0⟩, _, _⟩ := hmEnv
    unfold lkEnvStructMem at hmE0
    have h1 := sep_mono (P := Eq mEnv) (fun _ hx => hx ▸ hmE0) (by fperm hm : (Eq mEnv ⋆ _) m)
    unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at h1; exact ⟨_, by framecalc using h1⟩
  obtain ⟨Rup0, hmRup0⟩ := hmUp0
  dsimp only [lkCps, lkSfV2NativeBinCbSpec]
  rw [ite_eq_right (by
    rintro (h | h | h | h); exact hrt0 h; exact hwctx0 h; exact hNbCtx0 h; exact he0 h)]
  refine ⟨envP, 0#64, Rup0, by rw [ite_eq_right henv0]; exact hmRup0, ?_⟩
  rw [ite_eq_right (by rintro (h | h); exact henv0 h; exact h rfl)]
  refine ⟨tcSt, pins, np, tbl, 1#64, nbTrig, singH, 0#64, 0#64, 0#64, nbMrd, nbFl, nbRsv, _,
    by fperm hm0Cells, ?_⟩
  rw [ite_eq_left
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))]
  refine ⟨0#32, _, by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hm; fperm hm, ?_⟩
  rw [ite_eq_right (by decide : ¬ ((0#64 : BitVec 64) ≠ 0#64 ∨ (0#32 : BitVec 32) ≠ 0#32))]
  refine ⟨mctx, _, by fperm hm0Cells, ?_⟩; rw [ite_eq_right hMctx0]
  refine ⟨hkCfg, _, by unfold lkSfModeVCtxMem at hm0Cells; fperm hm0Cells, ?_⟩
  rw [ite_eq_right hHkCfg0]
  refine ⟨nbCtx, ev, _, by unfold lkSfHookCfgMem at hm0Cells; fperm hm0Cells, ?_⟩
  refine v2KissatHit_nb5Cb_live_sound apiP ro Ψ hΨNb hBP hrt0 hwctx0 he0 hRecAr hPlug hmEnv hCache
    hDisjBE hDisjEA hFrRest hAlg hMpzR hE hRE hm
    fun res5 werr2 H2 R_ext2 A_ext2 mEnv2 mExt2 m2 hle02 hAlg2 hMpz2 hPlug2 hmEnv2 hCache2 hDom02
      hDBE2 hDEA2 hWerr2 hHit2 hm2 => ?_
  dsimp only
  refine ⟨werr2, _, by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hm2; fperm hm2, ?_⟩
  by_cases h2done : res5 ≠ 0#64 ∨ werr2 ≠ 0#32
  · rw [ite_eq_left h2done]
    exact hOut res5 werr2 H2 R_ext2 A_ext2 mEnv2 mExt2 m2 hle02 hAlg2 hMpz2 hPlug2 hmEnv2 hCache2
      hDom02 hDBE2 hDEA2 hWerr2 hHit2 hm2
  rw [ite_eq_right h2done]
  have ⟨hr50, hw20⟩ := not_or.mp h2done
  have hr5eq : res5 = 0#64 := Classical.not_not.mp hr50
  have hw2eq : werr2 = 0#32 := Classical.not_not.mp hw20
  subst hr5eq; subst hw2eq; rw [ite_eq_left rfl] at hAlg2 hMpz2
  obtain ⟨_, _, _, _, u8', u9', u10', u11', u12', _, _, _, Ract2, hmAct2⟩ := hPlugCells hPlug2
  have hm2Cells := sep_mono (P := Eq mExt2) (fun _ hx => hx ▸ hmAct2)
    (by fperm hm2 : (Eq mExt2 ⋆ _) m2)
  refine ⟨mctx, _, by fperm hm2Cells, ?_⟩; rw [ite_eq_right hMctx0]
  have hmUp2 : ∃ R0, (cell64 wctx envP ⋆ cell64 (envP + 48#64) 0#64 ⋆ R0) m2 := by
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmE2⟩, _, _⟩ := hmEnv2
    unfold lkEnvStructMem at hmE2
    have h1 := sep_mono (P := Eq mEnv2) (fun _ hx => hx ▸ hmE2) (by fperm hm2 : (Eq mEnv2 ⋆ _) m2)
    unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at h1; exact ⟨_, by framecalc using h1⟩
  obtain ⟨Rup2, hmRup2⟩ := hmUp2
  dsimp only [lkCps, lkSfModeVCbSpec]
  rw [ite_eq_right (by
    rintro (h | h | h | h); exact hrt0 h; exact hwctx0 h; exact hMctx0 h; exact he0 h)]
  refine ⟨envP, 0#64, Rup2, by rw [ite_eq_right henv0]; exact hmRup2, ?_⟩
  rw [ite_eq_right (by rintro (h | h); exact henv0 h; exact h rfl)]
  refine ⟨tcSt, hkCfg, mvTrig, 0#64, 0#64, 0#64, csH, pExec, u8', u9', u10', u11', u12', _,
    by fperm hm2Cells, ?_⟩
  rw [ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr rfl))))]
  exact hOut 0#64 0#32 H2 R_ext2 A_ext2 mEnv2 mExt2 m2 hle02 (by rw [ite_eq_left rfl]; exact hAlg2)
    (by rw [ite_eq_left rfl]; exact hMpz2) hPlug2 hmEnv2 hCache2 hDom02 hDBE2 hDEA2 (fun _ => rfl)
    (fun h => absurd rfl h) hm2

end

#assert_std3 v2KissatHit_canonΓ2Plain_has_std3_and_pin
#assert_std3 v2KissatHit_nb5Cb_live_sound
#assert_std3 v2KissatHit_accelCb_live_sound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatHitCb
