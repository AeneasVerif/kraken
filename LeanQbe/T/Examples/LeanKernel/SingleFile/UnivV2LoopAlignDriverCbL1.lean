/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Layer1bGlue
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CacheDriverPlug
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugRo
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugRo2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugRo3
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugStd3
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverRoStd3Top
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverRoPin
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverRoDisj
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeGates
public import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeCbLifts
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpModeV
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeLifts
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeCb
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivProofGateCoreSafeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeCtors
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Loop Invariant Alignment — Piece 2d: All-25 Kissat Callback `.Has` Lifts on `sfCanonΓ2Plain`
(`SingleFile/UnivV2LoopAlignDriverCbL1`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

Discharges ALL `25` `.Has` callee obligations of `sfV2AccelCbEnv_has_accel_cb_kissat_mr128`
directly on Pass-1 canonical `sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro`
(with `Γ₀_in := sfMpzBoundLeCompiledEnv sfBotCodeSpec`, `0` extra hypotheses beyond `apiPlain` +
`h2step`!):
- `sfCanonΓL1_has_ro_nat_to_u64_safe`, `sfCanonΓL1_has_ro_sized_bytes_len_safe`,
  `sfCanonΓL1_has_ro_sized_bytes_copy_safe`: L1 RO codec safe-miss contracts.
- `sfCanonΓL1_has_env_const_proof_fastpath_mr128`: MR 128 fast-path contract on `LkTwoZoneExtInv`.
- `sfCanonΓL1_has_check_expr_std3_mr128`: MR 128 `lk_sf_check_expr_std3` contract.
- `sfCanonΓ1bPlain_has_mk_nat_lit_mr128`: L1b `lk_cpp0_mk_nat_lit_expr` on MR 128 ctors.
- `sfCanonΓ2Plain_has_kissatCb_all25`: complete 25-conjunct bundle ready to plug directly into
  Pass-1 `sfV2AccelCbEnv`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverCbL1

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open Runtime.LeanObj Runtime.MpzBridge Runtime.RbMap Runtime.Spec
open Core.Name Core.Spec Core.Expr Core.ExprMap Core.ExprEq Core.Abstract Core.FullCert
open Core.ProofsCoreAlgName
open Env.Decl Env.Spec Env.Std3CleanCacheC0 Env.Std3CleanCacheWp Env.Quot Env.QuotProofs Env.AddDecl
open Env.WhnfCore Env.C0pp1Prelude Env.WhnfLit
open TypeChecker.AccelHook TypeChecker.State TypeChecker.Spec TypeChecker.EngineProofs
open TypeChecker.LocalCtx TypeChecker.LocalCtxProofs
open Accel.CoreVM Accel.Hook.Spec Accel.Hook.Codec Accel.Hook.EnvPinned Accel.Hook.ProofGate
open Accel.Hook.Dispatch Accel.Hook.Cert Accel.Hook.ProofGateSpec
open Accel.Hook.DispatchWp Accel.Hook.DispatchWpCert
open Kernel KernelV2 SimpleInductV2 Decode Wp Wp2 WpDecode FullWpCanon FullWpEmbed FullWpL1Env
  FullWpL1Clean
open FullWpL2Api FullWpBadHdr NativeBinCb NativeBinWpCore NativeBinWp
open UnivArenaDriverWpBase UnivArenaDriverWpModeV
open UnivModeVRootedCbSafeLifts
open UnivModeVTotalSafeCb
open UnivProofGateCoreSafeBase
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec)
open UnivTcCicEnvWpCtors
  (lkLitMkExtSpec lkExprMkLitExtSpec lkExprMkAppExtSpec lkExprMkConstExtSpec
   lkLitMkExtSpec_mono lkExprMkLitExtSpec_mono)
open UnivTcCicUnifiedWpExprEq (lkExprEqualHeapSpec)
open UnivTcMemSafeLowerBase
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv sfMpzBoundLe_lift_asm sfMpzBoundLe_lift_totalTerm)
open UnivTcBudgetStepSoundL1 (sfTcReachL1Fns sfL1L2_checks_all)
open UnivTcBudgetStepSoundScc (sfBudSccCovers_b sfCheckDisj5)
open UnivV2AccelTcSafeTopBridgeBase (lkTcDestroyExtCoreSpec lkTcDestroyExtCoreSpec_mono)
open UnivV2AccelTcPlugRo UnivV2AccelTcPlugRo2 UnivV2AccelTcPlugRo3 UnivV2AccelTcPlugStd3
open UnivV2LoopAlignDriverRoStd3 UnivV2LoopAlignDriverRoStd3Top UnivV2LoopAlignDriverRoPin
open UnivV2LoopAlignDriverRoDisj
open UnivV2AccelTcSafeBase UnivV2AccelTcSafeCbLifts UnivV2AccelTcSafeModeVWp UnivV2AccelTcSafeNb5Wp
open UnivV2AccelTcSafeNb5Wp2 UnivV2AccelTcPlugGate UnivV2AccelTcPlugNb4
open UnivModeVTotalSafeGates (lkSfNbStrEqSliceRealSpec)
open UnivV2SimpleIndSafeSpecs (v2TcClearCachesSpec)
open UnivV2CacheDriverPlug (sfL2_has_tc_state_clear_caches_v2)
open UnivV2Layer1bGlue
open UnivLeafQuotSafeBase (sfCanonΓL1_has_env_is_entry_clean_q)
open UnivLeafQuotSafeCtors (sfCanonΓL1_has_db_extra_q)
open UnivLeafQuotSafeWitness (lkSfRtLiveMod_fns_nodup)

attribute [local irreducible] sfCanonΓL1

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2LoopAlignDriverCbL1 leaked arch imports: {arch.toList}"

/-! ## 1. Sublist & `lkWpHookMod` Helpers -/

private theorem cb1_sub_filt {xs : List Fn} (p : Fn → Bool) {ys : List Fn}
    (h : xs.filter p = ys) : List.Sublist ys xs :=
  h ▸ List.filter_sublist

private theorem cb1_wpHook_has (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (f : Fn) (S : Spec f.as f.rs) (hf : f ∈ lkWpHookMod.fns)
    (hspec : (⟨f.name, f.as, f.rs, S, false⟩ : SpecEntry) ∈ lkWpHookFullSpecs)
    (hlive : sfIsLiveName f.name = true) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name S :=
  fun xs m Q X hs => sfCanonΓL1_embeds_wpHook ro hnd f hf hlive xs m Q X X
    (Env.Sat.has_of_noExit_false lkWpHookFullEnv_sat hspec rfl xs m Q X hs)

private theorem cb1_wpHook_sub_rtCoreEnv {fs : List Fn} (h : List.Sublist fs lkWpHookMod.fns) :
    List.Sublist fs lkSfRtCoreEnv_fns := by
  dsimp only [lkSfRtCoreEnv_fns]
  exact ((List.nil_sublist _).append h).trans (List.sublist_append_left _ _)

private theorem cb1_nodup_map_eq.{u, v} {α : Type u} {β : Type v} {f : α → β} {xs : List α}
    {a b : α} (hnd : (xs.map f).Nodup) (ha : a ∈ xs) (hb : b ∈ xs) (heq : f a = f b) : a = b := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd (heq ▸ List.mem_map_of_mem hb') hnd.1
    · exact absurd (heq.symm ▸ List.mem_map_of_mem ha') hnd.1
    · exact ih hnd.2 ha' hb'

private theorem cb1_rtCoreEnv_sub6
    {c d e s w dec : List Fn}
    (hc : List.Sublist c lkCoreFullMod.fns)
    (hd : List.Sublist d lkDecl_fns)
    (he : List.Sublist e lkSfEnvLocalCore_fns)
    (hs : List.Sublist s lkStd3CleanCache_fns)
    (hw : List.Sublist w lkWpHookMod.fns)
    (hdec : List.Sublist dec lkSfDecodeLayer1_fns) :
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

private theorem cb1_memCodec {s : SpecEntry} (h : s ∈ lkHookCodecSpecs) :
    s ∈ lkWpHookFullSpecs :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_append_left _ h))))

private theorem cb1_memEnv {s : SpecEntry} (h : s ∈ lkHookEnvSpecs) :
    s ∈ lkWpHookFullSpecs :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_append_right _ h))))

private theorem cb1_memPG {s : SpecEntry} (h : s ∈ lkHookProofGateSpecs) :
    s ∈ lkWpHookFullSpecs :=
  List.mem_append_left _ (List.mem_append_right _ h)

private theorem cb1_has_codec (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (f : Fn) (S : Spec f.as f.rs) (hf : f ∈ lkWpHookMod.fns)
    (hspec : (⟨f.name, f.as, f.rs, S, false⟩ : SpecEntry) ∈ lkHookCodecSpecs)
    (hlive : sfIsLiveName f.name = true) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name S :=
  cb1_wpHook_has ro hnd f S hf (cb1_memCodec hspec) hlive

private theorem cb1_has_env (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (f : Fn) (S : Spec f.as f.rs) (hf : f ∈ lkWpHookMod.fns)
    (hspec : (⟨f.name, f.as, f.rs, S, false⟩ : SpecEntry) ∈ lkHookEnvSpecs)
    (hlive : sfIsLiveName f.name = true) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name S :=
  cb1_wpHook_has ro hnd f S hf (cb1_memEnv hspec) hlive

private theorem cb1_has_pg (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (f : Fn) (S : Spec f.as f.rs) (hf : f ∈ lkWpHookMod.fns)
    (hspec : (⟨f.name, f.as, f.rs, S, false⟩ : SpecEntry) ∈ lkHookProofGateSpecs)
    (hlive : sfIsLiveName f.name = true) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name S :=
  cb1_wpHook_has ro hnd f S hf (cb1_memPG hspec) hlive

private theorem cb1_wpHook_mem_of_filt {f : Fn} (h : List.Sublist [f] lkWpHookMod.fns) :
    f ∈ lkWpHookMod.fns := h.subset List.mem_cons_self

local macro "cb1_mem_spec" id:ident : tactic =>
  `(tactic| (dsimp only [$id:ident]
             repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

/-! ## 2. L1 Safe-Miss RO Codec, Fast-Path MR 128, and `lk_sf_check_expr_std3` MR 128 Lifts -/

public section

/-- Lift `lk_ro_nat_to_u64` (`lkRoNatToU64SafeSpec`) directly into `sfCanonΓL1`. -/
theorem sfCanonΓL1_has_ro_nat_to_u64_safe (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_nat_to_u64" lkRoNatToU64SafeSpec := by
  have hW : List.Sublist [lk_ro_mpz_valid, lk_ro_nat_to_u64] lkWpHookMod.fns :=
    cb1_sub_filt (fun f => f.name == "lk_ro_mpz_valid" || f.name == "lk_ro_nat_to_u64")
      (by t_kernel_rfl)
  have hMv := cb1_has_codec ro hnd lk_ro_mpz_valid lkRoMpzValidSpec
    (hW.subset List.mem_cons_self) (by cb1_mem_spec lkHookCodecSpecs) (by t_kernel_rfl)
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_ro_mpz_valid]) (f := lk_ro_nat_to_u64)
    (cb1_wpHook_sub_rtCoreEnv hW) (by t_kernel_rfl) lk_ro_nat_to_u64_wf (by t_kernel_rfl)
    (by t_kernel_rfl) lkRoNatToU64SafeSpec_xfree
    (fun xs m Q hs => lk_ro_nat_to_u64_safe_wp _ hMv xs m Q _ hs)

/-- Lift `lk_ro_sized_bytes_len` (`lkRoSizedBytesLenSafeSpec`) directly into `sfCanonΓL1`. -/
theorem sfCanonΓL1_has_ro_sized_bytes_len_safe (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_sized_bytes_len" lkRoSizedBytesLenSafeSpec := by
  have hW : List.Sublist [lk_ro_mpz_valid, lk_ro_top_sentinel_rem, lk_ro_sized_bytes_len]
      lkWpHookMod.fns :=
    cb1_sub_filt (fun f => f.name == "lk_ro_mpz_valid" || f.name == "lk_ro_top_sentinel_rem" ||
      f.name == "lk_ro_sized_bytes_len") (by t_kernel_rfl)
  have hMv := cb1_has_codec ro hnd lk_ro_mpz_valid lkRoMpzValidSpec
    (hW.subset List.mem_cons_self) (by cb1_mem_spec lkHookCodecSpecs) (by t_kernel_rfl)
  have hTs := cb1_has_codec ro hnd lk_ro_top_sentinel_rem lkRoTopSentinelRemSpec
    (hW.subset (List.mem_cons_of_mem _ List.mem_cons_self))
    (by cb1_mem_spec lkHookCodecSpecs) (by t_kernel_rfl)
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_ro_mpz_valid, lk_ro_top_sentinel_rem])
    (f := lk_ro_sized_bytes_len) (cb1_wpHook_sub_rtCoreEnv hW) (by t_kernel_rfl)
    lk_ro_sized_bytes_len_wf (by t_kernel_rfl) (by t_kernel_rfl) lkRoSizedBytesLenSafeSpec_xfree
    (fun xs m Q hs => lk_ro_sized_bytes_len_safe_wp _ hMv hTs xs m Q _ hs)

/-- Lift `lk_ro_sized_bytes_copy` (`lkRoSizedBytesCopySafeSpec`) directly into `sfCanonΓL1`. -/
theorem sfCanonΓL1_has_ro_sized_bytes_copy_safe (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_sized_bytes_copy" lkRoSizedBytesCopySafeSpec := by
  have hW : List.Sublist [lk_ro_sized_bytes_len, lk_ro_sized_bytes_copy] lkWpHookMod.fns :=
    cb1_sub_filt (fun f => f.name == "lk_ro_sized_bytes_len" || f.name == "lk_ro_sized_bytes_copy")
      (by t_kernel_rfl)
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_ro_sized_bytes_len])
    (f := lk_ro_sized_bytes_copy) (cb1_wpHook_sub_rtCoreEnv hW) (by t_kernel_rfl)
    lk_ro_sized_bytes_copy_wf (by t_kernel_rfl) (by t_kernel_rfl) lkRoSizedBytesCopySafeSpec_xfree
    (fun xs m Q hs => lk_ro_sized_bytes_copy_safe_wp _
      (sfCanonΓL1_has_ro_sized_bytes_len_safe ro hnd) xs m Q _ hs)

/-- Lift `lk_env_const_proof_fastpath` (MR 128 `LkTwoZoneExtInv` + `lkExprEqualHeapSpec`) directly
into `sfCanonΓL1` (`0` mocks!). -/
theorem sfCanonΓL1_has_env_const_proof_fastpath_mr128 (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_const_proof_fastpath"
      (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
        (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec) := by
  have hFast : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_fast_app_lit_eq"
      lkScFastAppLitEqMr128Spec := by
    have hCore : List.Sublist [lk_obj_tag, lk_ctor_get, lk_nat_beq, lk_name_eq]
        lkCoreFullMod.fns :=
      cb1_sub_filt (fun f => f.name == "lk_obj_tag" || f.name == "lk_ctor_get" ||
        f.name == "lk_nat_beq" || f.name == "lk_name_eq") (by t_kernel_rfl)
    have hSc : List.Sublist [lk_sc_fast_app_lit_eq] lkStd3CleanCache_fns :=
      cb1_sub_filt (·.name == "lk_sc_fast_app_lit_eq") (by t_kernel_rfl)
    have hSub : List.Sublist ([lk_obj_tag, lk_ctor_get, lk_nat_beq, lk_name_eq] ++
        [lk_sc_fast_app_lit_eq]) lkSfRtCoreEnv_fns := by
      have h := cb1_rtCoreEnv_sub6 hCore (List.nil_sublist _) (List.nil_sublist _) hSc
        (List.nil_sublist _) (List.nil_sublist _)
      simpa only [List.append_nil, List.nil_append, List.cons_append] using h
    exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_obj_tag, lk_ctor_get, lk_nat_beq, lk_name_eq])
      (f := lk_sc_fast_app_lit_eq) hSub (by t_kernel_rfl) lk_sc_fast_app_lit_eq_wf
      (by t_kernel_rfl) (by t_kernel_rfl) lkScFastAppLitEqMr128Spec_xfree
      (fun xs m Q hs => lk_sc_fast_app_lit_eq_mr128_wp _ (FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd) (sfCanonΓL1_has_name_eq_ro ro hnd)
        (sfCanonΓL1_has_nat_beq_ro ro hnd) xs m Q _ hs)
  have hCore2 : List.Sublist [lk_obj_tag, lk_ctor_get, lk_expr_equal] lkCoreFullMod.fns :=
    cb1_sub_filt (fun f => f.name == "lk_obj_tag" || f.name == "lk_ctor_get" ||
      f.name == "lk_expr_equal") (by t_kernel_rfl)
  have hD : List.Sublist [lk_cinfo_lparams, lk_cinfo_type] lkDecl_fns :=
    cb1_sub_filt (fun f => f.name == "lk_cinfo_lparams" || f.name == "lk_cinfo_type")
      (by t_kernel_rfl)
  have hSc2 : List.Sublist [lk_env_clean_valid, lk_env_find_clean_cinfo, lk_sc_fast_app_lit_eq,
      lk_env_const_proof_fastpath] lkStd3CleanCache_fns :=
    cb1_sub_filt (fun f => f.name == "lk_env_clean_valid" || f.name == "lk_env_find_clean_cinfo" ||
      f.name == "lk_sc_fast_app_lit_eq" || f.name == "lk_env_const_proof_fastpath")
        (by t_kernel_rfl)
  have hSub2 : List.Sublist ([lk_obj_tag, lk_ctor_get, lk_expr_equal, lk_cinfo_lparams,
      lk_cinfo_type, lk_env_clean_valid, lk_env_find_clean_cinfo, lk_sc_fast_app_lit_eq] ++
      [lk_env_const_proof_fastpath]) lkSfRtCoreEnv_fns := by
    have h := cb1_rtCoreEnv_sub6 hCore2 hD (List.nil_sublist _) hSc2
      (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.append_nil, List.nil_append, List.cons_append] using h
  have hTagM : ScSpecMono lkObjTagSpec := by
    intro xs m Q1 Q2 _ _ h hi; dsimp only [lkObjTagSpec] at h ⊢
    by_cases hs : isTaggedScalar xs.1 = true
    · rw [ite_eq_left hs] at h ⊢; exact hi _ _ h
    · rw [ite_eq_right hs] at h ⊢; rcases h with ⟨a, b, c, d⟩; exact ⟨a, b, c, hi _ _ d⟩
  have hGetM : ScSpecMono lkCtorGetSpec := by
    intro xs m Q1 Q2 _ _ h hi; rcases h with ⟨a, b, c, d⟩; exact ⟨a, b, c, hi _ _ d⟩
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_obj_tag, lk_ctor_get, lk_expr_equal, lk_cinfo_lparams, lk_cinfo_type,
      lk_env_clean_valid, lk_env_find_clean_cinfo, lk_sc_fast_app_lit_eq])
    (f := lk_env_const_proof_fastpath) hSub2 (by t_kernel_rfl) lk_env_const_proof_fastpath_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_env_const_proof_fastpath_wp _
      hTagM hGetM (lkCinfoCValFieldSpec_mono 1) (lkCinfoCValFieldSpec_mono 2)
      lkScFastAppLitEqMr128Spec_mono
      lkExprEqualHeapSpec_mono
      (sfCanonΓL1_has_env_clean_valid_full ro hnd)
      (sfCanonΓL1_has_env_find_clean_cinfo ro hnd)
      (FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd)
      (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd)
      (sfCanonΓL1_has_cinfo_lparams ro hnd)
      (sfCanonΓL1_has_cinfo_type ro hnd)
      hFast (sfCanonΓL1_has_expr_equal_heap_safe ro hnd) xs m Q _ hs)

end

private theorem cb1_has_ro_std3_chain (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_is_ptr" lkRoIsPtrSpec ∧
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_obj_tag" lkRoObjTagSpec ∧
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_ctor_get" lkRoCtorGetSpec ∧
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec ∧
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_cinfo_is_safe_decl" lkRoCinfoIsSafeDeclSpec ∧
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_name_eq" lkRoNameEqSafeSpec ∧
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_name_is_std_quot" lkRoNameIsStdQuotSafeSpec ∧
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_enqueue_cinfo_names" lkRoEnqueueCinfoNamesSafeSpec ∧
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_push_cinfo_exprs" lkRoPushCinfoExprsSafeSpec ∧
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_scan_expr_stk" lkRoScanExprStkSafeSpec := by
  have hW_isSc : List.Sublist [lk_ro_is_scalar] lkWpHookMod.fns :=
    cb1_sub_filt (·.name == "lk_ro_is_scalar") (by t_kernel_rfl)
  have hW_isPtr : List.Sublist [lk_ro_is_ptr] lkWpHookMod.fns :=
    cb1_sub_filt (·.name == "lk_ro_is_ptr") (by t_kernel_rfl)
  have hW_tag : List.Sublist [lk_ro_obj_tag] lkWpHookMod.fns :=
    cb1_sub_filt (·.name == "lk_ro_obj_tag") (by t_kernel_rfl)
  have hW_get : List.Sublist [lk_ro_ctor_get] lkWpHookMod.fns :=
    cb1_sub_filt (·.name == "lk_ro_ctor_get") (by t_kernel_rfl)
  have hW_mpz : List.Sublist [lk_ro_mpz_valid] lkWpHookMod.fns :=
    cb1_sub_filt (·.name == "lk_ro_mpz_valid") (by t_kernel_rfl)
  have hW_str : List.Sublist [lk_ro_string_eq] lkWpHookMod.fns :=
    cb1_sub_filt (·.name == "lk_ro_string_eq") (by t_kernel_rfl)
  have hW_nh : List.Sublist [lk_ro_name_hash] lkWpHookMod.fns :=
    cb1_sub_filt (·.name == "lk_ro_name_hash") (by t_kernel_rfl)
  have hW_ed : List.Sublist [lk_ro_expr_data] lkWpHookMod.fns :=
    cb1_sub_filt (·.name == "lk_ro_expr_data") (by t_kernel_rfl)
  have hW_gnd : List.Sublist [lk_ro_expr_is_ground] lkWpHookMod.fns :=
    cb1_sub_filt (·.name == "lk_ro_expr_is_ground") (by t_kernel_rfl)
  have hW_sp : List.Sublist [lk_ro_str_eq_packed] lkWpHookMod.fns :=
    cb1_sub_filt (·.name == "lk_ro_str_eq_packed") (by t_kernel_rfl)
  have hW_safe : List.Sublist [lk_ro_cinfo_is_safe_decl] lkWpHookMod.fns :=
    cb1_sub_filt (·.name == "lk_ro_cinfo_is_safe_decl") (by t_kernel_rfl)
  have hIsSc :=
    cb1_has_codec ro hnd lk_ro_is_scalar lkRoIsScalarSpec (cb1_wpHook_mem_of_filt hW_isSc)
    (by cb1_mem_spec lkHookCodecSpecs) (by t_kernel_rfl)
  have hIsPtr := cb1_has_codec ro hnd lk_ro_is_ptr lkRoIsPtrSpec (cb1_wpHook_mem_of_filt hW_isPtr)
    (by cb1_mem_spec lkHookCodecSpecs) (by t_kernel_rfl)
  have hTag := cb1_has_codec ro hnd lk_ro_obj_tag lkRoObjTagSpec (cb1_wpHook_mem_of_filt hW_tag)
    (by cb1_mem_spec lkHookCodecSpecs) (by t_kernel_rfl)
  have hGet := cb1_has_codec ro hnd lk_ro_ctor_get lkRoCtorGetSpec (cb1_wpHook_mem_of_filt hW_get)
    (by cb1_mem_spec lkHookCodecSpecs) (by t_kernel_rfl)
  have hMpz := cb1_has_codec ro hnd lk_ro_mpz_valid lkRoMpzValidSpec (cb1_wpHook_mem_of_filt hW_mpz)
    (by cb1_mem_spec lkHookCodecSpecs) (by t_kernel_rfl)
  have hStr := cb1_has_codec ro hnd lk_ro_string_eq lkRoStringEqSpec (cb1_wpHook_mem_of_filt hW_str)
    (by cb1_mem_spec lkHookCodecSpecs) (by t_kernel_rfl)
  have hNh := cb1_has_env ro hnd lk_ro_name_hash lkRoNameHashSpec (cb1_wpHook_mem_of_filt hW_nh)
    (by cb1_mem_spec lkHookEnvSpecs) (by t_kernel_rfl)
  have hEd := cb1_has_env ro hnd lk_ro_expr_data lkRoExprDataSpec (cb1_wpHook_mem_of_filt hW_ed)
    (by cb1_mem_spec lkHookEnvSpecs) (by t_kernel_rfl)
  have hGnd := cb1_has_env ro hnd lk_ro_expr_is_ground lkRoExprIsGroundSpec
    (cb1_wpHook_mem_of_filt hW_gnd) (by cb1_mem_spec lkHookEnvSpecs) (by t_kernel_rfl)
  have hSp := cb1_has_pg ro hnd lk_ro_str_eq_packed lkRoStrEqPackedSpec
    (cb1_wpHook_mem_of_filt hW_sp) (by cb1_mem_spec lkHookProofGateSpecs) (by t_kernel_rfl)
  have hSafe := cb1_has_pg ro hnd lk_ro_cinfo_is_safe_decl lkRoCinfoIsSafeDeclSpec
    (cb1_wpHook_mem_of_filt hW_safe) (by cb1_mem_spec lkHookProofGateSpecs) (by t_kernel_rfl)
  have hNatEq : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_nat_eq" lkRoNatEqSafeSpec :=
    sfL1_has_of_sub_d2 ro hnd (callees := [lk_ro_is_scalar, lk_ro_mpz_valid]) (f := lk_ro_nat_eq)
      (cb1_wpHook_sub_rtCoreEnv (cb1_sub_filt (fun f => f.name == "lk_ro_is_scalar" ||
        f.name == "lk_ro_mpz_valid" || f.name == "lk_ro_nat_eq") (by t_kernel_rfl)))
      (by t_kernel_rfl) lk_ro_nat_eq_wf (by t_kernel_rfl) (by t_kernel_rfl)
      lkRoNatEqSafeSpec_xfree (fun xs m Q hs => lk_ro_nat_eq_safe_wp _ hIsSc hMpz xs m Q _ hs)
  have hLast : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_name_last_part_eq"
      lkRoNameLastPartEqSafeSpec :=
    sfL1_has_of_sub_d2 ro hnd
      (callees := [lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get, lk_ro_nat_eq, lk_ro_string_eq])
      (f := lk_ro_name_last_part_eq)
      (cb1_wpHook_sub_rtCoreEnv (cb1_sub_filt (fun f => f.name == "lk_ro_is_ptr" ||
        f.name == "lk_ro_obj_tag" || f.name == "lk_ro_ctor_get" || f.name == "lk_ro_nat_eq" ||
        f.name == "lk_ro_string_eq" || f.name == "lk_ro_name_last_part_eq") (by t_kernel_rfl)))
      (by t_kernel_rfl) lk_ro_name_last_part_eq_wf (by t_kernel_rfl) (by t_kernel_rfl)
      lkRoNameLastPartEqSafeSpec_xfree
      (fun xs m Q hs => lk_ro_name_last_part_eq_safe_wp _ hIsPtr hTag hGet hNatEq hStr xs m Q _ hs)
  have hNeq : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_name_eq" lkRoNameEqSafeSpec :=
    sfL1_has_of_sub_d2 ro hnd
      (callees := [lk_ro_is_ptr, lk_ro_ctor_get, lk_ro_name_hash, lk_ro_name_last_part_eq])
      (f := lk_ro_name_eq)
      (cb1_wpHook_sub_rtCoreEnv (cb1_sub_filt (fun f => f.name == "lk_ro_is_ptr" ||
        f.name == "lk_ro_ctor_get" || f.name == "lk_ro_name_hash" ||
        f.name == "lk_ro_name_last_part_eq" || f.name == "lk_ro_name_eq") (by t_kernel_rfl)))
      (by t_kernel_rfl) lk_ro_name_eq_wf (by t_kernel_rfl) (by t_kernel_rfl)
      lkRoNameEqSafeSpec_xfree
      (fun xs m Q hs => lk_ro_name_eq_safe_wp _ hIsPtr hGet hNh hLast xs m Q _ hs)
  have hQt : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_std_quot_tag" lkRoStdQuotTagSafeSpec :=
    sfL1_has_of_sub_d2 ro hnd
      (callees := [lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get, lk_ro_str_eq_packed])
      (f := lk_ro_std_quot_tag)
      (cb1_wpHook_sub_rtCoreEnv (cb1_sub_filt (fun f => f.name == "lk_ro_is_ptr" ||
        f.name == "lk_ro_obj_tag" || f.name == "lk_ro_ctor_get" ||
        f.name == "lk_ro_str_eq_packed" || f.name == "lk_ro_std_quot_tag") (by t_kernel_rfl)))
      (by t_kernel_rfl) lk_ro_std_quot_tag_wf (by t_kernel_rfl) (by t_kernel_rfl)
      lkRoStdQuotTagSafeSpec_xfree
      (fun xs m Q hs => lk_ro_std_quot_tag_safe_wp _ hIsPtr hTag hGet hSp xs m Q _ hs)
  have hQuot : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_name_is_std_quot"
      lkRoNameIsStdQuotSafeSpec :=
    sfL1_has_of_sub_d2 ro hnd (callees := [lk_ro_std_quot_tag]) (f := lk_ro_name_is_std_quot)
      (cb1_wpHook_sub_rtCoreEnv (cb1_sub_filt (fun f => f.name == "lk_ro_std_quot_tag" ||
        f.name == "lk_ro_name_is_std_quot") (by t_kernel_rfl)))
      (by t_kernel_rfl) lk_ro_name_is_std_quot_wf (by t_kernel_rfl) (by t_kernel_rfl)
      lkRoNameIsStdQuotSafeSpec_xfree
      (fun xs m Q hs => lk_ro_name_is_std_quot_safe_wp _ hQt xs m Q _ hs)
  have hVisC : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_vis_contains" lkRoVisContainsSafeSpec :=
    sfL1_has_of_sub_d2 ro hnd (callees := [lk_ro_name_eq]) (f := lk_ro_vis_contains)
      (cb1_wpHook_sub_rtCoreEnv (cb1_sub_filt (fun f => f.name == "lk_ro_name_eq" ||
        f.name == "lk_ro_vis_contains") (by t_kernel_rfl)))
      (by t_kernel_rfl) lk_ro_vis_contains_wf (by t_kernel_rfl) (by t_kernel_rfl)
      lkRoVisContainsSafeSpec_xfree
      (fun xs m Q hs => lk_ro_vis_contains_safe_wp _ hNeq xs m Q _ hs)
  have hVisE : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_vis_enqueue" lkRoVisEnqueueSafeSpec :=
    sfL1_has_of_sub_d2 ro hnd (callees := [lk_ro_vis_contains]) (f := lk_ro_vis_enqueue)
      (cb1_wpHook_sub_rtCoreEnv (cb1_sub_filt (fun f => f.name == "lk_ro_vis_contains" ||
        f.name == "lk_ro_vis_enqueue") (by t_kernel_rfl)))
      (by t_kernel_rfl) lk_ro_vis_enqueue_wf (by t_kernel_rfl) (by t_kernel_rfl)
      lkRoVisEnqueueSafeSpec_xfree
      (fun xs m Q hs => lk_ro_vis_enqueue_safe_wp _ hVisC xs m Q _ hs)
  have hEnqL : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_enqueue_name_list"
      lkRoEnqueueNameListSafeSpec :=
    sfL1_has_of_sub_d2 ro hnd
      (callees := [lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get, lk_ro_vis_enqueue])
      (f := lk_ro_enqueue_name_list)
      (cb1_wpHook_sub_rtCoreEnv (cb1_sub_filt (fun f => f.name == "lk_ro_is_ptr" ||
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
      (cb1_wpHook_sub_rtCoreEnv (cb1_sub_filt (fun f => f.name == "lk_ro_is_ptr" ||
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
      (cb1_wpHook_sub_rtCoreEnv (cb1_sub_filt (fun f => f.name == "lk_ro_obj_tag" ||
        f.name == "lk_ro_ctor_get" || f.name == "lk_ro_vis_enqueue" ||
        f.name == "lk_ro_enqueue_name_list" || f.name == "lk_ro_enqueue_rec_ctors" ||
        f.name == "lk_ro_enqueue_cinfo_names")
        (by t_kernel_rfl)))
      (by t_kernel_rfl) lk_ro_enqueue_cinfo_names_wf (by t_kernel_rfl) (by t_kernel_rfl)
      lkRoEnqueueCinfoNamesSafeSpec_xfree
      (fun xs m Q hs => lk_ro_enqueue_cinfo_names_safe_wp _ hTag hGet hVisE hEnqL hEnqR xs m Q _ hs)
  have hPushR : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_push_rec_rules"
      lkRoPushRecRulesSafeSpec :=
    sfL1_has_of_sub_d2 ro hnd (callees := [lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get])
      (f := lk_ro_push_rec_rules)
      (cb1_wpHook_sub_rtCoreEnv (cb1_sub_filt (fun f => f.name == "lk_ro_is_ptr" ||
        f.name == "lk_ro_obj_tag" || f.name == "lk_ro_ctor_get" ||
        f.name == "lk_ro_push_rec_rules") (by t_kernel_rfl)))
      (by t_kernel_rfl) lk_ro_push_rec_rules_wf (by t_kernel_rfl) (by t_kernel_rfl)
      lkRoPushRecRulesSafeSpec_xfree
      (fun xs m Q hs => lk_ro_push_rec_rules_safe_wp _ hIsPtr hTag hGet xs m Q _ hs)
  have hPushCi : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_push_cinfo_exprs"
      lkRoPushCinfoExprsSafeSpec :=
    sfL1_has_of_sub_d2 ro hnd (callees := [lk_ro_obj_tag, lk_ro_ctor_get, lk_ro_push_rec_rules])
      (f := lk_ro_push_cinfo_exprs)
      (cb1_wpHook_sub_rtCoreEnv (cb1_sub_filt (fun f => f.name == "lk_ro_obj_tag" ||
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
      (cb1_wpHook_sub_rtCoreEnv (cb1_sub_filt (fun f => f.name == "lk_ro_is_ptr" ||
        f.name == "lk_ro_obj_tag" || f.name == "lk_ro_ctor_get" || f.name == "lk_ro_expr_data" ||
        f.name == "lk_ro_vis_enqueue" || f.name == "lk_ro_scan_expr_stk") (by t_kernel_rfl)))
      (by t_kernel_rfl) lk_ro_scan_expr_stk_wf (by t_kernel_rfl) (by t_kernel_rfl)
      lkRoScanExprStkSafeSpec_xfree
      (fun xs m Q hs => lk_ro_scan_expr_stk_safe_wp _ hIsPtr hTag hGet hEd hVisE xs m Q _ hs)
  exact ⟨hIsPtr, hTag, hGet, hGnd, hSafe, hNeq, hQuot, hEnqCi, hPushCi, hScan⟩

public section

/-- Lift zero-`hEnvSub` `lk_sf_check_expr_std3` (`lkSfCheckExprStd3SafeSpec`) directly into
`sfCanonΓL1` (`0` mocks!). -/
theorem sfCanonΓL1_has_check_expr_std3_mr128 (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_check_expr_std3" lkSfCheckExprStd3SafeSpec := by
  obtain ⟨hIsPtr, hTag, hGet, hGnd, _, hNeq, hQuot, hEnqCi, hPushCi, hScan⟩ :=
    cb1_has_ro_std3_chain ro hnd
  obtain ⟨hSafe, hCanonAx⟩ := sfCanonΓL1_has_cinfo_safe_and_canon_ax ro hnd
  have hNeqM : SpecMono lkRoNameEqSafeSpec := lkRoNameEqSafeSpec_mono
  have hSfind : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_seen_find"
      (lkSfSeenFindSpec lkRoNameEqSafeSpec) := by
    have hW : List.Sublist [lk_ro_name_eq] lkWpHookMod.fns :=
      cb1_sub_filt (·.name == "lk_ro_name_eq") (by t_kernel_rfl)
    have hDec : List.Sublist [lk_sf_seen_find] lkSfDecodeLayer1_fns :=
      cb1_sub_filt (·.name == "lk_sf_seen_find") (by t_kernel_rfl)
    have hSub : List.Sublist ([lk_ro_name_eq] ++ [lk_sf_seen_find]) lkSfRtCoreEnv_fns := by
      have h := cb1_rtCoreEnv_sub6 (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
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
      cb1_sub_filt (fun f => f.name == "lk_sf_seen_find" || f.name == "lk_sf_dfs_push_deps")
        (by t_kernel_rfl)
    have hDec : List.Sublist [lk_sf_seen_find, lk_sf_dfs_push_deps] lkSfDecodeLayer1_fns :=
      ((List.nil_sublist _).append hGt).trans (List.sublist_append_left _ _) |>.trans
        (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _)
    have hSub : List.Sublist ([lk_sf_seen_find] ++ [lk_sf_dfs_push_deps]) lkSfRtCoreEnv_fns := by
      have h := cb1_rtCoreEnv_sub6 (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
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
      cb1_sub_filt (fun f => f.name == "lk_ro_ctor_get" || f.name == "lk_ro_enqueue_cinfo_names" ||
        f.name == "lk_ro_push_cinfo_exprs" || f.name == "lk_ro_scan_expr_stk") (by t_kernel_rfl)
    have hGt : List.Sublist [lk_sf_dfs_push_deps, lk_sf_dfs_scan_cinfo] lkSfGateSrc_fns :=
      cb1_sub_filt (fun f => f.name == "lk_sf_dfs_push_deps" || f.name == "lk_sf_dfs_scan_cinfo")
        (by t_kernel_rfl)
    have hDec : List.Sublist [lk_sf_dfs_push_deps, lk_sf_dfs_scan_cinfo] lkSfDecodeLayer1_fns :=
      ((List.nil_sublist _).append hGt).trans (List.sublist_append_left _ _) |>.trans
        (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _)
    have hSub : List.Sublist ([lk_ro_ctor_get, lk_ro_enqueue_cinfo_names, lk_ro_push_cinfo_exprs,
        lk_ro_scan_expr_stk, lk_sf_dfs_push_deps] ++ [lk_sf_dfs_scan_cinfo]) lkSfRtCoreEnv_fns := by
      have h := cb1_rtCoreEnv_sub6 (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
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
    cb1_sub_filt (fun f => f.name == "c0_mheap_malloc" || f.name == "c0_mheap_free")
      (by t_kernel_rfl)
  have hDl : List.Sublist [lk_cinfo_name] lkDecl_fns :=
    cb1_sub_filt (·.name == "lk_cinfo_name") (by t_kernel_rfl)
  have hEnv : List.Sublist [lk_sf_env_find_local] lkSfEnvLocalCore_fns :=
    cb1_sub_filt (·.name == "lk_sf_env_find_local") (by t_kernel_rfl)
  have hScF : List.Sublist [lk_env_clean_valid, lk_env_is_entry_clean] lkStd3CleanFlags_fns :=
    cb1_sub_filt (fun f => f.name == "lk_env_clean_valid" || f.name == "lk_env_is_entry_clean")
      (by t_kernel_rfl)
  have hSc : List.Sublist [lk_env_clean_valid, lk_env_is_entry_clean] lkStd3CleanCache_fns :=
    hScF.trans (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _)
  have hWp : List.Sublist [lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get, lk_ro_name_eq,
      lk_ro_expr_is_ground, lk_ro_name_is_std_quot, lk_ro_cinfo_is_safe_decl, lk_ro_scan_expr_stk]
      lkWpHookMod.fns :=
    cb1_sub_filt (fun f => f.name == "lk_ro_is_ptr" || f.name == "lk_ro_obj_tag" ||
      f.name == "lk_ro_ctor_get" || f.name == "lk_ro_name_eq" || f.name == "lk_ro_expr_is_ground" ||
      f.name == "lk_ro_name_is_std_quot" || f.name == "lk_ro_cinfo_is_safe_decl" ||
      f.name == "lk_ro_scan_expr_stk") (by t_kernel_rfl)
  have hAx : List.Sublist [lk_sf_check_canon_std3_axiom] lkSfCanonAxiomSrc_fns :=
    cb1_sub_filt (·.name == "lk_sf_check_canon_std3_axiom") (by t_kernel_rfl)
  have hGt2 : List.Sublist [lk_sf_dfs_scan_cinfo, lk_sf_check_expr_std3] lkSfGateSrc_fns :=
    cb1_sub_filt (fun f => f.name == "lk_sf_dfs_scan_cinfo" || f.name == "lk_sf_check_expr_std3")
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
    have h := cb1_rtCoreEnv_sub6 hCore hDl hEnv hSc hWp hDec
    simpa only [List.append_nil, List.nil_append, List.cons_append] using h
  have hStd3Env : LkSfStd3EnvOk (sfCanonΓL1 lkSfRtLiveMod ro) lkSfStd3SafeSpecs := by
    refine ⟨fun _ _ _ _ _ _ h hi => hi _ _ h,
      fun _ _ _ _ _ _ h hi => by
        rcases h with ⟨h1, hq⟩ | ⟨a, b, c, d, e, f, hq⟩ | ⟨a, b, c, d, e, f, g, hq⟩
        · exact Or.inl ⟨h1, hi _ _ hq⟩
        · exact Or.inr (Or.inl ⟨a, b, c, d, e, f, hi _ _ hq⟩)
        · exact Or.inr (Or.inr ⟨a, b, c, d, e, f, g, hi _ _ hq⟩),
      lkEnvCleanValidSpec_mono,
      hCgetM,
      lkEnvIsEntryCleanSpec_mono,
      c0MheapMallocSpec_mono_d2, c0MheapFreeSpec_mono_d2,
      lkRoScanExprStkSafeSpec_mono,
      lkSfEnvFindLocalSpec_mono,
      lkRoCinfoIsSafeDeclSafeSpec_mono,
      lkCinfoCValFieldSpec_mono 0,
      lkRoNameEqSafeSpec_mono,
      fun _ _ _ _ _ _ h hi => by
        rcases h with ⟨h1, hq⟩ | ⟨h1, hq⟩ | ⟨a, b, c, d, e, hq⟩
        · exact Or.inl ⟨h1, hi _ _ hq⟩
        · exact Or.inr (Or.inl ⟨h1, hi _ _ hq⟩)
        · exact Or.inr (Or.inr ⟨a, b, c, d, e, hi _ _ hq⟩),
      lkSfCheckCanonStd3AxSafeSpec_mono,
      lkRoNameIsStdQuotSafeSpec_mono,
      ?_,
      hIsPtr, hGnd, sfCanonΓL1_has_env_clean_valid_full ro hnd, hGet,
      sfCanonΓL1_has_env_is_entry_clean_q ro hnd, sfCanonΓL1_has_mheap_malloc ro hnd,
      sfCanonΓL1_has_mheap_free ro hnd, hScan, sfCanonΓL1_has_sf_env_find_local ro hnd,
      hSafe, sfCanonΓL1_has_cinfo_name ro hnd, hNeq, hTag,
      hCanonAx, hQuot, hScanCi⟩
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
    (fun xs m Q hs => lk_sf_check_expr_std3_wp _ lkSfStd3SafeSpecs hStd3Env xs m Q _ hs)

/-! ## 3. Complete All-25 Kissat Callback Base Bundle on `sfCanonΓ2Plain` (`0` Extra Hyps!) -/

/-- Lift `lk_cpp0_mk_nat_lit_expr` on MR 128 (`lkLitMkExtSpec 0`, `lkExprMkLitExtSpec`) directly
into `sfCanonΓ1bPlain lkSfRtLiveMod ro`! -/
theorem sfCanonΓ1bPlain_has_mk_nat_lit_mr128 (ro : RoState) :
    (sfCanonΓ1bPlain lkSfRtLiveMod ro).Has "lk_cpp0_mk_nat_lit_expr"
      (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec) := by
  have hΨM0 : ∀ p a b, SpecMono (sfBotCodeSpec p a b) := fun _ _ _ _ _ _ _ _ _ h => h.elim
  have hMemLit : lk_lit_mk_nat ∈ sfTcReachL1Fns := by
    have : (sfTcReachL1Fns.any (·.name == "lk_lit_mk_nat")) = true := by t_kernel_rfl
    obtain ⟨f, hf, heq⟩ := List.any_eq_true.mp this
    have hEq : lk_lit_mk_nat = f :=
      cb1_nodup_map_eq lkSfRtLiveMod_fns_nodup
        (by
          have hSub : List.Sublist [lk_lit_mk_nat] lkSfRtCoreEnv_fns :=
            lkCore_sub_rtCoreEnv_d2 (cb1_sub_filt (·.name == "lk_lit_mk_nat") (by t_kernel_rfl))
          exact (sublist_rtLive_filter_split hSub).subset
            (List.mem_filter.mpr ⟨List.mem_cons_self, by t_kernel_rfl⟩))
        (sfL1L2_checks_all.2.2.2.2.1.subset hf) (beq_iff_eq.mp heq).symm
    exact hEq ▸ hf
  have hMemELit : lk_expr_mk_lit ∈ sfTcReachL1Fns := by
    have : (sfTcReachL1Fns.any (·.name == "lk_expr_mk_lit")) = true := by t_kernel_rfl
    obtain ⟨f, hf, heq⟩ := List.any_eq_true.mp this
    have hEq : lk_expr_mk_lit = f :=
      cb1_nodup_map_eq lkSfRtLiveMod_fns_nodup
        (by
          have hSub : List.Sublist [lk_expr_mk_lit] lkSfRtCoreEnv_fns :=
            lkCore_sub_rtCoreEnv_d2 (cb1_sub_filt (·.name == "lk_expr_mk_lit") (by t_kernel_rfl))
          exact (sublist_rtLive_filter_split hSub).subset
            (List.mem_filter.mpr ⟨List.mem_cons_self, by t_kernel_rfl⟩))
        (sfL1L2_checks_all.2.2.2.2.1.subset hf) (beq_iff_eq.mp heq).symm
    exact hEq ▸ hf
  have hLit : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_lit_mk_nat" (lkLitMkExtSpec 0) :=
    fun xs m Q X hs => sfMpzBoundLeCompiledEnv_reachL1_le_sfCanonΓL1 ro hΨM0 hMemLit
      (sfMpzBoundLe_lift_totalTerm (sfMs_has_litMkNat sfBotCodeSpec) xs m Q X hs)
  have hELit : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_mk_lit" lkExprMkLitExtSpec :=
    fun xs m Q X hs => sfMpzBoundLeCompiledEnv_reachL1_le_sfCanonΓL1 ro hΨM0 hMemELit
      (sfMpzBoundLe_lift_totalTerm (sfMs_has_exprMkLit sfBotCodeSpec) xs m Q X hs)
  have hxb : EnvXFree (sfCanonΓL1 lkSfRtLiveMod ro) := by
    unfold sfCanonΓL1; exact foldFnEnv_xFree _ _ _ _
  have hEq : lkSfAccHook_fns = (lk_tc_set_err :: lkTcAccel_fns.take 8) ++
      lk_cpp0_mk_nat_lit_expr :: (lkTcAccel_fns.drop 9 ++ lkTcAccelLive_fns) := rfl
  unfold sfCanonΓ1bPlain; dsimp only [lkSfAccHookMod]; rw [hEq]
  refine foldFnEnv_has_of_wpRoInd_split hxb (by decide) (fun xs m Q hs =>
    FullWpCanon.func_wp_to_wpRoInd (lk_cpp0_mk_nat_lit_expr_wp_gen _
      (S_lit := lkLitMkExtSpec 0) (S_elit := lkExprMkLitExtSpec)
      (fun _ _ _ _ _ _ h hi => lkLitMkExtSpec_mono h hi)
      (fun _ _ _ _ _ _ h hi => lkExprMkLitExtSpec_mono h hi)
      (fun x m' Q' X' h' => by
        rw [foldFnEnv_eq_of_not_mem (by decide : "lk_lit_mk_nat" ∉
          (lk_tc_set_err :: lkTcAccel_fns.take 8).map Fn.name)]
        exact hxb _ _ _ _ _ _ X' _ (hLit x m' Q' X' h'))
      (fun x m' Q' X' h' => by
        rw [foldFnEnv_eq_of_not_mem (by decide : "lk_expr_mk_lit" ∉
          (lk_tc_set_err :: lkTcAccel_fns.take 8).map Fn.name)]
        exact hxb _ _ _ _ _ _ X' _ (hELit x m' Q' X' h')) xs m Q _ hs)) (fun _ _ _ _ _ h => h)

/-- **Complete All-25 Kissat Callback Base Bundle on `sfCanonΓ2Plain` (`0` Extra Hyps!):**
discharges EVERY SINGLE `.Has` callee required by `sfV2AccelCbEnv_has_accel_cb_kissat_mr128` on
Pass-1 `Γbase := sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro` (with
`Γ₀_in := sfCanonΓ1bPlain lkSfRtLiveMod ro`), given ONLY `apiPlain` + `h2step`! -/
theorem sfCanonΓ2Plain_has_kissatCb_all25
    {semL2Plain : Env → Env} {stepCost minFloor maxB : Nat} {semAtPlain : Env → Nat → Env}
    (apiPlain : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) stepCost minFloor maxB semAtPlain)
    (ro : RoState) (h2step : minFloor + 2 * stepCost ≤ maxB) :
    let Γbase := sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro
    let Γ₀_in := sfCanonΓ1bPlain lkSfRtLiveMod ro
    EnvXFree Γbase ∧
    Γbase.Has "lk_ro_is_ptr" lkRoIsPtrSpec ∧
    Γbase.Has "lk_ro_obj_tag" lkRoObjTagSpec ∧
    Γbase.Has "lk_ro_ctor_get" lkRoCtorGetSpec ∧
    Γbase.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec ∧
    Γbase.Has "lk_ro_nat_to_u64" lkRoNatToU64SafeSpec ∧
    Γbase.Has "lk_ro_sized_bytes_len" lkRoSizedBytesLenSafeSpec ∧
    Γbase.Has "lk_ro_sized_bytes_copy" lkRoSizedBytesCopySafeSpec ∧
    Γbase.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec ∧
    Γbase.Has "lk_sf_check_expr_std3" lkSfCheckExprStd3SafeSpec ∧
    Γbase.Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedSafeSpec ∧
    Γbase.Has "lk_env_const_proof_fastpath"
      (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
        (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec) ∧
    Γbase.Has "lk_tc_state_clear_caches" v2TcClearCachesSpec ∧
    Γbase.Has "c0_mheap_malloc" c0MheapMallocSpec ∧
    Γbase.Has "c0_mheap_free" c0MheapFreeSpec ∧
    Γbase.Has "lk_tc_init" lkTcInitSpec ∧
    Γbase.Has "lk_tc_destroy" lkTcDestroyExtCoreSpec ∧
    Γbase.Has "lk_tc_check" (fun xs m Q _ =>
      semL2Plain Γ₀_in "lk_tc_check" [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)) ∧
    Γbase.Has "lk_tc_is_def_eq" (fun xs m Q _ =>
      semL2Plain Γ₀_in "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)) ∧
    Γbase.Has "lk_inc" lkIncSpec ∧
    Γbase.Has "lk_dec" lkDecExtCoreSpec ∧
    Γbase.Has "lk_nat_from_u64" lkNatFromU64Spec ∧
    Γbase.Has "lk_list_nil" lkSfListNilSpec ∧
    Γbase.Has "lk_expr_mk_app" lkExprMkAppExtSpec ∧
    Γbase.Has "lk_expr_mk_const" lkExprMkConstExtSpec ∧
    Γbase.Has "lk_cpp0_mk_nat_lit_expr"
      (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec) := by
  have hnd := lkSfRtLiveMod_fns_nodup
  have hΨM0 : ∀ p a b, SpecMono (sfBotCodeSpec p a b) := fun _ _ _ _ _ _ _ _ _ h => h.elim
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
    exact foldFnEnv_le hx1 hdom1 (listNodup_nodup hD.1.1.1.1.1.2) hNotLive
  have h1bLift : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      nm ∉ lkSfTcEngineSccMod.fns.map Fn.name → S.XFree →
      (sfCanonΓ1bPlain lkSfRtLiveMod ro).Has nm S →
      (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro).Has nm S :=
    fun hnin hxf hHas xs m Q X hs => by
      dsimp only [sfCanonΓ2Plain, extendSemEnv]; rw [ite_eq_right hnin]
      exact hHas xs m Q _ (hxf xs m Q X _ hs)
  have hL1Lift : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      nm ∉ lkSfTcEngineSccMod.fns.map Fn.name → S.XFree →
      (sfCanonΓL1 lkSfRtLiveMod ro).Has nm S →
      (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro).Has nm S :=
    fun hnin hxf hHas => h1bLift hnin hxf fun xs m Q X hs =>
      hL1to1b _ _ _ xs m Q X (hHas xs m Q X hs)
  have hLife := sfV2AdBridge_extSem_has_lifecycle_Γ1b apiPlain ro sfBotCodeSpec h2step
  obtain ⟨hIsPtr, hTag, hGet, hGnd, _, _, _, _, _, _⟩ := cb1_has_ro_std3_chain ro hnd
  have hReachMem : ∀ {f : Fn}, (sfTcReachL1Fns.any (·.name == f.name)) = true →
      List.Sublist [f] lkCoreFullMod.fns → sfIsLiveName f.name = true → f ∈ sfTcReachL1Fns := by
    intro f hany hsub hlive
    obtain ⟨g, hg, heq⟩ := List.any_eq_true.mp hany
    have hEq : f = g := cb1_nodup_map_eq hnd
      ((sublist_rtLive_filter_split (lkCore_sub_rtCoreEnv_d2 hsub)).subset
        (List.mem_filter.mpr ⟨List.mem_cons_self, hlive⟩))
      (sfL1L2_checks_all.2.2.2.2.1.subset hg) (beq_iff_eq.mp heq).symm
    exact hEq ▸ hg
  have hDecMem : lk_dec ∈ sfTcReachL1Fns :=
    hReachMem (by t_kernel_rfl) (cb1_sub_filt (·.name == "lk_dec") (by t_kernel_rfl))
      (by t_kernel_rfl)
  have hAppMem : lk_expr_mk_app ∈ sfTcReachL1Fns :=
    hReachMem (by t_kernel_rfl) (cb1_sub_filt (·.name == "lk_expr_mk_app") (by t_kernel_rfl))
      (by t_kernel_rfl)
  have hConstMem : lk_expr_mk_const ∈ sfTcReachL1Fns :=
    hReachMem (by t_kernel_rfl) (cb1_sub_filt (·.name == "lk_expr_mk_const") (by t_kernel_rfl))
      (by t_kernel_rfl)
  have hDecL1 : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_dec" lkDecExtCoreSpec := fun xs m Q X hs =>
    sfMpzBoundLeCompiledEnv_reachL1_le_sfCanonΓL1 ro hΨM0 hDecMem
      (sfMpzBoundLe_lift_asm
        (UnivTcFullAssemblyWpBase.sfAssemblyCore_compiledCalleeEnv sfBotCodeSpec).hDecExt
        xs m Q X hs)
  have hAppL1 : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_mk_app" lkExprMkAppExtSpec :=
    fun xs m Q X hs => sfMpzBoundLeCompiledEnv_reachL1_le_sfCanonΓL1 ro hΨM0 hAppMem
      (sfMpzBoundLe_lift_totalTerm (sfMs_has_exprMkApp sfBotCodeSpec) xs m Q X hs)
  have hConstL1 : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_mk_const" lkExprMkConstExtSpec :=
    fun xs m Q X hs => sfMpzBoundLeCompiledEnv_reachL1_le_sfCanonΓL1 ro hΨM0 hConstMem
      (sfMpzBoundLe_lift_totalTerm (sfMs_has_exprMkConst sfBotCodeSpec) xs m Q X hs)
  have hNatL1 : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_nat_from_u64" lkNatFromU64Spec :=
    sfCanonΓL1_has_db_extra_q ro hnd 22 (by decide) lk_nat_from_u64 rfl (by t_kernel_rfl) rfl
  have hNotTc : ∀ s : Sym, (lkSfTcEngineSccMod.fns.map Fn.name).contains s = false →
      s ∉ lkSfTcEngineSccMod.fns.map Fn.name := fun s hs hmem => by
    have := List.contains_iff_mem.mpr hmem; rw [hs] at this; cases this
  have hInTc : ∀ s : Sym, (lkSfTcEngineSccMod.fns.map Fn.name).contains s = true →
      s ∈ lkSfTcEngineSccMod.fns.map Fn.name := fun _ hs => List.contains_iff_mem.mp hs
  refine ⟨extendSemEnv_xFree _ _ _,
    hL1Lift (hNotTc _ (by t_kernel_rfl)) (fun _ _ _ _ _ h => h) hIsPtr,
    hL1Lift (hNotTc _ (by t_kernel_rfl)) (fun _ _ _ _ _ h => h) hTag,
    hL1Lift (hNotTc _ (by t_kernel_rfl)) (fun _ _ _ _ _ h => h) hGet,
    hL1Lift (hNotTc _ (by t_kernel_rfl)) (fun _ _ _ _ _ h => h) hGnd,
    hL1Lift (hNotTc _ (by t_kernel_rfl)) lkRoNatToU64SafeSpec_xfree
      (sfCanonΓL1_has_ro_nat_to_u64_safe ro hnd),
    hL1Lift (hNotTc _ (by t_kernel_rfl)) lkRoSizedBytesLenSafeSpec_xfree
      (sfCanonΓL1_has_ro_sized_bytes_len_safe ro hnd),
    hL1Lift (hNotTc _ (by t_kernel_rfl)) lkRoSizedBytesCopySafeSpec_xfree
      (sfCanonΓL1_has_ro_sized_bytes_copy_safe ro hnd),
    hL1Lift (hNotTc _ (by t_kernel_rfl)) (fun _ _ _ _ _ h => h) (sfCanonΓL1_has_name_eq_ro ro hnd),
    hL1Lift (hNotTc _ (by t_kernel_rfl)) (fun _ _ _ _ _ h => h)
      (sfCanonΓL1_has_check_expr_std3_mr128 ro hnd),
    hL1Lift (hNotTc _ (by t_kernel_rfl)) (fun _ _ _ _ _ h => h)
      (sfCanonΓL1_has_verify_env_pinned_safe ro hnd),
    hL1Lift (hNotTc _ (by t_kernel_rfl)) (fun _ _ _ _ _ h => h)
      (sfCanonΓL1_has_env_const_proof_fastpath_mr128 ro hnd),
    fun xs m Q _ hs => by
      dsimp only [sfCanonΓ2Plain, extendSemEnv]
      rw [ite_eq_left (hInTc "lk_tc_state_clear_caches" (by t_kernel_rfl))]
      exact sfL2_has_tc_state_clear_caches_v2 apiPlain hL1to1b hnd (by omega) xs m Q _ hs,
    hLife.1, hLife.2.1, hLife.2.2.2.1, hLife.2.2.2.2,
    fun xs m Q _ hs => by
      dsimp only [sfCanonΓ2Plain, extendSemEnv]
      rw [ite_eq_left (hInTc "lk_tc_check" (by t_kernel_rfl))]
      exact hs,
    fun xs m Q _ hs => by
      dsimp only [sfCanonΓ2Plain, extendSemEnv]
      rw [ite_eq_left (hInTc "lk_tc_is_def_eq" (by t_kernel_rfl))]
      exact hs,
    hLife.2.2.1,
    hL1Lift (hNotTc _ (by t_kernel_rfl)) (fun _ _ _ _ _ h => h) hDecL1,
    hL1Lift (hNotTc _ (by t_kernel_rfl)) (fun _ _ _ _ _ h => h) hNatL1,
    hL1Lift (hNotTc _ (by t_kernel_rfl)) (fun _ _ _ _ _ h => h) (sfCanonΓL1_has_list_nil ro hnd),
    hL1Lift (hNotTc _ (by t_kernel_rfl)) (fun _ _ _ _ _ h => h) hAppL1,
    hL1Lift (hNotTc _ (by t_kernel_rfl)) (fun _ _ _ _ _ h => h) hConstL1,
    h1bLift (hNotTc _ (by t_kernel_rfl)) (fun _ _ _ _ _ h => h)
      (sfCanonΓ1bPlain_has_mk_nat_lit_mr128 ro)⟩

end

/-! ## 4. Zero-`hEnvSub` Kissat `sfV2AccelCbEnv` Lift (`sfV2AccelCbEnv_has_accel_cb_kissat_safe`) -/

private theorem cb1_false_mono {as bs : List Ty} :
    SpecMono (as := as) (bs := bs) (fun _ _ _ _ => False) :=
  fun _ _ _ _ _ _ hf => False.elim hf

private theorem cb1_false_has {Γ : Env} {nm : Sym} {as bs : List Ty} :
    Γ.Has nm (as := as) (bs := bs) (fun _ _ _ _ => False) :=
  fun _ _ _ _ hf => False.elim hf

private theorem cb1_v2Clear_mono : SpecMono v2TcClearCachesSpec := by
  rintro ⟨stRaw, ⟨⟩⟩ m Q1 Q2 _ _ ⟨rt, pool, envRaw, H, ext, rest, td, F, h1, h2, h3, hm, hk⟩ hi
  exact ⟨rt, pool, envRaw, H, ext, rest, td, F, h1, h2, h3, hm,
    fun H' td' m' a b c d e f hm' => hi _ _ (hk H' td' m' a b c d e f hm')⟩

private theorem cb1_lift_base {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env} {fs : List Fn}
    (hxb : EnvXFree Γ) {g : Sym} {as bs : List Ty} {S : Spec as bs} (h : Γ.Has g S)
    (hnin : g ∉ fs.map Fn.name) : (foldFnEnv ro Ψ Γ fs).Has g S := by
  intro xs m Q X hs
  rw [foldFnEnv_eq_of_not_mem hnin]
  exact hxb g as bs xs m Q X (fun _ _ _ _ => False) (h xs m Q X hs)

private theorem cb1_lift_prefix {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env} {pre post : List Fn}
    (hxb : EnvXFree Γ) {g : Sym} {as bs : List Ty} {S : Spec as bs}
    (h : (foldFnEnv ro Ψ Γ pre).Has g S) (hnin : g ∉ post.map Fn.name) :
    (foldFnEnv ro Ψ Γ (pre ++ post)).Has g S := by
  rw [foldFnEnv_append ro Ψ hxb]
  exact cb1_lift_base (foldFnEnv_xFree _ _ _ _) h hnin

private theorem cb1_func_wp_to_wpRoInd {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {as rs : List Ty}
    {f : Func as rs} {xs : Tup Val as} {m : Mem 64} {Q : Post rs}
    (h : Func.wp Γ f xs m Q (fun _ _ _ _ => False)) :
    Func.wpRoInd ro Γ Ψ f xs m Q (fun _ _ _ _ => False) :=
  wpRoInd_conseq ⟨⟨fun _ _ h => by simp [RoState.empty] at h,
      fun _ _ h => by simp [RoState.empty] at h⟩, fun _ _ h => by simp [RoState.empty] at h⟩
    (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => False.elim h)
    (fun _ _ h => h) (fun _ _ _ _ h => h) _ m ((wp_iff_wpRoInd_empty _ m).mp h)

private theorem cb1_roIsPtr_mono : SpecMono lkRoIsPtrSpec := fun _ _ _ _ _ _ h hi => hi _ _ h

private theorem cb1_roObjTag_mono : SpecMono lkRoObjTagSpec := by
  rintro ⟨o, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  rcases h with ⟨h0, hQ⟩ | ⟨h1, hQ⟩ | ⟨hdr, R, h0, h1, hm, hQ⟩
  · exact Or.inl ⟨h0, hi _ _ hQ⟩
  · exact Or.inr (Or.inl ⟨h1, hi _ _ hQ⟩)
  · exact Or.inr (Or.inr ⟨hdr, R, h0, h1, hm, hi _ _ hQ⟩)

private theorem cb1_roCtorGet_mono : SpecMono lkRoCtorGetSpec := by
  rintro ⟨p, idx, ⟨⟩⟩ m Q1 Q2 _ _ ⟨v, R, hm, h⟩ hi; exact ⟨v, R, hm, hi _ _ h⟩

private theorem cb1_roExprGnd_mono : SpecMono lkRoExprIsGroundSpec := by
  rintro ⟨o, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  rcases h with ⟨h1, hq⟩ | ⟨hdr, R, a, b, c, d, hq⟩ | ⟨hdr, d, R, a, b, c, e, hq⟩
  · exact Or.inl ⟨h1, hi _ _ hq⟩
  · exact Or.inr (Or.inl ⟨hdr, R, a, b, c, d, hi _ _ hq⟩)
  · exact Or.inr (Or.inr ⟨hdr, d, R, a, b, c, e, hi _ _ hq⟩)

private theorem cb1_fp_mono :
    SpecMono (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
      (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec) := by
  have hEqM : Env.Std3CleanCacheWp.ScSpecMono lkExprEqualHeapSpec :=
    fun _ _ _ _ _ _ ⟨M, H, addrs, F, ea, eb, regs, live, mR, h1, h2, h3, h4, h5, h6, h7, h8, h9,
      hQ⟩ hi => ⟨M, H, addrs, F, ea, eb, regs, live, mR, h1, h2, h3, h4, h5, h6, h7, h8, h9,
      fun res regs' m' hg hm hr => hi _ _ (hQ res regs' m' hg hm hr)⟩
  rintro ⟨rt0, pool0, env0, po0, et0, ⟨⟩⟩ m0 Q1 Q2 _ _ h hi
  refine Env.Std3CleanCacheWp.scCps_mono Env.Std3CleanCacheWp.lkEnvCleanValidSpec_mono h
    fun ⟨cv, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases hb : cv = 0#32 ∨ po0 = 0#64 ∨ (po0 &&& 1#64) ≠ 0#64 ∨ et0 = 0#64 ∨ (et0 &&& 1#64) ≠ 0#64
  · rw [ite_eq_left hb] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right hb] at h1 ⊢
  refine Env.Std3CleanCacheWp.scCps_mono (fun ⟨p, ⟨⟩⟩ m Q1 Q2 _ _ h hi => by
    dsimp only [lkObjTagSpec] at h ⊢; by_cases hsc : isTaggedScalar p = true
    · rw [ite_eq_left hsc] at h ⊢; exact hi _ _ h
    · rw [ite_eq_right hsc] at h ⊢; rcases h with ⟨hdr, R, hm, hq⟩; exact ⟨hdr, R, hm, hi _ _ hq⟩)
    h1 fun ⟨tg, ⟨⟩⟩ m2 h2 => ?_; dsimp only at h2 ⊢
  by_cases ht4 : tg ≠ 4#32; · rw [ite_eq_left ht4] at h2 ⊢; exact hi _ _ h2
  rw [ite_eq_right ht4] at h2 ⊢
  refine Env.Std3CleanCacheWp.scCps_mono (fun ⟨_, _, ⟨⟩⟩ _ _ _ _ _ ⟨v, R, hm, hq⟩ hi =>
    ⟨v, R, hm, hi _ _ hq⟩) h2 fun ⟨us, ⟨⟩⟩ m3 h3 => ?_; dsimp only at h3 ⊢
  by_cases hu1 : us ≠ 1#64; · rw [ite_eq_left hu1] at h3 ⊢; exact hi _ _ h3
  rw [ite_eq_right hu1] at h3 ⊢
  refine Env.Std3CleanCacheWp.scCps_mono (fun ⟨_, _, ⟨⟩⟩ _ _ _ _ _ ⟨v, R, hm, hq⟩ hi =>
    ⟨v, R, hm, hi _ _ hq⟩) h3 fun ⟨nm, ⟨⟩⟩ m4 h4 => ?_
  refine Env.Std3CleanCacheWp.scCps_mono Env.Std3CleanCacheWp.lkEnvFindCleanCinfoSpec_mono h4
    fun ⟨ci, ⟨⟩⟩ m5 h5 => ?_; dsimp only at h5 ⊢
  by_cases hci : ci = 0#64; · rw [ite_eq_left hci] at h5 ⊢; exact hi _ _ h5
  rw [ite_eq_right hci] at h5 ⊢
  refine Env.Std3CleanCacheWp.scCps_mono (fun _ _ _ _ _ _ ⟨a, b, c, R1, R2, R3, h1, h2, h3, hq⟩
    hi => ⟨a, b, c, R1, R2, R3, h1, h2, h3, hi _ _ hq⟩) h5 fun ⟨lps, ⟨⟩⟩ m6 h6 => ?_
  dsimp only at h6 ⊢
  by_cases hlp : lps ≠ 1#64; · rw [ite_eq_left hlp] at h6 ⊢; exact hi _ _ h6
  rw [ite_eq_right hlp] at h6 ⊢
  refine Env.Std3CleanCacheWp.scCps_mono (fun _ _ _ _ _ _ ⟨a, b, c, R1, R2, R3, h1, h2, h3, hq⟩
    hi => ⟨a, b, c, R1, R2, R3, h1, h2, h3, hi _ _ hq⟩) h6 fun ⟨cty, ⟨⟩⟩ m7 h7 => ?_
  refine Env.Std3CleanCacheWp.scCps_mono lkScFastAppLitEqMr128Spec_mono h7
    fun ⟨feq, ⟨⟩⟩ m8 h8 => ?_; dsimp only at h8 ⊢
  by_cases hfe : feq ≠ 0#32; · rw [ite_eq_left hfe] at h8 ⊢; exact hi _ _ h8
  rw [ite_eq_right hfe] at h8 ⊢
  by_cases hrt : rt0 = 0#64; · rw [ite_eq_left hrt] at h8 ⊢; exact hi _ _ h8
  rw [ite_eq_right hrt] at h8 ⊢
  exact Env.Std3CleanCacheWp.scCps_mono hEqM h8 fun _ _ hq => hi _ _ hq

private theorem cb1_tcInit_mono : SpecMono lkTcInitSpec := by
  rintro ⟨tc, st, saf, mrd, fl, hk, ⟨⟩⟩ m Q1 Q2 _ _ ⟨p, R, hm, h⟩ hi
  exact ⟨p, R, hm, fun m' hm' => hi _ _ (h m' hm')⟩

private theorem cb1_dec_mono : SpecMono lkDecExtCoreSpec :=
  fun _ _ _ _ _ _ h hi => UnivTcCicEnvWpZoneEx.lkDecExtCoreSpec_mono h hi

private theorem cb1_exprMkApp_mono : SpecMono lkExprMkAppExtSpec :=
  fun _ _ _ _ _ _ h hi => UnivTcCicEnvWpCtors.lkExprMkAppExtSpec_mono h hi

private theorem cb1_exprMkConst_mono : SpecMono lkExprMkConstExtSpec :=
  fun _ _ _ _ _ _ h hi => UnivTcCicEnvWpCtors.lkExprMkConstExtSpec_mono h hi

private theorem cb1_mkNatLit_mono :
    SpecMono (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec) := by
  rintro ⟨rt, n, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkCpp0MkNatLitExprSpec] at h ⊢
  refine lkCps_mono (S := lkLitMkExtSpec 0) (fun _ _ _ _ _ _ h1 hi1 => lkLitMkExtSpec_mono h1 hi1) h
    fun ⟨lit, ⟨⟩⟩ m1 h1 => ?_
  dsimp only at h1 ⊢
  by_cases hl : lit = 0#64
  · rw [ite_eq_left hl] at h1 ⊢; exact hi _ _ h1
  · rw [ite_eq_right hl] at h1 ⊢
    exact lkCps_mono (S := lkExprMkLitExtSpec)
      (fun _ _ _ _ _ _ h2 hi2 => lkExprMkLitExtSpec_mono h2 hi2) h1 hi

private theorem cb1_natU64_mono : SpecMono lkNatFromU64Spec := by
  rintro ⟨rt, n, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkNatFromU64Spec] at h ⊢
  by_cases hle : n.toNat ≤ lkMaxSmallNat
  · rw [ite_eq_left hle] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right hle] at h ⊢
    rcases h with ⟨regs, live, rm, R, hm, hk⟩
    exact ⟨regs, live, rm, R, hm, fun r m' hr => hi _ _ (hk r m' hr)⟩

private theorem cb1_allocCopySafe_mono :
    SpecMono (lkSfNbAllocCopyBufSpec c0MheapMallocSpec c0MheapFreeSpec
      lkRoSizedBytesCopySafeSpec) := by
  rintro ⟨rt, sn, ls, ⟨⟩⟩ m Q1 Q2 _ _ ⟨len, R0, hm0, h0⟩ hi
  refine ⟨len, R0, hm0, lkCps_mono c0MheapMallocSpec_mono_d2 h0 fun ⟨buf, ⟨⟩⟩ m1 h1 => ?_⟩
  dsimp only at h1 ⊢
  by_cases hb : buf = 0#64
  · rw [ite_eq_left hb] at h1 ⊢; exact hi _ _ h1
  · rw [ite_eq_right hb] at h1 ⊢
    refine lkCps_mono lkRoSizedBytesCopySafeSpec_mono h1 fun ⟨ok, ⟨⟩⟩ m2 h2 => ?_
    dsimp only at h2 ⊢
    by_cases hok : ok = 0#32
    · rw [ite_eq_left hok] at h2 ⊢
      exact lkCps_mono c0MheapFreeSpec_mono_d2 h2 fun () m3 h3 => hi _ _ h3
    · rw [ite_eq_right hok] at h2 ⊢
      rcases h2 with ⟨gotLen, R2, hm2, h3⟩
      refine ⟨gotLen, R2, hm2, ?_⟩
      by_cases hg : gotLen ≠ len
      · rw [ite_eq_left hg] at h3 ⊢
        exact lkCps_mono c0MheapFreeSpec_mono_d2 h3 fun () m3 h4 => hi _ _ h4
      · rw [ite_eq_right hg] at h3 ⊢; exact hi _ _ h3

private theorem cb1_allocWork_mono :
    SpecMono (lkSfNbAllocZeroWorkSpec c0MheapMallocSpec lkSfNbZeroBytesSpec) := by
  rintro ⟨rt, len, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  refine lkCps_mono c0MheapMallocSpec_mono_d2 h fun ⟨p, ⟨⟩⟩ m1 h1 => ?_
  dsimp only at h1 ⊢
  by_cases hp : p = 0#64
  · rw [ite_eq_left hp] at h1 ⊢; exact hi _ _ h1
  · rw [ite_eq_right hp] at h1 ⊢
    exact lkCps_mono lkSfNbZeroBytesSpec_mono h1 fun () m2 h2 => hi _ _ h2

private theorem cb1_mkAppBn_mono :
    SpecMono (lkSfNbMkAppBorrowedNatSpec lkIncSpec
      (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec) lkExprMkAppExtSpec) := by
  rintro ⟨rt, hd, nat, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  exact lkCps_mono TypeChecker.EngineWpState.lkIncSpec_mono h fun () m1 h1 =>
    lkCps_mono cb1_mkNatLit_mono h1 fun ⟨eN, ⟨⟩⟩ m2 h2 => by
      dsimp only at h2 ⊢; by_cases h0 : eN = 0#64
      · rw [ite_eq_left h0] at h2 ⊢; exact hi _ _ h2
      · rw [ite_eq_right h0] at h2 ⊢
        exact lkCps_mono TypeChecker.EngineWpState.lkIncSpec_mono h2 fun () m3 h3 =>
          lkCps_mono cb1_exprMkApp_mono h3 hi

private theorem cb1_cbPreAccel_wf : ∀ f ∈ lkSfV2CbPreAccel_fns, f.Wf := by
  intro f hf
  dsimp only [lkSfV2CbPreAccel_fns] at hf
  simp only [List.mem_append] at hf
  rcases hf with ((h1 | h2) | h3) | h4
  · exact lkSfV2NbHelper_fns_wf f h1
  · rw [List.mem_singleton.mp h2]
    exact lkSfV2SimpleInd_fns_wf lk_sf_v2_sync_ctx_env
      (by dsimp only [lkSfV2SimpleInd_fns, lkSfV2SyncSrc_fns]; simp)
  · exact lkSfV2ModeVSrc_fns_wf f h3
  · exact lkSfV2NbCbSrc_fns_wf f h4

private theorem cb1_roDisj_mono {roMem : Mem 64} {as bs : List Ty} {S : Spec as bs}
    (hS : SpecMono S) :
    SpecMono (fun xs m Q X => m.inter roMem = ∅ ∧
      S xs m (fun r m' => m'.inter roMem = ∅ → Q r m') X) :=
  fun xs m _ _ X1 X2 ⟨hd, hs⟩ hi =>
    ⟨hd, hS xs m _ _ X1 X2 hs fun r m' hq hd' => hi r m' (hq hd')⟩

private def cb1_p6 : List Fn :=
  lkSfV2NbHelper_fns ++ [lk_sf_v2_sync_ctx_env] ++ lkSfV2ModeVSrc_fns ++
    [lk_sf_v2_nb_verify_exp_ty, lk_sf_v2_nb_check_proof, lk_sf_v2_nb_cb_gates,
     lk_sf_v2_native_bin_cb, lk_sf_v2_is_ba_mk_name, lk_sf_v2_nb5_table_find,
     lk_sf_v2_nb5_recognize]

private def cb1_p7 : List Fn := cb1_p6 ++ [lk_sf_v2_nb5_check_proof]

private def cb1_p8 : List Fn := cb1_p7 ++ [lk_sf_v2_nb5_run_bin]

private theorem cb1_p7_wf : ∀ f ∈ cb1_p7, f.Wf := fun f hf => cb1_cbPreAccel_wf f (by
  have heq : lkSfV2CbPreAccel_fns = cb1_p7 ++ [lk_sf_v2_nb5_run_bin, lk_sf_v2_native_bin5_cb] := by
    dsimp only [lkSfV2CbPreAccel_fns, lkSfV2NbCbSrc_fns, cb1_p7, cb1_p6]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [heq]; exact List.mem_append_left _ hf)

private theorem cb1_p8_wf : ∀ f ∈ cb1_p8, f.Wf := fun f hf => cb1_cbPreAccel_wf f (by
  have heq : lkSfV2CbPreAccel_fns = cb1_p8 ++ [lk_sf_v2_native_bin5_cb] := by
    dsimp only [lkSfV2CbPreAccel_fns, lkSfV2NbCbSrc_fns, cb1_p8, cb1_p7, cb1_p6]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [heq]; exact List.mem_append_left _ hf)

private theorem cb1_nb5_prefix (ro : RoState) (Ψ : CodeSpecEnv) (Γbase : Env)
    (hxb : EnvXFree Γbase)
    {S_chk : Spec [i64, i64, i64] [i64]} {S_deq : Spec [i64, i64, i64] [i32]}
    (hCkM : SpecMono S_chk) (hDqM : SpecMono S_deq)
    (hIp : Γbase.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTg : Γbase.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGt : Γbase.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGd : Γbase.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hNu : Γbase.Has "lk_ro_nat_to_u64" lkRoNatToU64SafeSpec)
    (hSl : Γbase.Has "lk_ro_sized_bytes_len" lkRoSizedBytesLenSafeSpec)
    (hSc : Γbase.Has "lk_ro_sized_bytes_copy" lkRoSizedBytesCopySafeSpec)
    (hNe : Γbase.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hFp : Γbase.Has "lk_env_const_proof_fastpath"
      (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
        (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec))
    (hClr : Γbase.Has "lk_tc_state_clear_caches" v2TcClearCachesSpec)
    (hMal : Γbase.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γbase.Has "c0_mheap_free" c0MheapFreeSpec)
    (hInit : Γbase.Has "lk_tc_init" lkTcInitSpec)
    (hTd : Γbase.Has "lk_tc_destroy" lkTcDestroyExtCoreSpec)
    (hChk : Γbase.Has "lk_tc_check" S_chk) (hDeq : Γbase.Has "lk_tc_is_def_eq" S_deq)
    (hInc : Γbase.Has "lk_inc" lkIncSpec) (hDec : Γbase.Has "lk_dec" lkDecExtCoreSpec)
    (hNil : Γbase.Has "lk_list_nil" lkSfListNilSpec)
    (hApp : Γbase.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hMc : Γbase.Has "lk_expr_mk_const" lkExprMkConstExtSpec)
    (hMkLit : Γbase.Has "lk_cpp0_mk_nat_lit_expr"
      (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)) :
    let S_ml := lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec
    let S_bn := lkSfNbMkAppBorrowedNatSpec lkIncSpec S_ml lkExprMkAppExtSpec
    let S_fp := lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
      (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec
    let S_ver := lkSfV2NbVerifyExpTySpec S_fp (lkSfSyncCtxEnvSpec v2TcClearCachesSpec)
      c0MheapMallocSpec c0MheapFreeSpec lkTcInitSpec lkTcDestroyExtCoreSpec S_chk S_deq
      lkDecExtCoreSpec
    let S_isBa := lkSfV2IsBaMkNameSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoCtorGetSpec
    (foldFnEnv ro Ψ Γbase cb1_p7).Has "lk_sf_nb_alloc_copy_buf"
      (lkSfNbAllocCopyBufSpec c0MheapMallocSpec c0MheapFreeSpec lkRoSizedBytesCopySafeSpec) ∧
    (foldFnEnv ro Ψ Γbase cb1_p7).Has "lk_sf_nb_alloc_zero_work"
      (lkSfNbAllocZeroWorkSpec c0MheapMallocSpec lkSfNbZeroBytesSpec) ∧
    (foldFnEnv ro Ψ Γbase lkSfV2CbPreAccel_fns).Has "lk_sf_v2_mode_v_cb"
      (lkSfModeVCbSpec (fun _ _ _ _ => False) (fun _ _ _ _ => False)) ∧
    (foldFnEnv ro Ψ Γbase lkSfV2CbPreAccel_fns).Has "lk_sf_v2_native_bin_cb"
      (lkSfV2NativeBinCbSpec (fun _ _ _ _ => False) (fun _ _ _ _ => False)) ∧
    (foldFnEnv ro Ψ Γbase cb1_p8).Has "lk_sf_v2_is_ba_mk_name" S_isBa ∧
    (foldFnEnv ro Ψ Γbase cb1_p8).Has "lk_sf_v2_nb5_recognize"
      (lkSfV2Nb5RecognizeSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoExprIsGroundSpec
        lkRoCtorGetSpec Env.ProofsUpstreamBase.lkNameEqSpec
        (lkSfV2Nb5TableFindSpec ro (lkSfNbFindSegStartSpec ro) (lkSfNbStrEqSliceRealSpec ro))
        S_isBa lkRoNatToU64SafeSpec lkRoSizedBytesLenSafeSpec) ∧
    (foldFnEnv ro Ψ Γbase cb1_p8).Has "lk_sf_v2_nb5_check_proof"
      (lkSfV2Nb5CheckProofSpec lkRoCtorGetSpec lkIncSpec lkExprMkConstExtSpec S_bn
        lkExprMkAppExtSpec lkDecExtCoreSpec S_ver) := by
  have hL : ∀ (pre suf : List Fn), lkSfV2NbHelper_fns = pre ++ suf →
      ∀ (f : Fn) {S : Spec f.as f.rs}, S.XFree →
      (∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
        Func.wpRoInd ro (foldFnEnv ro Ψ Γbase pre) Ψ f.body xs m Q (fun _ _ _ _ => False)) →
      f.name ∉ suf.tail.map Fn.name → suf.head? = some f →
      (sfV2CbNbHelperEnv ro Ψ Γbase).Has f.name S := by
    intro pre suf hEq f S hxf hwp hnin hhd
    cases suf with
    | nil => cases hhd
    | cons f0 tl =>
      simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
      unfold sfV2CbNbHelperEnv; rw [hEq]
      exact foldFnEnv_has_of_wpRoInd_split (pre := pre) (post := tl) hxb hnin hwp hxf
  have hStr4 : (sfV2CbNbHelperEnv ro Ψ Γbase).Has "lk_sf_nb_ro_str_eq_slice"
      (lkSfNbStrEqSliceRealSpec ro) :=
    hL [] lkSfV2NbHelper_fns rfl lk_sf_nb_ro_str_eq_slice (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_sf_nb_ro_str_eq_slice_wp ro _ Ψ cb1_roIsPtr_mono cb1_roObjTag_mono
        (cb1_lift_base hxb hIp (by decide)) (cb1_lift_base hxb hTg (by decide)) xs m Q _ hs)
      (by decide) rfl
  have hFs4 : (sfV2CbNbHelperEnv ro Ψ Γbase).Has "lk_sf_nb_find_seg_start"
      (lkSfNbFindSegStartSpec ro) :=
    hL (lkSfV2NbHelper_fns.take 1) (lkSfV2NbHelper_fns.drop 1) (List.take_append_drop 1 _).symm
      lk_sf_nb_find_seg_start (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_sf_nb_find_seg_start_wp ro _ Ψ xs m Q _ hs) (by decide) rfl
  have hZb : (foldFnEnv ro Ψ Γbase (lkSfV2NbHelper_fns.take 5)).Has "lk_sf_nb_zero_bytes"
      lkSfNbZeroBytesSpec :=
    foldFnEnv_has_of_wpRoInd_split (pre := lkSfV2NbHelper_fns.take 4) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_nb_zero_bytes_wp ro _ Ψ xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hBn : (sfV2CbNbHelperEnv ro Ψ Γbase).Has "lk_sf_nb_mk_app_borrowed_nat" _ :=
    hL (lkSfV2NbHelper_fns.take 7) (lkSfV2NbHelper_fns.drop 7) (List.take_append_drop 7 _).symm
      lk_sf_nb_mk_app_borrowed_nat (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_sf_nb_mk_app_borrowed_nat_wp ro _ Ψ
        TypeChecker.EngineWpState.lkIncSpec_mono cb1_mkNatLit_mono cb1_exprMkApp_mono
        (cb1_lift_base hxb hInc (by decide)) (cb1_lift_base hxb hMkLit (by decide))
        (cb1_lift_base hxb hApp (by decide)) xs m Q _ hs) (by decide) rfl
  have hAc : (sfV2CbNbHelperEnv ro Ψ Γbase).Has "lk_sf_nb_alloc_copy_buf" _ :=
    hL (lkSfV2NbHelper_fns.take 10) (lkSfV2NbHelper_fns.drop 10) (List.take_append_drop 10 _).symm
      lk_sf_nb_alloc_copy_buf (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_sf_nb_alloc_copy_buf_wp ro _ Ψ c0MheapMallocSpec_mono_d2
        c0MheapFreeSpec_mono_d2 lkRoSizedBytesCopySafeSpec_mono
        (cb1_lift_base hxb hMal (by decide)) (cb1_lift_base hxb hFree (by decide))
        (cb1_lift_base hxb hSc (by decide)) xs m Q _ hs) (by decide) rfl
  have hAw : (sfV2CbNbHelperEnv ro Ψ Γbase).Has "lk_sf_nb_alloc_zero_work" _ :=
    hL (lkSfV2NbHelper_fns.take 11) (lkSfV2NbHelper_fns.drop 11) (List.take_append_drop 11 _).symm
      lk_sf_nb_alloc_zero_work (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_sf_nb_alloc_zero_work_wp ro _ Ψ c0MheapMallocSpec_mono_d2
        lkSfNbZeroBytesSpec_mono (cb1_lift_base hxb hMal (by decide))
        (by
          have heq : lkSfV2NbHelper_fns.take 11 =
              lkSfV2NbHelper_fns.take 5 ++ (lkSfV2NbHelper_fns.drop 5).take 6 := by
            dsimp only [lkSfV2NbHelper_fns]; rfl
          rw [heq]; exact cb1_lift_prefix hxb hZb (by decide)) xs m Q _ hs) (by decide) rfl
  let preH := lkSfV2NbHelper_fns
  let preSync := preH ++ [lk_sf_v2_sync_ctx_env]
  let preMV := preSync ++ lkSfV2ModeVSrc_fns
  let p0 := preMV ++ [lk_sf_v2_nb_verify_exp_ty]
  let p3 := p0 ++ [lk_sf_v2_nb_check_proof, lk_sf_v2_nb_cb_gates, lk_sf_v2_native_bin_cb]
  let p4 := p3 ++ [lk_sf_v2_is_ba_mk_name]
  let p5 := p4 ++ [lk_sf_v2_nb5_table_find]
  let p6 := p5 ++ [lk_sf_v2_nb5_recognize]
  let p7 := p6 ++ [lk_sf_v2_nb5_check_proof]
  let p8 := p7 ++ [lk_sf_v2_nb5_run_bin]
  have hLiftH : ∀ {post : List Fn} {g as bs} {S : Spec as bs},
      (sfV2CbNbHelperEnv ro Ψ Γbase).Has g S → g ∉ post.map Fn.name →
      (foldFnEnv ro Ψ Γbase (preH ++ post)).Has g S := fun hg hnin => cb1_lift_prefix hxb hg hnin
  have hSync : (foldFnEnv ro Ψ Γbase preSync).Has "lk_sf_v2_sync_ctx_env"
      (lkSfSyncCtxEnvSpec v2TcClearCachesSpec) :=
    foldFnEnv_has_of_wpRoInd_split (pre := preH) (post := []) hxb (by decide)
      (fun xs m Q hs => cb1_func_wp_to_wpRoInd (lk_sf_v2_sync_ctx_env_wp _ cb1_v2Clear_mono
        (cb1_lift_base hxb hClr (by decide)) xs m Q _ hs)) (fun _ _ _ _ _ h => h)
  have hMvPre : (foldFnEnv ro Ψ Γbase preMV).Has "lk_sf_v2_mode_v_cb"
      (lkSfModeVCbSpec (fun _ _ _ _ => False) (fun _ _ _ _ => False)) := by
    let preMV6 := preSync ++
      [lk_sf_v2_mk_cs_app3, lk_sf_v2_mk_expected_cs_type, lk_sf_v2_mode_v_check_proof,
       lk_sf_v2_mode_v_run_jit, lk_sf_v2_mode_v_exec, lk_sf_v2_mode_v_cb_gates]
    have heq : preMV = preMV6 ++ [lk_sf_v2_mode_v_cb] := by
      dsimp only [preMV, preMV6, lkSfV2ModeVSrc_fns]; simp [List.append_assoc]
    rw [heq]
    exact foldFnEnv_has_of_wpRoInd_split (pre := preMV6) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_mode_v_cb_wp ro _ Ψ cb1_false_mono cb1_false_mono
        cb1_false_has cb1_false_has xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hMv : (foldFnEnv ro Ψ Γbase lkSfV2CbPreAccel_fns).Has "lk_sf_v2_mode_v_cb"
      (lkSfModeVCbSpec (fun _ _ _ _ => False) (fun _ _ _ _ => False)) := by
    have heq : lkSfV2CbPreAccel_fns = preMV ++ lkSfV2NbCbSrc_fns := by
      dsimp only [lkSfV2CbPreAccel_fns, preMV, preSync, preH]
    rw [heq]; exact cb1_lift_prefix hxb hMvPre (by decide)
  have hVerM := lkSfV2NbVerifyExpTySpec_mono cb1_fp_mono (lkSfSyncCtxEnvSpec_mono cb1_v2Clear_mono)
    c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2 cb1_tcInit_mono lkTcDestroyExtCoreSpec_mono
    hCkM hDqM cb1_dec_mono
  have hVer : (foldFnEnv ro Ψ Γbase p0).Has "lk_sf_v2_nb_verify_exp_ty" _ :=
    foldFnEnv_has_of_wpRoInd_split (pre := preMV) (post := []) hxb (by decide)
      (fun xs m Q hs =>
        lk_sf_v2_nb_verify_exp_ty_wp ro _ Ψ cb1_fp_mono (lkSfSyncCtxEnvSpec_mono cb1_v2Clear_mono)
          c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2 cb1_tcInit_mono
          lkTcDestroyExtCoreSpec_mono hCkM hDqM cb1_dec_mono
          (cb1_lift_base hxb hFp (by decide)) (cb1_lift_prefix hxb hSync (by decide))
          (cb1_lift_base hxb hMal (by decide)) (cb1_lift_base hxb hFree (by decide))
          (cb1_lift_base hxb hInit (by decide)) (cb1_lift_base hxb hTd (by decide))
          (cb1_lift_base hxb hNil (by decide)) (cb1_lift_base hxb hChk (by decide))
          (cb1_lift_base hxb hDeq (by decide)) (cb1_lift_base hxb hDec (by decide)) xs m Q _ hs)
      (fun _ _ _ _ _ h => h)
  have hNb4P3 : (foldFnEnv ro Ψ Γbase p3).Has "lk_sf_v2_native_bin_cb"
      (lkSfV2NativeBinCbSpec (fun _ _ _ _ => False) (fun _ _ _ _ => False)) := by
    have heq : p3 = (p0 ++ [lk_sf_v2_nb_check_proof, lk_sf_v2_nb_cb_gates]) ++
        [lk_sf_v2_native_bin_cb] := by dsimp only [p3]; simp [List.append_assoc]
    rw [heq]
    exact foldFnEnv_has_of_wpRoInd_split
      (pre := p0 ++ [lk_sf_v2_nb_check_proof, lk_sf_v2_nb_cb_gates]) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_native_bin_cb_wp ro _ Ψ cb1_false_mono cb1_false_mono
        cb1_false_has cb1_false_has xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hNb4 : (foldFnEnv ro Ψ Γbase lkSfV2CbPreAccel_fns).Has "lk_sf_v2_native_bin_cb"
      (lkSfV2NativeBinCbSpec (fun _ _ _ _ => False) (fun _ _ _ _ => False)) := by
    have heq : lkSfV2CbPreAccel_fns = p3 ++ [lk_sf_v2_is_ba_mk_name, lk_sf_v2_nb5_table_find,
        lk_sf_v2_nb5_recognize, lk_sf_v2_nb5_check_proof, lk_sf_v2_nb5_run_bin,
        lk_sf_v2_native_bin5_cb] := by
      dsimp only [lkSfV2CbPreAccel_fns, lkSfV2NbCbSrc_fns, p3, p0, preMV, preSync, preH]
      simp [List.append_assoc]
    rw [heq]; exact cb1_lift_prefix hxb hNb4P3 (by decide)
  have hBa5 : (foldFnEnv ro Ψ Γbase p4).Has "lk_sf_v2_is_ba_mk_name" _ :=
    foldFnEnv_has_of_wpRoInd_split (pre := p3) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_is_ba_mk_name_wp ro _ Ψ cb1_roIsPtr_mono cb1_roObjTag_mono
        cb1_roCtorGet_mono (cb1_lift_base hxb hIp (by decide)) (cb1_lift_base hxb hTg (by decide))
        (cb1_lift_base hxb hGt (by decide)) xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hTf5 : (foldFnEnv ro Ψ Γbase p5).Has "lk_sf_v2_nb5_table_find" _ :=
    foldFnEnv_has_of_wpRoInd_split (pre := p4) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_nb5_table_find_wp ro _ Ψ (lkSfNbFindSegStartSpec_mono ro)
        (lkSfNbStrEqSliceRealSpec_mono ro)
        (by have heq : p4 = preH ++ ([lk_sf_v2_sync_ctx_env] ++ lkSfV2ModeVSrc_fns ++
              [lk_sf_v2_nb_verify_exp_ty, lk_sf_v2_nb_check_proof, lk_sf_v2_nb_cb_gates,
               lk_sf_v2_native_bin_cb, lk_sf_v2_is_ba_mk_name]) := by
              simp [p4, p3, p0, preMV, preSync, List.append_assoc]
            rw [heq]; exact hLiftH hFs4 (by decide))
        (by have heq : p4 = preH ++ ([lk_sf_v2_sync_ctx_env] ++ lkSfV2ModeVSrc_fns ++
              [lk_sf_v2_nb_verify_exp_ty, lk_sf_v2_nb_check_proof, lk_sf_v2_nb_cb_gates,
               lk_sf_v2_native_bin_cb, lk_sf_v2_is_ba_mk_name]) := by
              simp [p4, p3, p0, preMV, preSync, List.append_assoc]
            rw [heq]; exact hLiftH hStr4 (by decide)) xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hBa5M := lkSfV2IsBaMkNameSpec_mono ro cb1_roIsPtr_mono cb1_roObjTag_mono cb1_roCtorGet_mono
  have hTf5M := lkSfV2Nb5TableFindSpec_mono ro (lkSfNbFindSegStartSpec_mono ro)
    (lkSfNbStrEqSliceRealSpec_mono ro)
  have hRec5 : (foldFnEnv ro Ψ Γbase p6).Has "lk_sf_v2_nb5_recognize" _ :=
    foldFnEnv_has_of_wpRoInd_split (pre := p5) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_nb5_recognize_wp ro _ Ψ cb1_roIsPtr_mono cb1_roObjTag_mono
        cb1_roExprGnd_mono cb1_roCtorGet_mono TypeChecker.EngineWpState.lkNameEqSpec_mono
        hTf5M hBa5M lkRoNatToU64SafeSpec_mono lkRoSizedBytesLenSafeSpec_mono
        (cb1_lift_base hxb hIp (by decide)) (cb1_lift_base hxb hTg (by decide))
        (cb1_lift_base hxb hGd (by decide)) (cb1_lift_base hxb hGt (by decide))
        (cb1_lift_base hxb hNe (by decide)) hTf5
        (cb1_lift_prefix hxb hBa5 (by decide)) (cb1_lift_base hxb hNu (by decide))
        (cb1_lift_base hxb hSl (by decide)) xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hCp5 : (foldFnEnv ro Ψ Γbase p7).Has "lk_sf_v2_nb5_check_proof" _ :=
    foldFnEnv_has_of_wpRoInd_split (pre := p6) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_nb5_check_proof_wp ro _ Ψ cb1_roCtorGet_mono
        TypeChecker.EngineWpState.lkIncSpec_mono cb1_exprMkConst_mono cb1_mkAppBn_mono
        cb1_exprMkApp_mono cb1_dec_mono hVerM
        (cb1_lift_base hxb hGt (by decide)) (cb1_lift_base hxb hInc (by decide))
        (cb1_lift_base hxb hNil (by decide)) (cb1_lift_base hxb hMc (by decide))
        (by have heq : p6 = preH ++ ([lk_sf_v2_sync_ctx_env] ++ lkSfV2ModeVSrc_fns ++
              [lk_sf_v2_nb_verify_exp_ty, lk_sf_v2_nb_check_proof, lk_sf_v2_nb_cb_gates,
               lk_sf_v2_native_bin_cb, lk_sf_v2_is_ba_mk_name, lk_sf_v2_nb5_table_find,
               lk_sf_v2_nb5_recognize]) := by
              simp [p6, p5, p4, p3, p0, preMV, preSync, List.append_assoc]
            rw [heq]; exact hLiftH hBn (by decide))
        (cb1_lift_base hxb hApp (by decide)) (cb1_lift_base hxb hDec (by decide))
        (by have heq : p6 = p0 ++ [lk_sf_v2_nb_check_proof, lk_sf_v2_nb_cb_gates,
              lk_sf_v2_native_bin_cb, lk_sf_v2_is_ba_mk_name, lk_sf_v2_nb5_table_find,
              lk_sf_v2_nb5_recognize] := by simp [p6, p5, p4, p3, List.append_assoc]
            rw [heq]; exact cb1_lift_prefix hxb hVer (by decide)) xs m Q _ hs)
      (fun _ _ _ _ _ h => h)
  have hP7Eq : cb1_p7 = p7 := by
    dsimp only [cb1_p7, cb1_p6, p7, p6, p5, p4, p3, p0, preMV, preSync, preH]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hP8Eq : cb1_p8 = p8 := by
    dsimp only [cb1_p8, p8]; rw [hP7Eq]
  refine ⟨?_, ?_, hMv, hNb4, ?_, ?_, ?_⟩
  · rw [hP7Eq]
    have heq : p7 = preH ++ ([lk_sf_v2_sync_ctx_env] ++ lkSfV2ModeVSrc_fns ++
        [lk_sf_v2_nb_verify_exp_ty, lk_sf_v2_nb_check_proof, lk_sf_v2_nb_cb_gates,
         lk_sf_v2_native_bin_cb, lk_sf_v2_is_ba_mk_name, lk_sf_v2_nb5_table_find,
         lk_sf_v2_nb5_recognize, lk_sf_v2_nb5_check_proof]) := by
        simp only [p7, p6, p5, p4, p3, p0, preMV, preSync, List.append_assoc,
          List.cons_append, List.nil_append]
    rw [heq]; exact hLiftH hAc (by decide)
  · rw [hP7Eq]
    have heq : p7 = preH ++ ([lk_sf_v2_sync_ctx_env] ++ lkSfV2ModeVSrc_fns ++
        [lk_sf_v2_nb_verify_exp_ty, lk_sf_v2_nb_check_proof, lk_sf_v2_nb_cb_gates,
         lk_sf_v2_native_bin_cb, lk_sf_v2_is_ba_mk_name, lk_sf_v2_nb5_table_find,
         lk_sf_v2_nb5_recognize, lk_sf_v2_nb5_check_proof]) := by
        simp only [p7, p6, p5, p4, p3, p0, preMV, preSync, List.append_assoc,
          List.cons_append, List.nil_append]
    rw [heq]; exact hLiftH hAw (by decide)
  · rw [hP8Eq]
    change (foldFnEnv ro Ψ Γbase (p4 ++ [lk_sf_v2_nb5_table_find, lk_sf_v2_nb5_recognize,
      lk_sf_v2_nb5_check_proof, lk_sf_v2_nb5_run_bin])).Has _ _
    exact cb1_lift_prefix hxb hBa5 (by decide)
  · rw [hP8Eq]
    change (foldFnEnv ro Ψ Γbase (p6 ++
      [lk_sf_v2_nb5_check_proof, lk_sf_v2_nb5_run_bin])).Has _ _
    exact cb1_lift_prefix hxb hRec5 (by decide)
  · rw [hP8Eq]; exact cb1_lift_prefix hxb hCp5 (by decide)

public section

/-- **Zero-`hEnvSub` Kissat `sfV2AccelCbEnv` Lift (`sfV2AccelCbEnv_has_accel_cb_kissat_safe`):**
identical to `sfV2AccelCbEnv_has_accel_cb_kissat_mr128` EXCEPT using zero-`hEnvSub`
`lkSfCheckExprStd3SafeSpec` and `lkSfVerifyEnvPinnedSafeSpec` + RO-disjoint `S_rec5`/`S_s3`/
`S_pi`/`S_chk5`/`S_ac`/`S_aw`! -/
theorem sfV2AccelCbEnv_has_accel_cb_kissat_safe (ro : RoState) (Ψ : CodeSpecEnv) (Γbase : Env)
    (hxb : EnvXFree Γbase) (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hPresBase : ∀ g a b xs m P E, m.inter ro.mem = ∅ → Γbase g a b xs m P E →
      Γbase g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoBase : ∀ g a b xs m P Q E, Γbase g a b xs m P E → (∀ r m', P r m' → Q r m') →
      Γbase g a b xs m Q E)
    (hPresΨ : ∀ p a b xs m P E, m.inter ro.mem = ∅ → Ψ p a b xs m P E →
      Ψ p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    {S_chk : Spec [i64, i64, i64] [i64]} {S_deq : Spec [i64, i64, i64] [i32]}
    (hCkM : SpecMono S_chk) (hDqM : SpecMono S_deq)
    (hIp : Γbase.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTg : Γbase.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGt : Γbase.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGd : Γbase.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hNu : Γbase.Has "lk_ro_nat_to_u64" lkRoNatToU64SafeSpec)
    (hSl : Γbase.Has "lk_ro_sized_bytes_len" lkRoSizedBytesLenSafeSpec)
    (hSc : Γbase.Has "lk_ro_sized_bytes_copy" lkRoSizedBytesCopySafeSpec)
    (hNe : Γbase.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hS3 : Γbase.Has "lk_sf_check_expr_std3" lkSfCheckExprStd3SafeSpec)
    (hPi : Γbase.Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedSafeSpec)
    (hFp : Γbase.Has "lk_env_const_proof_fastpath"
      (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
        (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec))
    (hClr : Γbase.Has "lk_tc_state_clear_caches" v2TcClearCachesSpec)
    (hMal : Γbase.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γbase.Has "c0_mheap_free" c0MheapFreeSpec)
    (hInit : Γbase.Has "lk_tc_init" lkTcInitSpec)
    (hTd : Γbase.Has "lk_tc_destroy" lkTcDestroyExtCoreSpec)
    (hChk : Γbase.Has "lk_tc_check" S_chk) (hDeq : Γbase.Has "lk_tc_is_def_eq" S_deq)
    (hInc : Γbase.Has "lk_inc" lkIncSpec) (hDec : Γbase.Has "lk_dec" lkDecExtCoreSpec)
    (hNat : Γbase.Has "lk_nat_from_u64" lkNatFromU64Spec)
    (hNil : Γbase.Has "lk_list_nil" lkSfListNilSpec)
    (hApp : Γbase.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hMc : Γbase.Has "lk_expr_mk_const" lkExprMkConstExtSpec)
    (hMkLit : Γbase.Has "lk_cpp0_mk_nat_lit_expr"
      (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)) :
    let S_ml := lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec
    let S_bn := lkSfNbMkAppBorrowedNatSpec lkIncSpec S_ml lkExprMkAppExtSpec
    let S_fp := lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
      (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec
    let S_ver := lkSfV2NbVerifyExpTySpec S_fp (lkSfSyncCtxEnvSpec v2TcClearCachesSpec)
      c0MheapMallocSpec c0MheapFreeSpec lkTcInitSpec lkTcDestroyExtCoreSpec S_chk S_deq
      lkDecExtCoreSpec
    let S_ac := fun xs m Q X => m.inter ro.mem = ∅ ∧
      lkSfNbAllocCopyBufSpec c0MheapMallocSpec c0MheapFreeSpec lkRoSizedBytesCopySafeSpec
        xs m (fun r m' => m'.inter ro.mem = ∅ → Q r m') X
    let S_aw := fun xs m Q X => m.inter ro.mem = ∅ ∧
      lkSfNbAllocZeroWorkSpec c0MheapMallocSpec lkSfNbZeroBytesSpec
        xs m (fun r m' => m'.inter ro.mem = ∅ → Q r m') X
    let S_isBa := lkSfV2IsBaMkNameSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoCtorGetSpec
    let S_rec5 := fun xs m Q X => m.inter ro.mem = ∅ ∧
      lkSfV2Nb5RecognizeSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoExprIsGroundSpec
        lkRoCtorGetSpec Env.ProofsUpstreamBase.lkNameEqSpec
        (lkSfV2Nb5TableFindSpec ro (lkSfNbFindSegStartSpec ro) (lkSfNbStrEqSliceRealSpec ro))
        S_isBa lkRoNatToU64SafeSpec lkRoSizedBytesLenSafeSpec
        xs m (fun r m' => m'.inter ro.mem = ∅ → Q r m') X
    let S_s3 := fun xs m Q X => m.inter ro.mem = ∅ ∧
      lkSfCheckExprStd3SafeSpec xs m (fun r m' => m'.inter ro.mem = ∅ → Q r m') X
    let S_pi := fun xs m Q X => m.inter ro.mem = ∅ ∧
      lkSfVerifyEnvPinnedSafeSpec xs m (fun r m' => m'.inter ro.mem = ∅ → Q r m') X
    let S_chk5 := fun xs m Q X => m.inter ro.mem = ∅ ∧
      lkSfV2Nb5CheckProofSpec lkRoCtorGetSpec lkIncSpec lkExprMkConstExtSpec S_bn
        lkExprMkAppExtSpec lkDecExtCoreSpec S_ver
        xs m (fun r m' => m'.inter ro.mem = ∅ → Q r m') X
    let S_run5 := lkSfV2Nb5RunBinSpec ro Ψ S_ac S_aw c0MheapFreeSpec lkNatFromU64Spec S_ml
    let S_nb4 := lkSfV2NativeBinCbSpec (fun _ _ _ _ => False) (fun _ _ _ _ => False)
    let S_nb5 := lkSfV2NativeBin5CbSpec S_rec5 S_isBa S_s3 S_pi S_chk5 S_run5
    let S_mv := lkSfModeVCbSpec (fun _ _ _ _ => False) (fun _ _ _ _ => False)
    (sfV2AccelCbEnv ro Ψ Γbase).Has "lk_sf_v2_accel_cb" (lkSfV2AccelCbSpec S_nb4 S_nb5 S_mv) := by
  obtain ⟨hAc7, hAw7, hMv, hNb4, hBa8, hRec8, hCp8⟩ := cb1_nb5_prefix ro Ψ Γbase hxb hCkM hDqM
    hIp hTg hGt hGd hNu hSl hSc hNe hFp hClr hMal hFree hInit hTd hChk hDeq hInc hDec hNil hApp
    hMc hMkLit
  have hPresP7 := v2Drv_foldFnEnv_roDisj_lift hPresBase hPresΨ cb1_p7 cb1_p7_wf
  have hMonoP7 := v2Drv_foldFnEnv_post_mono ro Ψ cb1_p7 Γbase hMonoBase
  have hPresP8 := v2Drv_foldFnEnv_roDisj_lift hPresBase hPresΨ cb1_p8 cb1_p8_wf
  have hMonoP8 := v2Drv_foldFnEnv_post_mono ro Ψ cb1_p8 Γbase hMonoBase
  have hRb5 : (foldFnEnv ro Ψ Γbase cb1_p8).Has "lk_sf_v2_nb5_run_bin" _ :=
    foldFnEnv_has_of_wpRoInd_split (pre := cb1_p7) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_nb5_run_bin_wp ro _ Ψ
        (cb1_roDisj_mono (roMem := ro.mem) cb1_allocCopySafe_mono)
        (cb1_roDisj_mono (roMem := ro.mem) cb1_allocWork_mono) c0MheapFreeSpec_mono_d2
        cb1_natU64_mono cb1_mkNatLit_mono
        (v2Drv_has_roDisj_of_pres hPresP7 hMonoP7 hAc7)
        (v2Drv_has_roDisj_of_pres hPresP7 hMonoP7 hAw7)
        (cb1_lift_base hxb hFree (by decide)) (cb1_lift_base hxb hNat (by decide))
        (cb1_lift_base hxb hMkLit (by decide)) xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hBa5M := lkSfV2IsBaMkNameSpec_mono ro cb1_roIsPtr_mono cb1_roObjTag_mono cb1_roCtorGet_mono
  have hTf5M := lkSfV2Nb5TableFindSpec_mono ro (lkSfNbFindSegStartSpec_mono ro)
    (lkSfNbStrEqSliceRealSpec_mono ro)
  have hVerM := lkSfV2NbVerifyExpTySpec_mono cb1_fp_mono (lkSfSyncCtxEnvSpec_mono cb1_v2Clear_mono)
    c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2 cb1_tcInit_mono lkTcDestroyExtCoreSpec_mono
    hCkM hDqM cb1_dec_mono
  have hRec5M := cb1_roDisj_mono (roMem := ro.mem) (lkSfV2Nb5RecognizeSpec_mono ro
    cb1_roIsPtr_mono cb1_roObjTag_mono cb1_roExprGnd_mono cb1_roCtorGet_mono
    TypeChecker.EngineWpState.lkNameEqSpec_mono hTf5M hBa5M lkRoNatToU64SafeSpec_mono
    lkRoSizedBytesLenSafeSpec_mono)
  have hCp5M := cb1_roDisj_mono (roMem := ro.mem) (lkSfV2Nb5CheckProofSpec_mono cb1_roCtorGet_mono
    TypeChecker.EngineWpState.lkIncSpec_mono cb1_exprMkConst_mono cb1_mkAppBn_mono
    cb1_exprMkApp_mono cb1_dec_mono hVerM)
  have hRb5M := lkSfV2Nb5RunBinSpec_mono ro hΨM
    (cb1_roDisj_mono (roMem := ro.mem) cb1_allocCopySafe_mono)
    (cb1_roDisj_mono (roMem := ro.mem) cb1_allocWork_mono) c0MheapFreeSpec_mono_d2
    cb1_natU64_mono cb1_mkNatLit_mono
  have hMvMono : SpecMono (lkSfModeVCbSpec (fun _ _ _ _ => False) (fun _ _ _ _ => False)) := by
    rintro ⟨rt0, wc0, e0, c0, ⟨⟩⟩ m Q1 Q2 _ _ h hi
    dsimp only [lkSfModeVCbSpec] at h ⊢
    by_cases h0 : rt0 = 0#64 ∨ wc0 = 0#64 ∨ c0 = 0#64 ∨ e0 = 0#64
    · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
    rw [ite_eq_right h0] at h ⊢
    rcases h with ⟨env0, up0, R0, hm0, h1⟩
    refine ⟨env0, up0, R0, hm0, ?_⟩
    by_cases h1c : env0 = 0#64 ∨ up0 ≠ 0#64
    · rw [ite_eq_left h1c] at h1 ⊢; exact hi _ _ h1
    rw [ite_eq_right h1c] at h1 ⊢
    rcases h1 with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, Rm, hm1, h2⟩
    refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, Rm, hm1, ?_⟩
    by_cases h2c : a1 = 0#64 ∨ a2 = 0#64 ∨ a3 = 0#64 ∨ a8 = 0#64 ∨ a5 = 0#64
    · rw [ite_eq_left h2c] at h2 ⊢; exact hi _ _ h2
    rw [ite_eq_right h2c] at h2 ⊢
    rcases h2 with ⟨_, _, _, _, hf⟩; exact False.elim hf
  refine sfV2AccelCbEnv_has_accel_cb ro Ψ Γbase hxb
    (lkSfV2NativeBinCbSpec_mono cb1_false_mono cb1_false_mono)
    (lkSfV2NativeBin5CbSpec_mono hRec5M hBa5M
      (cb1_roDisj_mono (roMem := ro.mem) lkSfCheckExprStd3SafeSpec_mono)
      (cb1_roDisj_mono (roMem := ro.mem) lkSfVerifyEnvPinnedSafeSpec_mono) hCp5M hRb5M)
    hMvMono hNb4 ?_ hMv
  have heq : lkSfV2CbPreAccel_fns = cb1_p8 ++ [lk_sf_v2_native_bin5_cb] := by
    dsimp only [lkSfV2CbPreAccel_fns, lkSfV2NbCbSrc_fns, cb1_p8, cb1_p7, cb1_p6]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [heq]
  exact foldFnEnv_has_of_wpRoInd_split (pre := cb1_p8) (post := []) hxb (by decide)
    (fun xs m Q hs => lk_sf_v2_native_bin5_cb_wp ro _ Ψ hRec5M hBa5M
      (cb1_roDisj_mono (roMem := ro.mem) lkSfCheckExprStd3SafeSpec_mono)
      (cb1_roDisj_mono (roMem := ro.mem) lkSfVerifyEnvPinnedSafeSpec_mono) hCp5M hRb5M
      (v2Drv_has_roDisj_of_pres hPresP8 hMonoP8 hRec8) hBa8
      (v2Drv_has_roDisj_of_pres hPresP8 hMonoP8 (cb1_lift_base hxb hS3 (by decide)))
      (v2Drv_has_roDisj_of_pres hPresP8 hMonoP8 (cb1_lift_base hxb hPi (by decide)))
      (v2Drv_has_roDisj_of_pres hPresP8 hMonoP8 hCp8)
      hRb5 xs m Q _ hs) (fun _ _ _ _ _ h => h)

end

private theorem cb1_cell64_dom_eq (p v1 v2 : BitVec 64) {m1 m2 : Mem 64}
    (h1 : cell64 p v1 m1) (h2 : cell64 p v2 m2) : ∀ k, k ∈ m1 ↔ k ∈ m2 := by
  intro k
  have h1' : m1 = (Int.toBytes 8 v1.toInt).At p := h1.symm
  have h2' : m2 = (Int.toBytes 8 v2.toInt).At p := h2.symm
  rw [h1', h2', ExtHashMap.mem_iff_isSome_getElem?, ExtHashMap.mem_iff_isSome_getElem?,
    get?_At _ _ _ (by rw [Int.toBytes_length]; decide),
    get?_At _ _ _ (by rw [Int.toBytes_length]; decide)]
  simp only [Option.isSome_iff_exists, List.getElem?_eq_some_iff, Int.toBytes_length]
  exact ⟨fun ⟨_, h, _⟩ => ⟨_, h, rfl⟩, fun ⟨_, h, _⟩ => ⟨_, h, rfl⟩⟩

private theorem cb1_disj_not_both {m1 m2 : Mem 64} (hd : m1.inter m2 = ∅) {k : BitVec 64}
    (h1 : k ∈ m1) : k ∉ m2 := fun h2 => by
  have hm : k ∈ m1.inter m2 := by
    rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨h1, h2⟩
  rw [hd] at hm; exact ExtHashMap.not_mem_empty hm

private theorem cb1_cell64_frame_eq {p v1 v2 : BitVec 64} {R : Mem 64 → Prop} {mOther m : Mem 64}
    (h1 : (cell64 p v1 ⋆ Eq mOther) m) (h2 : (cell64 p v2 ⋆ R) m) :
    v1 = v2 ∧ R mOther := by
  obtain ⟨m1, mO, hu1, hd1, hc1, hO⟩ := sep_iff.mp h1; subst hO
  obtain ⟨m2, mR, hu2, hd2, hc2, hR⟩ := sep_iff.mp h2
  have hdom := cb1_cell64_dom_eq p v1 v2 hc1 hc2
  have hReq : mR = mOther := by
    apply ExtHashMap.ext_getElem?; intro k
    by_cases hk : k ∈ m1
    · have hk2 : k ∈ m2 := (hdom k).mp hk
      rw [ExtHashMap.getElem?_eq_none (cb1_disj_not_both hd2 hk2),
        ExtHashMap.getElem?_eq_none (cb1_disj_not_both hd1 hk)]
    · have hk2 : k ∉ m2 := fun h => hk ((hdom k).mpr h)
      have h1k : m[k]? = mOther[k]? := by
        rw [← hu1, ExtHashMap.union_eq, ExtHashMap.getElem?_union, ExtHashMap.getElem?_eq_none hk]
        cases mOther[k]? <;> rfl
      have h2k : m[k]? = mR[k]? := by
        rw [← hu2, ExtHashMap.union_eq, ExtHashMap.getElem?_union, ExtHashMap.getElem?_eq_none hk2]
        cases mR[k]? <;> rfl
      exact h2k.symm.trans h1k
  have hCeq : m1 = m2 := by
    apply ExtHashMap.ext_getElem?; intro k
    by_cases hk : k ∈ m1
    · have hk2 : k ∈ m2 := (hdom k).mp hk
      have h1k : m[k]? = m1[k]? := by
        rw [← hu1, ExtHashMap.union_eq, ExtHashMap.getElem?_union,
          ExtHashMap.getElem?_eq_none (cb1_disj_not_both hd1 hk)]
        cases m1[k]? <;> rfl
      have h2k : m[k]? = m2[k]? := by
        rw [← hu2, ExtHashMap.union_eq, ExtHashMap.getElem?_union,
          ExtHashMap.getElem?_eq_none (cb1_disj_not_both hd2 hk2)]
        cases m2[k]? <;> rfl
      exact h1k.symm.trans h2k
    · have hk2 : k ∉ m2 := fun h => hk ((hdom k).mpr h)
      rw [ExtHashMap.getElem?_eq_none hk, ExtHashMap.getElem?_eq_none hk2]
  have hv : v1 = v2 := Option.some.inj
    ((loadVal_cell64 (R := emp) (by rw [sep_emp]; exact hc1)).symm.trans
      (loadVal_cell64 (R := emp) (by rw [sep_emp]; exact hCeq ▸ hc2)))
  exact ⟨hv, hReq ▸ hR⟩

private theorem cb1_cell64_write_keep {p v1 v2 : BitVec 64} {R : Mem 64 → Prop} {mOther m : Mem 64}
    (h1 : (cell64 p v1 ⋆ Eq mOther) m) (h2 : (cell64 p v2 ⋆ R) m) :
    v1 = v2 ∧ R mOther ∧
    ∀ (v' : BitVec 64) (m' : Mem 64), (cell64 p v' ⋆ Eq mOther) m' → (cell64 p v' ⋆ R) m' := by
  obtain ⟨hv, hR⟩ := cb1_cell64_frame_eq h1 h2
  exact ⟨hv, hR, fun _ _ hm' => sep_mono_r (fun _ he => he ▸ hR) hm'⟩

private theorem cb1_trig_keep_cell {nbTrig : BitVec 64} {mRest m : Mem 64}
    (hKeep : ∃ a0 a1 a2 a3 a4 a5 a6, (lkSfNativeBinTrigMem nbTrig a0 a1 a2 a3 a4 a5 a6 ⋆
      Eq mRest) m)
    {off : BitVec 64}
    (hOff : off = 0#64 ∨ off = 8#64 ∨ off = 16#64 ∨ off = 24#64 ∨ off = 32#64 ∨ off = 40#64 ∨
      off = 48#64) :
    ∃ (old : BitVec 64) (mO : Mem 64),
      (cell64 (nbTrig + off) old ⋆ Eq mO) m ∧
      ∀ (v' : BitVec 64) (m' : Mem 64), (cell64 (nbTrig + off) v' ⋆ Eq mO) m' →
        ∃ b0 b1 b2 b3 b4 b5 b6, (lkSfNativeBinTrigMem nbTrig b0 b1 b2 b3 b4 b5 b6 ⋆
          Eq mRest) m' := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, hm⟩ := hKeep
  unfold lkSfNativeBinTrigMem at hm
  rcases hOff with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [BitVec.add_zero]
    obtain ⟨mC, mO, hu, hd, hC, hO⟩ := sep_iff.mp (by fperm hm : (cell64 nbTrig a0 ⋆ _) m)
    exact ⟨a0, mO, sep_iff.mpr ⟨mC, mO, hu, hd, hC, rfl⟩, fun v' m' hm' =>
      ⟨v', a1, a2, a3, a4, a5, a6, by
        have h1 := sep_mono_r (fun _ he => he ▸ hO) hm'; unfold lkSfNativeBinTrigMem; fperm h1⟩⟩
  · obtain ⟨mC, mO, hu, hd, hC, hO⟩ := sep_iff.mp (by fperm hm : (cell64 (nbTrig + 8#64) a1 ⋆ _) m)
    exact ⟨a1, mO, sep_iff.mpr ⟨mC, mO, hu, hd, hC, rfl⟩, fun v' m' hm' =>
      ⟨a0, v', a2, a3, a4, a5, a6, by
        have h1 := sep_mono_r (fun _ he => he ▸ hO) hm'; unfold lkSfNativeBinTrigMem; fperm h1⟩⟩
  · obtain ⟨mC, mO, hu, hd, hC, hO⟩ := sep_iff.mp (by fperm hm : (cell64 (nbTrig + 16#64) a2 ⋆ _) m)
    exact ⟨a2, mO, sep_iff.mpr ⟨mC, mO, hu, hd, hC, rfl⟩, fun v' m' hm' =>
      ⟨a0, a1, v', a3, a4, a5, a6, by
        have h1 := sep_mono_r (fun _ he => he ▸ hO) hm'; unfold lkSfNativeBinTrigMem; fperm h1⟩⟩
  · obtain ⟨mC, mO, hu, hd, hC, hO⟩ := sep_iff.mp (by fperm hm : (cell64 (nbTrig + 24#64) a3 ⋆ _) m)
    exact ⟨a3, mO, sep_iff.mpr ⟨mC, mO, hu, hd, hC, rfl⟩, fun v' m' hm' =>
      ⟨a0, a1, a2, v', a4, a5, a6, by
        have h1 := sep_mono_r (fun _ he => he ▸ hO) hm'; unfold lkSfNativeBinTrigMem; fperm h1⟩⟩
  · obtain ⟨mC, mO, hu, hd, hC, hO⟩ := sep_iff.mp (by fperm hm : (cell64 (nbTrig + 32#64) a4 ⋆ _) m)
    exact ⟨a4, mO, sep_iff.mpr ⟨mC, mO, hu, hd, hC, rfl⟩, fun v' m' hm' =>
      ⟨a0, a1, a2, a3, v', a5, a6, by
        have h1 := sep_mono_r (fun _ he => he ▸ hO) hm'; unfold lkSfNativeBinTrigMem; fperm h1⟩⟩
  · obtain ⟨mC, mO, hu, hd, hC, hO⟩ := sep_iff.mp (by fperm hm : (cell64 (nbTrig + 40#64) a5 ⋆ _) m)
    exact ⟨a5, mO, sep_iff.mpr ⟨mC, mO, hu, hd, hC, rfl⟩, fun v' m' hm' =>
      ⟨a0, a1, a2, a3, a4, v', a6, by
        have h1 := sep_mono_r (fun _ he => he ▸ hO) hm'; unfold lkSfNativeBinTrigMem; fperm h1⟩⟩
  · obtain ⟨mC, mO, hu, hd, hC, hO⟩ := sep_iff.mp (by fperm hm : (cell64 (nbTrig + 48#64) a6 ⋆ _) m)
    exact ⟨a6, mO, sep_iff.mpr ⟨mC, mO, hu, hd, hC, rfl⟩, fun v' m' hm' =>
      ⟨a0, a1, a2, a3, a4, a5, v', by
        have h1 := sep_mono_r (fun _ he => he ▸ hO) hm'; unfold lkSfNativeBinTrigMem; fperm h1⟩⟩

public section

/-- Value-agreement lemma for two `lkSfNativeBinTrigMem` layouts over the same `m`: if `Eq mRest`
is preserved alongside `lkSfNativeBinTrigMem nbTrig w0..w6`, and another view fixes the 7 cell
values `v0..v6`, then `w_i = v_i` for all `i < 7`! -/
theorem v2Drv_nb5_trig_vals_eq {nbTrig a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 : BitVec 64}
    {mRest m : Mem 64} {R : Mem 64 → Prop}
    (h1 : (lkSfNativeBinTrigMem nbTrig a0 a1 a2 a3 a4 a5 a6 ⋆ Eq mRest) m)
    (h2 : (lkSfNativeBinTrigMem nbTrig b0 b1 b2 b3 b4 b5 b6 ⋆ R) m) :
    (lkSfNativeBinTrigMem nbTrig b0 b1 b2 b3 b4 b5 b6 ⋆ Eq mRest) m := by
  have hEq : ∀ {p x y : BitVec 64} {R1 R2 : Mem 64 → Prop},
      (cell64 p x ⋆ R1) m → (cell64 p y ⋆ R2) m → x = y := by
    intro p x y R1 R2 ha hb
    obtain ⟨m1, mO, hu1, hd1, hc1, _⟩ := sep_iff.mp ha
    exact (cb1_cell64_frame_eq (sep_iff.mpr ⟨m1, mO, hu1, hd1, hc1, rfl⟩) hb).1
  unfold lkSfNativeBinTrigMem at h1 h2
  have e0 := hEq (by fperm h1 : (cell64 nbTrig a0 ⋆ _) m) (by fperm h2 : (cell64 nbTrig b0 ⋆ _) m)
  have e1 := hEq (by fperm h1 : (cell64 (nbTrig + 8#64) a1 ⋆ _) m)
    (by fperm h2 : (cell64 (nbTrig + 8#64) b1 ⋆ _) m)
  have e2 := hEq (by fperm h1 : (cell64 (nbTrig + 16#64) a2 ⋆ _) m)
    (by fperm h2 : (cell64 (nbTrig + 16#64) b2 ⋆ _) m)
  have e3 := hEq (by fperm h1 : (cell64 (nbTrig + 24#64) a3 ⋆ _) m)
    (by fperm h2 : (cell64 (nbTrig + 24#64) b3 ⋆ _) m)
  have e4 := hEq (by fperm h1 : (cell64 (nbTrig + 32#64) a4 ⋆ _) m)
    (by fperm h2 : (cell64 (nbTrig + 32#64) b4 ⋆ _) m)
  have e5 := hEq (by fperm h1 : (cell64 (nbTrig + 40#64) a5 ⋆ _) m)
    (by fperm h2 : (cell64 (nbTrig + 40#64) b5 ⋆ _) m)
  have e6 := hEq (by fperm h1 : (cell64 (nbTrig + 48#64) a6 ⋆ _) m)
    (by fperm h2 : (cell64 (nbTrig + 48#64) b6 ⋆ _) m)
  subst e0; subst e1; subst e2; subst e3; subst e4; subst e5; subst e6
  unfold lkSfNativeBinTrigMem; exact h1

/-- Frame-preservation eliminator for `lkSfV2Nb5RecognizeSpec`: proves that `lk_sf_v2_nb5_recognize`
NEVER writes outside the 7-cell trigger struct `lkSfNativeBinTrigMem nbTrig`, preserving any
separated `Eq mRest` (including exact `Eq mTbl`) byte-for-byte on every return path! -/
theorem v2Drv_nb5_recog_elim_keep (ro : RoState)
    {e ev tbl nE nbTrig : BitVec 64} {mRest m : Mem 64} {Q : Post [i32]}
    (hKeep : ∃ a0 a1 a2 a3 a4 a5 a6, (lkSfNativeBinTrigMem nbTrig a0 a1 a2 a3 a4 a5 a6 ⋆
      Eq mRest) m)
    (hRec : lkCps (lkSfV2Nb5RecognizeSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoExprIsGroundSpec
        lkRoCtorGetSpec Env.ProofsUpstreamBase.lkNameEqSpec
        (lkSfV2Nb5TableFindSpec ro (lkSfNbFindSegStartSpec ro) (lkSfNbStrEqSliceRealSpec ro))
        (lkSfV2IsBaMkNameSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoCtorGetSpec)
        lkRoNatToU64SafeSpec lkRoSizedBytesLenSafeSpec)
      (e, ev, tbl, nE, nbTrig, ())
      (fun r m' =>
        (∃ b0 b1 b2 b3 b4 b5 b6, (lkSfNativeBinTrigMem nbTrig b0 b1 b2 b3 b4 b5 b6 ⋆ Eq mRest) m') →
        Q r m') m) :
    lkCps (lkSfV2Nb5RecognizeSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoExprIsGroundSpec
        lkRoCtorGetSpec Env.ProofsUpstreamBase.lkNameEqSpec
        (lkSfV2Nb5TableFindSpec ro (lkSfNbFindSegStartSpec ro) (lkSfNbStrEqSliceRealSpec ro))
        (lkSfV2IsBaMkNameSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoCtorGetSpec)
        lkRoNatToU64SafeSpec lkRoSizedBytesLenSafeSpec)
      (e, ev, tbl, nE, nbTrig, ()) Q m := by
  let Keep : Mem 64 → Prop := fun mx =>
    ∃ b0 b1 b2 b3 b4 b5 b6, (lkSfNativeBinTrigMem nbTrig b0 b1 b2 b3 b4 b5 b6 ⋆ Eq mRest) mx
  have hRoIp : ∀ {x mx} {P1 P2 : Post [i32]}, Keep mx →
      lkCps lkRoIsPtrSpec (x, ()) P1 mx → (∀ r, P1 r mx → Keep mx → P2 r mx) →
      lkCps lkRoIsPtrSpec (x, ()) P2 mx := fun hK h hi => hi _ h hK
  have hRoTg : ∀ {x mx} {P1 P2 : Post [i32]}, Keep mx →
      lkCps lkRoObjTagSpec (x, ()) P1 mx → (∀ r, P1 r mx → Keep mx → P2 r mx) →
      lkCps lkRoObjTagSpec (x, ()) P2 mx := by
    intro x mx P1 P2 hK h hi
    rcases h with ⟨h1, hq⟩ | ⟨h1, hq⟩ | ⟨hd, R, h1, h2, hm, hq⟩
    · exact Or.inl ⟨h1, hi _ hq hK⟩
    · exact Or.inr (Or.inl ⟨h1, hi _ hq hK⟩)
    · exact Or.inr (Or.inr ⟨hd, R, h1, h2, hm, hi _ hq hK⟩)
  have hRoGd : ∀ {x mx} {P1 P2 : Post [i32]}, Keep mx →
      lkCps lkRoExprIsGroundSpec (x, ()) P1 mx → (∀ r, P1 r mx → Keep mx → P2 r mx) →
      lkCps lkRoExprIsGroundSpec (x, ()) P2 mx := by
    intro x mx P1 P2 hK h hi
    rcases h with ⟨h1, hq⟩ | ⟨hd, R, h1, h2, hm, h3, hq⟩ | ⟨hd, d, R, h1, h2, hm, h3, hq⟩
    · exact Or.inl ⟨h1, hi _ hq hK⟩
    · exact Or.inr (Or.inl ⟨hd, R, h1, h2, hm, h3, hi _ hq hK⟩)
    · exact Or.inr (Or.inr ⟨hd, d, R, h1, h2, hm, h3, hi _ hq hK⟩)
  have hRoGt : ∀ {x i mx} {P1 P2 : Post [i64]}, Keep mx →
      lkCps lkRoCtorGetSpec (x, i, ()) P1 mx → (∀ r, P1 r mx → Keep mx → P2 r mx) →
      lkCps lkRoCtorGetSpec (x, i, ()) P2 mx := by
    intro x i mx P1 P2 hK ⟨v, R, hm, hq⟩ hi; exact ⟨v, R, hm, hi _ hq hK⟩
  have hRoNeq : ∀ {a b c mx} {P1 P2 : Post [i32]}, Keep mx →
      lkCps Env.ProofsUpstreamBase.lkNameEqSpec (a, b, c, ()) P1 mx →
      (∀ r, P1 r mx → Keep mx → P2 r mx) →
      lkCps Env.ProofsUpstreamBase.lkNameEqSpec (a, b, c, ()) P2 mx := by
    intro a b c mx P1 P2 hK ⟨na, nb, h1, h2, hq⟩ hi; exact ⟨na, nb, h1, h2, hi _ hq hK⟩
  have hIf : ∀ {c : Prop} [Decidable c] {A B A' B' : Prop},
      (if c then A else B) → (A → A') → (B → B') → (if c then A' else B') := by
    intro c _ A B A' B' h hA hB
    by_cases hc : c
    · rw [ite_eq_left hc] at h ⊢; exact hA h
    · rw [ite_eq_right hc] at h ⊢; exact hB h
  have hRoStrEq : ∀ {s ptr len mx} {P1 P2 : Post [i32]}, Keep mx →
      lkCps (lkSfNbStrEqSliceRealSpec ro) (s, ptr, len, ()) P1 mx →
      (∀ r, P1 r mx → Keep mx → P2 r mx) →
      lkCps (lkSfNbStrEqSliceRealSpec ro) (s, ptr, len, ()) P2 mx := by
    intro s ptr len mx P1 P2 hK h hi
    dsimp only [lkCps, lkSfNbStrEqSliceRealSpec, lkSfNbStrEqSliceSpec] at h ⊢
    refine hIf h (fun h => hi _ h hK) fun h => ?_
    refine hRoIp hK h fun _ h hK => hIf h (fun h => hi _ h hK) fun h => ?_
    refine hRoTg hK h fun _ h hK => hIf h (fun h => hi _ h hK) fun h => ?_
    rcases h with ⟨mSz, R0, hm0, hq⟩
    refine ⟨mSz, R0, hm0, hIf hq (fun h => hi _ h hK) fun ⟨sBs, pBs, Rs, Rp, h1, h2, h3, h4, hq'⟩ =>
      ⟨sBs, pBs, Rs, Rp, h1, h2, h3, h4, hi _ hq' hK⟩⟩
  have hRoTfind : ∀ {t ne s mx} {P1 P2 : Post [i64]}, Keep mx →
      lkCps (lkSfV2Nb5TableFindSpec ro (lkSfNbFindSegStartSpec ro) (lkSfNbStrEqSliceRealSpec ro))
        (t, ne, s, ()) P1 mx →
      (∀ r, P1 r mx → Keep mx → P2 r mx) →
      lkCps (lkSfV2Nb5TableFindSpec ro (lkSfNbFindSegStartSpec ro) (lkSfNbStrEqSliceRealSpec ro))
        (t, ne, s, ()) P2 mx := by
    intro t ne s mx P1 P2 hK ⟨es, h1, h2, hL⟩ hi
    refine ⟨es, h1, h2, ?_⟩
    suffices ∀ i es0, lkSfV2Nb5TableFindLoopSpec ro (lkSfNbFindSegStartSpec ro)
        (lkSfNbStrEqSliceRealSpec ro) t ne s i es0 mx P1 →
        lkSfV2Nb5TableFindLoopSpec ro (lkSfNbFindSegStartSpec ro)
        (lkSfNbStrEqSliceRealSpec ro) t ne s i es0 mx P2 from this 0 es hL
    intro i es0; induction es0 generalizing i with
    | nil => intro h; exact hi _ h hK
    | cons ent rest ih =>
      intro h; rcases h with ⟨hro, hbody⟩
      refine ⟨hro, hIf hbody (fun ⟨bs, R, h1, h2, hm, hcell, hbr⟩ => ?_) (fun h => ih (i + 1) h)⟩
      refine ⟨bs, R, h1, h2, hm, hcell, ?_⟩
      have hFull : ∀
          (hh : (∃ R2, (cell64 (t + BitVec.ofNat 64 (i * 40)) ent.trigPtr ⋆
              cell64 (t + BitVec.ofNat 64 (i * 40) + 8#64) ent.trigLen ⋆ R2)
            (roLoadMem ro.mem mx)) ∧
            lkCps (lkSfNbStrEqSliceRealSpec ro) (s, ent.trigPtr, ent.trigLen, ())
              (fun (eqF, ()) m3 =>
                if eqF ≠ 0#32 then P1 (BitVec.ofNat 64 i, ()) m3
                else lkSfV2Nb5TableFindLoopSpec ro (lkSfNbFindSegStartSpec ro)
                  (lkSfNbStrEqSliceRealSpec ro) t ne s (i + 1) rest m3 P1) mx),
          (∃ R2, (cell64 (t + BitVec.ofNat 64 (i * 40)) ent.trigPtr ⋆
              cell64 (t + BitVec.ofNat 64 (i * 40) + 8#64) ent.trigLen ⋆ R2)
            (roLoadMem ro.mem mx)) ∧
            lkCps (lkSfNbStrEqSliceRealSpec ro) (s, ent.trigPtr, ent.trigLen, ())
              (fun (eqF, ()) m3 =>
                if eqF ≠ 0#32 then P2 (BitVec.ofNat 64 i, ()) m3
                else lkSfV2Nb5TableFindLoopSpec ro (lkSfNbFindSegStartSpec ro)
                  (lkSfNbStrEqSliceRealSpec ro) t ne s (i + 1) rest m3 P2) mx := fun ⟨hc, hs⟩ =>
        ⟨hc, hRoStrEq hK hs fun ⟨eqF, ⟨⟩⟩ h3 hK3 => hIf h3 (fun h => hi _ h hK3) (fun h =>
          ih (i + 1) h)⟩
      exact hIf hbr (fun hbr => hRoStrEq hK hbr fun ⟨eqF, ⟨⟩⟩ h3 hK3 =>
        hIf h3 (fun h => hi _ h hK3) hFull) hFull
  have hRoIsBa : ∀ {nm mx} {P1 P2 : Post [i32]}, Keep mx →
      lkCps (lkSfV2IsBaMkNameSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoCtorGetSpec)
        (nm, ()) P1 mx →
      (∀ r, P1 r mx → Keep mx → P2 r mx) →
      lkCps (lkSfV2IsBaMkNameSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoCtorGetSpec)
        (nm, ()) P2 mx := by
    intro nm mx P1 P2 hK h hi
    dsimp only [lkCps, lkSfV2IsBaMkNameSpec] at h ⊢
    refine hRoIp hK h fun _ h hK => hIf h (fun h => hi _ h hK) fun h => ?_
    refine hRoTg hK h fun _ h hK => hIf h (fun h => hi _ h hK) fun h => ?_
    refine hRoGt hK h fun _ h hK => ?_
    refine hRoGt hK h fun _ h hK => ?_
    refine hRoIp hK h fun _ h hK => hIf h (fun h => hi _ h hK) fun h => ?_
    refine hRoTg hK h fun _ h hK => hIf h (fun h => hi _ h hK) fun h => ?_
    refine hRoGt hK h fun _ h hK => hIf h (fun h => hi _ h hK) fun h => ?_
    refine hRoGt hK h fun _ h hK => ?_
    refine hRoIp hK h fun _ h hK => hIf h (fun h => hi _ h hK) fun h => ?_
    refine hRoTg hK h fun _ h hK => hIf h (fun h => hi _ h hK) fun h => ?_
    rcases h with ⟨sz1, R1, hm1, hq1⟩
    refine ⟨sz1, R1, hm1, hIf hq1 (fun h => hi _ h hK) fun ⟨b10, b11, b12, Rb1, hmb1, hqb1⟩ =>
      ⟨b10, b11, b12, Rb1, hmb1, hIf hqb1 (fun h => hi _ h hK) fun h => ?_⟩⟩
    refine hRoIp hK h fun _ h hK => hIf h (fun h => hi _ h hK) fun h => ?_
    refine hRoTg hK h fun _ h hK => hIf h (fun h => hi _ h hK) fun h => ?_
    rcases h with ⟨sz0, R0, hm0, hq0⟩
    refine ⟨sz0, R0, hm0, hIf hq0 (fun h => hi _ h hK)
      fun ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, Rb0, hmb0, hqb0⟩ =>
      ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, Rb0, hmb0,
        hIf hqb0 (fun h => hi _ h hK) (fun h => hi _ h hK)⟩⟩
  have hNatU64 : ∀ {o mx} {P1 P2 : Post [i32]}, Keep mx →
      lkCps lkRoNatToU64SafeSpec (o, nbTrig + 40#64, ()) P1 mx →
      (∀ r m', P1 r m' → Keep m' → P2 r m') →
      lkCps lkRoNatToU64SafeSpec (o, nbTrig + 40#64, ()) P2 mx := by
    intro o mx P1 P2 hK h hi
    obtain ⟨oldK, mOK, hmOK, hRepOK⟩ := cb1_trig_keep_cell hK (off := 40#64)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    rcases h with (⟨old, R, h1, hm1, hq⟩ | ⟨hd, ma, mpD, v, old, R, h1, h2, hm1, h3, h4, h5, h6,
      hbr⟩ |
        ⟨m_ro, n, old, R, h1, hm1, hq1, hq0⟩) | ⟨hd, ma, ms, mpD, R, h1, h2, hm1, h3, h4, hq⟩
    · obtain ⟨_, _, hW⟩ := cb1_cell64_write_keep hmOK hm1
      exact Or.inl (Or.inl ⟨oldK, Eq mOK, h1, hmOK, fun m' hm' =>
        hi _ _ (hq m' (hW _ m' hm')) (hRepOK _ m' hm')⟩)
    · obtain ⟨_, hR, _⟩ := cb1_cell64_write_keep hmOK
        (by fperm hm1 : (cell64 (nbTrig + 40#64) old ⋆
          ((lkMpzCell o hd ma 1#32 mpD ⋆ cell64 mpD v) ⋆ R)) mx)
      have hMpzDet : ∀ a b, (lkMpzCell o hd ma 1#32 mpD ⋆ cell64 mpD v) a →
          (lkMpzCell o hd ma 1#32 mpD ⋆ cell64 mpD v) b → a = b := by
        intro a b ha hb
        obtain ⟨x1, y1, hux1, _, hx1, hy1⟩ := sep_iff.mp ha
        obtain ⟨x2, y2, hux2, _, hx2, hy2⟩ := sep_iff.mp hb
        unfold lkMpzCell at hx1 hx2
        obtain ⟨p1, q1, hup1, _, hp1, hq1⟩ := sep_iff.mp hx1
        obtain ⟨p2, q2, hup2, _, hp2, hq2⟩ := sep_iff.mp hx2
        obtain ⟨r1, s1, hur1, _, hr1, hs1⟩ := sep_iff.mp hp1
        obtain ⟨r2, s2, hur2, _, hr2, hs2⟩ := sep_iff.mp hp2
        obtain ⟨t1, u1, hut1, _, ht1, hu1⟩ := sep_iff.mp hr1
        obtain ⟨t2, u2, hut2, _, ht2, hu2⟩ := sep_iff.mp hr2
        rw [← hux1, ← hux2, ← hup1, ← hup2, ← hur1, ← hur2, ← hut1, ← hut2,
          ht1.symm.trans ht2, hu1.symm.trans hu2, hs1.symm.trans hs2, hq1.symm.trans hq2,
          hy1.symm.trans hy2]
      obtain ⟨mA, mR, huA, hdA, hA, hRm⟩ := sep_iff.mp hR
      refine Or.inl (Or.inr (Or.inl ⟨hd, ma, mpD, v, oldK, Eq mR, h1, h2, ?_, h3, h4, h5, h6, ?_⟩))
      · have h0 : (cell64 (nbTrig + 40#64) oldK ⋆ ((lkMpzCell o hd ma 1#32 mpD ⋆ cell64 mpD v) ⋆
          Eq mR)) mx :=
          sep_mono_r (fun _ he => he ▸ sep_iff.mpr ⟨mA, mR, huA, hdA, hA, rfl⟩) hmOK
        fperm h0
      · exact hIf hbr (fun h => hi _ _ h hK) fun hbr m' hm' => by
          obtain ⟨mC', mO', hu', hd', hC', hO'⟩ := sep_iff.mp (by fperm hm' :
            (cell64 (nbTrig + 40#64) v ⋆ _) m')
          obtain ⟨mA', mR', huA', _, hA', hEqR'⟩ := sep_iff.mp (by fperm hO' :
            ((lkMpzCell o hd ma 1#32 mpD ⋆ cell64 mpD v) ⋆ Eq mR) mO')
          subst hEqR'
          have hmO'eq : mO' = mOK := by rw [← huA', hMpzDet mA' mA hA' hA, huA]
          have hKeep' := hRepOK v m' (sep_iff.mpr ⟨mC', mO', hu', hd', hC', hmO'eq.symm⟩)
          have hOrig : (lkMpzCell o hd ma 1#32 mpD ⋆ cell64 mpD v ⋆ cell64 (nbTrig + 40#64) v ⋆
            R) m' :=
            by have h0 := sep_mono (P := Eq mR) (fun _ he => he ▸ hRm) (by fperm hm'); fperm h0
          exact hi _ _ (hbr m' hOrig) hKeep'
    · obtain ⟨_, hR, _⟩ := cb1_cell64_write_keep hmOK
        (by fperm hm1 : (cell64 (nbTrig + 40#64) old ⋆ (Eq m_ro ⋆ R)) mx)
      obtain ⟨mA, mR, huA, hdA, hA, hRm⟩ := sep_iff.mp hR; subst hA
      refine Or.inl (Or.inr (Or.inr ⟨m_ro, n, oldK, Eq mR, h1, ?_, ?_, fun hle =>
        hi _ _ (hq0 hle) hK⟩))
      · have h0 := sep_mono_r (fun _ he => he ▸ sep_iff.mpr ⟨m_ro, mR, huA, hdA, rfl, rfl⟩) hmOK
        fperm h0
      · intro hlt m' hm'
        have hmO' : (cell64 (nbTrig + 40#64) (BitVec.ofNat 64 n) ⋆ Eq mOK) m' := by
          obtain ⟨mC', mO', hu', hd', hC', hO'⟩ := sep_iff.mp (by fperm hm' :
            (cell64 (nbTrig + 40#64) (BitVec.ofNat 64 n) ⋆ (Eq m_ro ⋆ Eq mR)) m')
          obtain ⟨a, b, huab, _, ha, hb⟩ := sep_iff.mp hO'; subst ha; subst hb
          exact sep_iff.mpr ⟨mC', mO', hu', hd', hC', by rw [← huA, huab]⟩
        have hOrig : (Eq m_ro ⋆ cell64 (nbTrig + 40#64) (BitVec.ofNat 64 n) ⋆ R) m' :=
          by have h0 := sep_mono (P := Eq mR) (fun _ he => he ▸ hRm) (by fperm hm'); fperm h0
        exact hi _ _ (hq1 hlt m' hOrig) (hRepOK _ m' hmO')
    · exact Or.inr ⟨hd, ma, ms, mpD, R, h1, h2, hm1, h3, h4, hi _ _ hq hK⟩
  have hSbLen : ∀ {o off mx} {P1 P2 : Post [i32]},
      (off = 24#64 ∨ off = 32#64) → Keep mx →
      lkCps lkRoSizedBytesLenSafeSpec (o, nbTrig + off, ()) P1 mx →
      (∀ r m', P1 r m' → Keep m' → P2 r m') →
      lkCps lkRoSizedBytesLenSafeSpec (o, nbTrig + off, ()) P2 mx := by
    intro o off mx P1 P2 hoff hK h hi
    obtain ⟨oldK, mOK, hmOK, hRepOK⟩ := cb1_trig_keep_cell hK (off := off)
      (hoff.elim (fun h => Or.inr (Or.inr (Or.inr (Or.inl h))))
        (fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    rcases h with ⟨m_ro, n, old, R, h1, hm1, hq1, hq0⟩ |
        ⟨hd, ma, ms, mpD, R, h1, h2, hm1, h3, h4, hq⟩
    · obtain ⟨_, hR, _⟩ := cb1_cell64_write_keep hmOK
        (by fperm hm1 : (cell64 (nbTrig + off) old ⋆ _) mx)
      obtain ⟨mA, mR, huA, hdA, hA, hRm⟩ := sep_iff.mp hR; subst hA
      refine Or.inl ⟨m_ro, n, oldK, Eq mR, h1, ?_, ?_, ?_⟩
      · have h0 := sep_mono_r (fun _ he => he ▸ sep_iff.mpr ⟨m_ro, mR, huA, hdA, rfl, rfl⟩) hmOK
        fperm h0
      · intro blen m' hsz hlt hm'
        have hmO' : (cell64 (nbTrig + off) (BitVec.ofNat 64 blen) ⋆ Eq mOK) m' := by
          obtain ⟨mC', mO', hu', hd', hC', hO'⟩ := sep_iff.mp (by fperm hm' :
            (cell64 (nbTrig + off) (BitVec.ofNat 64 blen) ⋆ (Eq m_ro ⋆ Eq mR)) m')
          obtain ⟨a, b, huab, _, ha, hb⟩ := sep_iff.mp hO'; subst ha; subst hb
          exact sep_iff.mpr ⟨mC', mO', hu', hd', hC', by rw [← huA, huab]⟩
        have hOrig : (Eq m_ro ⋆ cell64 (nbTrig + off) (BitVec.ofNat 64 blen) ⋆ R) m' :=
          by have h0 := sep_mono (P := Eq mR) (fun _ he => he ▸ hRm) (by fperm hm'); fperm h0
        exact hi _ _ (hq1 blen m' hsz hlt hOrig) (hRepOK _ m' hmO')
      · intro v' m' hm'
        have hmO' : (cell64 (nbTrig + off) v' ⋆ Eq mOK) m' := by
          obtain ⟨mC', mO', hu', hd', hC', hO'⟩ := sep_iff.mp (by fperm hm' :
            (cell64 (nbTrig + off) v' ⋆ (Eq m_ro ⋆ Eq mR)) m')
          obtain ⟨a, b, huab, _, ha, hb⟩ := sep_iff.mp hO'; subst ha; subst hb
          exact sep_iff.mpr ⟨mC', mO', hu', hd', hC', by rw [← huA, huab]⟩
        have hOrig : (Eq m_ro ⋆ cell64 (nbTrig + off) v' ⋆ R) m' :=
          by have h0 := sep_mono (P := Eq mR) (fun _ he => he ▸ hRm) (by fperm hm'); fperm h0
        exact hi _ _ (hq0 v' m' hOrig) (hRepOK _ m' hmO')
    · exact Or.inr ⟨hd, ma, ms, mpD, R, h1, h2, hm1, h3, h4, hi _ _ hq hK⟩
  have hTail : ∀ {idx aHwp b0L b1L wL mx}, Keep mx →
      lkSfV2Nb5RecTailSpec ro lkRoIsPtrSpec lkRoExprIsGroundSpec lkRoCtorGetSpec
        lkRoNatToU64SafeSpec lkRoSizedBytesLenSafeSpec tbl nbTrig idx aHwp b0L b1L wL mx
        (fun r m' => Keep m' → Q r m') →
      lkSfV2Nb5RecTailSpec ro lkRoIsPtrSpec lkRoExprIsGroundSpec lkRoCtorGetSpec
        lkRoNatToU64SafeSpec lkRoSizedBytesLenSafeSpec tbl nbTrig idx aHwp b0L b1L wL mx Q := by
    intro idx aHwp b0L b1L wL mx hK h
    unfold lkSfV2Nb5RecTailSpec at h ⊢
    refine hRoGt hK h fun ⟨b0Nat, ⟨⟩⟩ h hK => ?_
    refine hRoGt hK h fun ⟨b1Nat, ⟨⟩⟩ h hK => ?_
    rcases h with ⟨w0, Rw0, hm0, hq0⟩
    obtain ⟨oldK, mOK, hmOK, hRepOK⟩ := cb1_trig_keep_cell hK (off := 40#64)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    obtain ⟨_, _, hW⟩ := cb1_cell64_write_keep hmOK hm0
    refine ⟨oldK, Eq mOK, hmOK, fun m3 hm3 => ?_⟩
    have hK3 : Keep m3 := hRepOK 0#64 m3 hm3
    have h3 := hq0 m3 (hW 0#64 m3 hm3)
    refine hRoGt hK3 h3 fun _ h hK => ?_
    refine hNatU64 hK h fun _ _ h hK => hIf h (fun h => h hK) fun ⟨wc0, maxW, Rwc, Rmw, hm5, hmw,
      hbr⟩ => ?_
    refine ⟨wc0, maxW, Rwc, Rmw, hm5, hmw, hIf hbr (fun h => h hK) fun hbr => ?_⟩
    refine hSbLen (Or.inl rfl) hK hbr fun _ _ h hK => hIf h (fun h => h hK) fun h => ?_
    refine hSbLen (Or.inr rfl) hK h fun _ m9 h hK => hIf h (fun h => h hK) fun ⟨l0, l1, wc1, Rl,
      hm7, hbr7⟩ => ?_
    refine ⟨l0, l1, wc1, Rl, hm7, hIf hbr7 (fun h => h hK) fun hbr7 => ?_⟩
    refine hRoIp hK hbr7 fun _ h hK => hIf h (fun h => h hK) fun h => ?_
    refine hRoGd hK h fun _ h hK => hIf h (fun h => h hK) fun ⟨o0, o1, o2, o6, Ro, hm9, hq9⟩ => ?_
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, hKm9⟩ := hK
    unfold lkSfNativeBinTrigMem at hKm9
    obtain ⟨m4, mO4, hu4, hd4, h4, hO4⟩ := sep_iff.mp (by fperm hKm9 :
      ((cell64 nbTrig a0 ⋆ cell64 (nbTrig + 8#64) a1 ⋆ cell64 (nbTrig + 16#64) a2 ⋆
        cell64 (nbTrig + 48#64) a6) ⋆
       (cell64 (nbTrig + 24#64) a3 ⋆ cell64 (nbTrig + 32#64) a4 ⋆
        cell64 (nbTrig + 40#64) a5 ⋆ Eq mRest)) m9)
    have h4eq : Ro mO4 := by
      obtain ⟨mC0, mR0, huC0, hdC0, hC0, hR0⟩ := sep_iff.mp (by fperm hKm9 :
        (cell64 nbTrig a0 ⋆
          (cell64 (nbTrig + 8#64) a1 ⋆
            (cell64 (nbTrig + 16#64) a2 ⋆
              (cell64 (nbTrig + 48#64) a6 ⋆
                (cell64 (nbTrig + 24#64) a3 ⋆ cell64 (nbTrig + 32#64) a4 ⋆
                  cell64 (nbTrig + 40#64) a5 ⋆ Eq mRest))))) m9)
      obtain ⟨_, hS1⟩ := cb1_cell64_frame_eq (sep_iff.mpr ⟨mC0, mR0, huC0, hdC0, hC0, rfl⟩)
        (by fperm hm9 : (cell64 nbTrig o0 ⋆
          (cell64 (nbTrig + 8#64) o1 ⋆
            (cell64 (nbTrig + 16#64) o2 ⋆
              (cell64 (nbTrig + 48#64) o6 ⋆ Ro)))) m9)
      obtain ⟨mC1, mR1, huC1, hdC1, hC1, hR1⟩ := sep_iff.mp hR0
      obtain ⟨_, hS2⟩ := cb1_cell64_frame_eq (sep_iff.mpr ⟨mC1, mR1, huC1, hdC1, hC1, rfl⟩) hS1
      obtain ⟨mC2, mR2, huC2, hdC2, hC2, hR2⟩ := sep_iff.mp hR1
      obtain ⟨_, hS3⟩ := cb1_cell64_frame_eq (sep_iff.mpr ⟨mC2, mR2, huC2, hdC2, hC2, rfl⟩) hS2
      obtain ⟨mC6, mR6, huC6, hdC6, hC6, hR6⟩ := sep_iff.mp hR2
      obtain ⟨_, hS4⟩ := cb1_cell64_frame_eq (sep_iff.mpr ⟨mC6, mR6, huC6, hdC6, hC6, rfl⟩) hS3
      have hEqO : mR6 = mO4 := by
        obtain ⟨x1, y1, hux1, _, hx1, hy1⟩ := sep_iff.mp hR6
        obtain ⟨x2, y2, hux2, _, hx2, hy2⟩ := sep_iff.mp hO4
        obtain ⟨p1, q1, hup1, _, hp1, hq1⟩ := sep_iff.mp hx1
        obtain ⟨p2, q2, hup2, _, hp2, hq2⟩ := sep_iff.mp hx2
        obtain ⟨r1, s1, hur1, _, hr1, hs1⟩ := sep_iff.mp hp1
        obtain ⟨r2, s2, hur2, _, hr2, hs2⟩ := sep_iff.mp hp2
        rw [← hux1, ← hux2, ← hup1, ← hup2, ← hur1, ← hur2,
          hr1.symm.trans hr2, hs1.symm.trans hs2, hq1.symm.trans hq2, hy1.symm.trans hy2]
      exact hEqO ▸ hS4
    refine ⟨a0, a1, a2, a6, Eq mO4,
      by have h := sep_iff.mpr ⟨m4, mO4, hu4, hd4, h4, rfl⟩; fperm h,
      fun m10 hm10 => ?_⟩
    have hK10 : Keep m10 := ⟨idx, b0Nat, b1Nat, a3, a4, a5, aHwp, by
      have h1 := sep_mono (P := Eq mO4) (fun _ he => he ▸ hO4) (by fperm hm10 :
        (Eq mO4 ⋆ (cell64 nbTrig idx ⋆ cell64 (nbTrig + 8#64) b0Nat ⋆
          cell64 (nbTrig + 16#64) b1Nat ⋆ cell64 (nbTrig + 48#64) aHwp)) m10)
      unfold lkSfNativeBinTrigMem; fperm h1⟩
    exact hq9 m10 (by
      have h1 := sep_mono (P := Eq mO4) (fun _ he => he ▸ h4eq) (by fperm hm10 :
        (Eq mO4 ⋆ (cell64 nbTrig idx ⋆ cell64 (nbTrig + 8#64) b0Nat ⋆
          cell64 (nbTrig + 16#64) b1Nat ⋆ cell64 (nbTrig + 48#64) aHwp)) m10)
      fperm h1) hK10
  have hArgs : ∀ {idx aHwp aW aB1 aB0 mx}, Keep mx →
      lkSfV2Nb5RecArgsSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoExprIsGroundSpec
        lkRoCtorGetSpec (lkSfV2IsBaMkNameSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoCtorGetSpec)
        lkRoNatToU64SafeSpec lkRoSizedBytesLenSafeSpec tbl nbTrig idx aHwp aW aB1 aB0 mx
        (fun r m' => Keep m' → Q r m') →
      lkSfV2Nb5RecArgsSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoExprIsGroundSpec
        lkRoCtorGetSpec (lkSfV2IsBaMkNameSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoCtorGetSpec)
        lkRoNatToU64SafeSpec lkRoSizedBytesLenSafeSpec tbl nbTrig idx aHwp aW aB1 aB0 mx Q := by
    intro idx aHwp aW aB1 aB0 mx hK h
    unfold lkSfV2Nb5RecArgsSpec at h ⊢
    refine hRoIp hK h fun _ h hK => hIf h (fun h => h hK) fun h => ?_
    refine hRoTg hK h fun _ h hK => hIf h (fun h => h hK) fun h => ?_
    refine hRoIp hK h fun _ h hK => hIf h (fun h => h hK) fun h => ?_
    refine hRoTg hK h fun _ h hK => hIf h (fun h => h hK) fun h => ?_
    refine hRoIp hK h fun _ h hK => hIf h (fun h => h hK) fun h => ?_
    refine hRoTg hK h fun _ h hK => hIf h (fun h => h hK) fun h => ?_
    refine hRoGt hK h fun _ h hK => ?_
    refine hRoGt hK h fun _ h hK => ?_
    refine hRoIp hK h fun _ h hK => hIf h (fun h => h hK) fun h => ?_
    refine hRoTg hK h fun _ h hK => hIf h (fun h => h hK) fun h => ?_
    refine hRoGt hK h fun _ h hK => hIf h (fun h => h hK) fun h => ?_
    refine hRoGt hK h fun _ h hK => ?_
    refine hRoIsBa hK h fun _ h hK => hIf h (fun h => h hK) fun h => ?_
    refine hRoIp hK h fun _ h hK => hIf h (fun h => h hK) fun h => ?_
    refine hRoTg hK h fun _ h hK => hIf h (fun h => h hK) fun h => ?_
    refine hRoGt hK h fun _ h hK => hIf h (fun h => h hK) fun h => ?_
    refine hRoGt hK h fun _ h hK => ?_
    refine hRoIsBa hK h fun _ h hK => hIf h (fun h => h hK) fun h => ?_
    refine hRoGt hK h fun _ h hK => ?_
    refine hRoGt hK h fun _ h hK => ?_
    refine hRoIp hK h fun _ h hK => hIf h (fun h => h hK) fun h => ?_
    refine hRoTg hK h fun _ h hK => hIf h (fun h => h hK) fun h => ?_
    refine hRoIp hK h fun _ h hK => hIf h (fun h => h hK) fun h => ?_
    refine hRoTg hK h fun _ h hK => hIf h (fun h => h hK) fun h => ?_
    refine hRoGt hK h fun _ h hK => ?_
    refine hRoGt hK h fun _ h hK => ?_
    refine hRoGt hK h fun _ h hK => ?_
    refine hRoTg hK h fun _ h hK => hIf h (fun h => h hK) fun h => ?_
    refine hRoTg hK h fun _ h hK => hIf h (fun h => h hK) fun h => ?_
    refine hRoTg hK h fun _ h hK => hIf h (fun h => h hK) fun h => ?_
    exact hTail hK h
  dsimp only [lkCps, lkSfV2Nb5RecognizeSpec] at hRec ⊢
  refine hIf hRec (fun h => h hKeep) fun h => ?_
  refine hRoIp hKeep h fun _ h hK => hIf h (fun h => h hK) fun h => ?_
  refine hRoTg hK h fun _ h hK => hIf h (fun h => h hK) fun h => ?_
  refine hRoGd hK h fun _ h hK => hIf h (fun h => h hK) fun h => ?_
  refine hRoGt hK h fun _ h hK => ?_
  refine hRoGt hK h fun _ h hK => ?_
  refine hRoIp hK h fun _ h hK => hIf h (fun h => h hK) fun h => ?_
  refine hRoTg hK h fun _ h hK => hIf h (fun h => h hK) fun h => ?_
  refine hRoGt hK h fun _ h hK => ?_
  refine hRoGt hK h fun _ h hK => ?_
  refine hRoIp hK h fun _ h hK => hIf h (fun h => h hK) fun h => ?_
  refine hRoTg hK h fun _ h hK => hIf h (fun h => h hK) fun h => ?_
  refine hRoGt hK h fun _ h hK => ?_
  refine hRoGt hK h fun _ h hK => ?_
  refine hRoIp hK h fun _ h hK => hIf h (fun h => h hK) fun h => ?_
  refine hRoTg hK h fun _ h hK => hIf h (fun h => h hK) fun h => ?_
  refine hRoGt hK h fun _ h hK => ?_
  refine hRoGt hK h fun _ h hK => ?_
  refine hRoIp hK h fun _ h hK => hIf h (fun h => h hK) fun h => ?_
  refine hRoTg hK h fun _ h hK => hIf h (fun h => h hK) fun h => ?_
  refine hRoGt hK h fun _ h hK => ?_
  refine hRoGt hK h fun _ h hK => ?_
  refine hRoIp hK h fun _ h hK => hIf h (fun h => h hK) fun h => ?_
  refine hRoTg hK h fun _ h hK => hIf h (fun h => h hK) fun h => ?_
  refine hRoGt hK h fun _ h hK => hIf h (fun h => h hK) fun h => ?_
  refine hRoGt hK h fun _ h hK => ?_
  refine hRoNeq hK h fun _ h hK => hIf h (fun h => h hK) fun h => ?_
  refine hRoIp hK h fun _ h hK => hIf h (fun h => h hK) fun h => ?_
  refine hRoTg hK h fun _ h hK => hIf h (fun h => h hK) fun h => ?_
  refine hRoGt hK h fun _ h hK => ?_
  refine hRoIp hK h fun _ h hK => hIf h (fun h => h hK) fun h => ?_
  refine hRoTg hK h fun _ h hK => hIf h (fun h => h hK) fun h => ?_
  refine hRoGt hK h fun _ h hK => ?_
  refine hRoTfind hK h fun _ h hK => hIf h (fun h => h hK) fun h => ?_
  exact hArgs hK h

end

#assert_std3 sfCanonΓL1_has_ro_nat_to_u64_safe
#assert_std3 sfCanonΓL1_has_ro_sized_bytes_len_safe
#assert_std3 sfCanonΓL1_has_ro_sized_bytes_copy_safe
#assert_std3 sfCanonΓL1_has_env_const_proof_fastpath_mr128
#assert_std3 sfCanonΓL1_has_check_expr_std3_mr128
#assert_std3 sfCanonΓ1bPlain_has_mk_nat_lit_mr128
#assert_std3 sfCanonΓ2Plain_has_kissatCb_all25
#assert_std3 sfV2AccelCbEnv_has_accel_cb_kissat_safe
#assert_std3 v2Drv_nb5_trig_vals_eq
#assert_std3 v2Drv_nb5_recog_elim_keep

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverCbL1
