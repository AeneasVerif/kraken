/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivProofGateCoreSafeWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapFinalBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeExpr
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeAddIndGlueBaseWp
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeCb
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeAll
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Clean
import LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
import LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheWp
import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Rooted Mode-V & NativeBin Callback Total Safety — Canonical Proof-Gate Lifts
(`SingleFile/UnivModeVRootedCbSafeLifts`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`) canonical environment lifters
that discharge ALL 11 proof-gate callee `.Has` obligations AND plug MR 116's unconditional
`sfCanonΓL1_has_expr_equal_totalSafe` directly into MR 83's compiled proof-gate total-safety
theorems (`lk_sf_mode_v_check_proof_compiled_total_safe`,
`lk_sf_nb_check_proof_compiled_total_safe`):

1. **Layer-1 / Layer-1b / Layer-2 Canonical `.Has` Lifts (`0` Mocks, MR 116 Plugged):**
   - `sfCanonΓL1_has_nat_from_u64_reach`, `sfCanonΓL1_has_lit_mk_nat_reach`,
     `sfCanonΓL1_has_expr_mk_lit_reach`, `sfCanonΓL1_has_expr_mk_app_reach_pg`,
     `sfCanonΓ1b_has_mk_nat_lit_reach`, `sfCanonΓL1_has_sf_list_nil`,
     `sfCanonΓL1_has_env_find_clean_cinfo`, `sfCanonΓL1_has_sc_fast_app_lit_eq_ro`,
     `sfCanonΓL1_has_env_const_proof_fastpath_roSafe`, `sfL2_has_tc_init`,
     `sfCanonΓSyncPlain_has_sync_ctx_env_ext`,
     `sfFinalMvCheckProofPreEnv_has_mk_expected_cs_type`,
     `sfFinalNbCheckProofPreEnv_has_nb_mk_expected_type`.
2. **Direct MR 83 + MR 116 Plugged Proof-Gate Total-Safety Theorems:**
   - `sfFinalMvCheckProofSpec_total_safe_plugged` (`0` `S_eq`/`hEqSafe`/callee `.Has` hyps!)
   - `sfFinalNbCheckProofSpec_total_safe_plugged` (`0` `S_eq`/`hEqSafe`/callee `.Has` hyps!)
3. **Rooted `sfCanonΓplain` Lifter:**
   - `sfCanonΓplain_has_mode_v_cb_rooted` wiring `lkRoRecognizeWpTriggerRootedSpec` AND
     `sfFinalMvCheckProofSpec` directly into `sfCanonΓplain`.
-/

set_option framecalc.check true
set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeLifts

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.MpzBridge Runtime.HashMap Runtime.Spec Runtime.ProofsLeanObj
open Core.Name Core.Level Core.Expr Core.ExprEq Core.Abstract Core.Spec Core.ExprMap
open Core.ProofsData Core.ProofsReplaceUpdaters Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsDecl Env.ProofsEnv Env.ProofsUpstreamBase
open Env.Std3CleanCacheC0 Env.Std3CleanCacheWp
open TypeChecker.LocalCtx TypeChecker.LocalCtxProofs TypeChecker.State TypeChecker.Spec
open TypeChecker.AccelHook TypeChecker.Engine TypeChecker.EngineProofs
open TypeChecker.EngineWpState
  hiding lkFieldGetSpec_mono lkListHeadSpec_mono lkIncSpec_mono
open Accel.Hook.ProofGateSpec
open Decode Kernel Wp Wp2
open FullWpCanon FullWpEmbed FullWpBadHdr FullWpPlain FullWpL1Env FullWpL1Env2 FullWpL1Clean
open FullWpL2Api FullWpL3Plain
open NativeBinCb NativeBinWp NativeBinWpCore NativeBinMulti
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivDecodeBridgeWpSpecs UnivDecodeBridgeWp
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaDriverWpPlain UnivArenaDriverWpModeV
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop
open UnivDeclStepTotalSafeBase
  hiding sfSafeEnvInv sfSafeEnvInv_empty sfSafeExprMapInv sfSafeExprMapInv_empty
    sfSafeExprMapInv_preserve sfSafeExprPsetInv sfSafeExprPsetInv_empty
    sfSafeExprPsetInv_preserve
open UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeTcBase UnivDeclStepTotalSafeTc
open UnivModeVTotalSafeBase
  hiding sfSafeEnvInv sfSafeEnvInv_empty sfSafeExprMapInv sfSafeExprMapInv_empty
    sfSafeExprMapInv_preserve sfSafeExprPsetInv sfSafeExprPsetInv_empty
    sfSafeExprPsetInv_preserve sfSafeMvTcInv sfSafeMvTcInv_init sfSafeTcInv_init
open UnivModeVTotalSafeRo UnivModeVTotalSafeGates UnivModeVTotalSafeCb UnivModeVTotalSafeCoreVm
open UnivModeVTotalSafeAll
open UnivSafeAddIndGlueBase UnivSafeAddIndGlueBaseWp UnivSafeAddIndGlueProofGate
open UnivSafeSnapPrepBase UnivSafeSnapFinalBase
open UnivLeafQuotSafeExpr
open UnivProofGateCoreSafeBase UnivProofGateCoreSafeCore UnivProofGateCoreSafeWitness
open UnivModeVRootedCbSafeBase
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivModeVRootedCbSafeLifts leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1b sfCanonΓ2 sfCanonΓ3aPre sfCanonΓ3a
  sfCanonΓ3bPre sfCanonΓ sfCanonΓplain sfNativeBinPlainΓ
  sfCanonΓ1bPlain sfCanonΓ2Plain sfCanonΓSyncPlain

private theorem rl_sub_filt {α : Type _} (p : α → Bool) {xs ys : List α}
    (h : ys.filter p = xs) : List.Sublist xs ys :=
  h ▸ List.filter_sublist

private theorem rl_std3Clean_sub_rtCoreEnv {core decl sc : List Fn}
    (hCore : List.Sublist core lkCoreFullMod.fns)
    (hDecl : List.Sublist decl lkDecl_fns)
    (hSc : List.Sublist sc lkStd3CleanCache_fns) :
    List.Sublist ((core ++ decl) ++ sc) lkSfRtCoreEnv_fns := by
  dsimp only [lkSfRtCoreEnv_fns]
  have hPre : List.Sublist (core ++ decl)
      (lkCoreFullMod.fns ++ lkDecl_fns ++ lkSfEnvLocalCore_fns ++ lkSfEnvLocalRt_fns) :=
    (hCore.append hDecl).trans
      ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))
  exact (hPre.append hSc).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)))))))))

private theorem rl_core_sub_parts8 {m o mp nm lv ex hm eq : List Fn}
    (hM : List.Sublist m c0MultiHeapMod.fns)
    (hO : List.Sublist o lkObj_fns) (hMp : List.Sublist mp lkMpz_fns)
    (hN : List.Sublist nm lkName_fns) (hL : List.Sublist lv lkLevel_fns)
    (hE : List.Sublist ex lkExpr_fns) (hH : List.Sublist hm lkHashMap_fns)
    (hQ : List.Sublist eq lkExprEq_fns) :
    List.Sublist (m ++ o ++ mp ++ nm ++ lv ++ ex ++ hm ++ eq) lkCoreFullMod.fns := by
  dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod, lkMpzBridgeMod]
  have h1 := ((hM.trans (List.sublist_append_left _ lkMpzLimbPrims)).append hO).append hMp
  exact ((((((h1.append hN).append hL).append hE).append hH).append hQ).trans
    (List.sublist_append_left _ _)).trans
    ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))

private theorem rl_dbFns_len : lkDecodeBridgeExtraFns.length = 141 := by t_kernel_rfl
private theorem rl_dbSpecs_len : lkDecodeBridgeExtraSpecs.length = 141 := by t_kernel_rfl

private theorem rl_has_db_extra (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (idx : Nat) (hidx : idx < 141) (f : Fn)
    (hf : lkDecodeBridgeExtraFns[idx]'(rl_dbFns_len.symm ▸ hidx) = f)
    (hlive : sfIsLiveName f.name = true) {S : Spec f.as f.rs}
    (hsp : lkDecodeBridgeExtraSpecs[idx]'(rl_dbSpecs_len.symm ▸ hidx) =
      ⟨f.name, f.as, f.rs, S, false⟩) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name S := fun xs m Q X hs =>
  sfCanonΓL1_embeds_decodeBridge ro hnd f
    (List.mem_append_right _ (hf ▸ List.getElem_mem (rl_dbFns_len.symm ▸ hidx))) hlive xs m Q X X
    (Env.Sat.has_of_noExit_false lkDecodeBridgeEnv_sat
      (List.mem_append_right _ (hsp ▸ List.getElem_mem (rl_dbSpecs_len.symm ▸ hidx)))
      rfl xs m Q X hs)

private theorem rl_mem_l2_of_state {f : Fn} (hf : f ∈ lkTcStateSrc_fns)
    (h1 : (f.name != "lk_tc_set_err") = true)
    (h2 : (f.name == "lk_tc_unfold_definition") = false) :
    f ∈ lkSfTcEngineSccMod.fns := by
  have hmem : f ∈ lkTcEngineOwn_fns := by simp [lkTcEngineOwn_fns, lkTcState_fns, hf]
  refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hmem, h1⟩, ?_⟩)
  simp [h2]

private theorem rl_incSpec_mono : SpecMono lkIncSpec :=
  fun _ _ _ _ _ _ h hi => TypeChecker.EngineWpState.lkIncSpec_mono _ _ _ _ _ _ h hi

private theorem rl_decObjSpec_mono : SpecMono (lkDecObjSpec lkDecodeModel) := by
  rintro ⟨rt, o, ⟨⟩⟩ m Q1 Q2 _ _ ⟨st, rest, R, hm, hk⟩ hi
  exact ⟨st, rest, R, hm, fun rc st' ex m' hp hm' => hi _ _ (hk rc st' ex m' hp hm')⟩

private theorem rl_mkCsApp3_mono : SpecMono (lkSfMkCsApp3Spec lkIncSpec lkDecReachSpec
    lkCpp0MkNatLitExprReachSpec lkNatFromU64ReachSpec lkExprMkAppReachSpec) := by
  rintro ⟨rt0, hd0, tr0, ⟨⟩⟩ m0 Q1 Q2 _ _ ⟨pN, R0, hm0, h1⟩ hi
  refine ⟨pN, R0, hm0, lkCps_mono rl_incSpec_mono h1 fun () m1 ⟨pN1, R1, hm1, h2⟩ =>
    ⟨pN1, R1, hm1, lkCps_mono lkCpp0MkNatLitExprReachSpec_mono h2 fun ⟨eP, ⟨⟩⟩ m2 h3 => ?_⟩⟩
  dsimp only at h3 ⊢
  by_cases hep : eP = 0#64; · rw [ite_eq_left hep] at h3 ⊢; exact hi _ _ h3
  rw [ite_eq_right hep] at h3 ⊢; rcases h3 with ⟨iN, R2, hm2, h4⟩
  refine ⟨iN, R2, hm2, lkCps_mono rl_incSpec_mono h4 fun () m3 ⟨iN1, R3, hm3, h5⟩ =>
    ⟨iN1, R3, hm3, lkCps_mono lkCpp0MkNatLitExprReachSpec_mono h5 fun ⟨eI, ⟨⟩⟩ m4 h6 => ?_⟩⟩
  dsimp only at h6 ⊢
  by_cases hei : eI = 0#64
  · rw [ite_eq_left hei] at h6 ⊢; exact lkCps_mono lkDecReachSpec_mono h6 fun _ _ h => hi _ _ h
  rw [ite_eq_right hei] at h6 ⊢; rcases h6 with ⟨sL, R4, hm4, h7⟩
  refine ⟨sL, R4, hm4, lkCps_mono lkNatFromU64ReachSpec_mono h7 fun ⟨sN, ⟨⟩⟩ m5 h8 => ?_⟩
  dsimp only at h8 ⊢
  by_cases hsn : sN = 0#64
  · rw [ite_eq_left hsn] at h8 ⊢
    exact lkCps_mono lkDecReachSpec_mono h8 fun _ _ h =>
      lkCps_mono lkDecReachSpec_mono h fun _ _ h => hi _ _ h
  rw [ite_eq_right hsn] at h8 ⊢
  refine lkCps_mono lkCpp0MkNatLitExprReachSpec_mono h8 fun ⟨eS, ⟨⟩⟩ m6 h9 => ?_
  dsimp only at h9 ⊢
  by_cases hes : eS = 0#64
  · rw [ite_eq_left hes] at h9 ⊢
    exact lkCps_mono lkDecReachSpec_mono h9 fun _ _ h =>
      lkCps_mono lkDecReachSpec_mono h fun _ _ h => hi _ _ h
  rw [ite_eq_right hes] at h9 ⊢
  refine lkCps_mono rl_incSpec_mono h9 fun () m7 h10 =>
    lkCps_mono lkExprMkAppReachSpec_mono h10 fun ⟨a1, ⟨⟩⟩ m8 h11 => ?_
  dsimp only at h11 ⊢
  by_cases ha1 : a1 = 0#64
  · rw [ite_eq_left ha1] at h11 ⊢
    exact lkCps_mono lkDecReachSpec_mono h11 fun _ _ h =>
      lkCps_mono lkDecReachSpec_mono h fun _ _ h =>
        lkCps_mono lkDecReachSpec_mono h fun _ _ h => hi _ _ h
  rw [ite_eq_right ha1] at h11 ⊢
  refine lkCps_mono lkExprMkAppReachSpec_mono h11 fun ⟨a2, ⟨⟩⟩ m9 h12 => ?_
  dsimp only at h12 ⊢
  by_cases ha2 : a2 = 0#64
  · rw [ite_eq_left ha2] at h12 ⊢
    exact lkCps_mono lkDecReachSpec_mono h12 fun _ _ h =>
      lkCps_mono lkDecReachSpec_mono h fun _ _ h =>
        lkCps_mono lkDecReachSpec_mono h fun _ _ h => hi _ _ h
  rw [ite_eq_right ha2] at h12 ⊢
  exact lkCps_mono lkExprMkAppReachSpec_mono h12 fun ⟨a3, ⟨⟩⟩ m10 h13 =>
    lkCps_mono lkDecReachSpec_mono h13 fun _ _ h =>
      lkCps_mono lkDecReachSpec_mono h fun _ _ h =>
        lkCps_mono lkDecReachSpec_mono h fun _ _ h => hi _ _ h

private theorem rl_nbMkAppBorrowedNat_mono : SpecMono
    (lkSfNbMkAppBorrowedNatSpec lkIncSpec lkCpp0MkNatLitExprReachSpec lkExprMkAppReachSpec) := by
  rintro ⟨rt0, hd0, n0, ⟨⟩⟩ m0 Q1 Q2 _ _ h hi
  refine lkCps_mono rl_incSpec_mono h fun () m1 h1 =>
    lkCps_mono lkCpp0MkNatLitExprReachSpec_mono h1 fun ⟨lit, ⟨⟩⟩ m2 h2 => ?_
  dsimp only at h2 ⊢
  by_cases hl0 : lit = 0#64; · rw [ite_eq_left hl0] at h2 ⊢; exact hi _ _ h2
  rw [ite_eq_right hl0] at h2 ⊢
  exact lkCps_mono rl_incSpec_mono h2 fun () m3 h3 =>
    lkCps_mono lkExprMkAppReachSpec_mono h3 fun _ _ h => hi _ _ h

private theorem rl_nbMkU64Expr_mono : SpecMono (lkSfNbMkU64ExprSpec lkNatFromU64ReachSpec
    lkCpp0MkNatLitExprReachSpec lkIncSpec lkExprMkAppReachSpec) := by
  rintro ⟨rt0, hd0, rc0, ⟨⟩⟩ m0 Q1 Q2 _ _ h hi
  refine lkCps_mono lkNatFromU64ReachSpec_mono h fun ⟨rn, ⟨⟩⟩ m1 h1 => ?_
  dsimp only at h1 ⊢
  by_cases hrn : rn = 0#64; · rw [ite_eq_left hrn] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right hrn] at h1 ⊢
  refine lkCps_mono lkCpp0MkNatLitExprReachSpec_mono h1 fun ⟨rl, ⟨⟩⟩ m2 h2 => ?_
  dsimp only at h2 ⊢
  by_cases hrl : rl = 0#64; · rw [ite_eq_left hrl] at h2 ⊢; exact hi _ _ h2
  rw [ite_eq_right hrl] at h2 ⊢
  exact lkCps_mono rl_incSpec_mono h2 fun () m3 h3 =>
    lkCps_mono lkExprMkAppReachSpec_mono h3 fun _ _ h => hi _ _ h

public section

/-! ## 1. Layer-1 & Layer-1b Canonical Proof-Gate Callee `.Has` Lifts (MR 116 Plugged!) -/

theorem sfCanonΓL1_has_nat_from_u64_reach (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_nat_from_u64" lkNatFromU64ReachSpec := fun xs m Q X hs =>
  rl_has_db_extra ro hnd 22 (by decide) lk_nat_from_u64 rfl (by t_kernel_rfl) rfl xs m Q X
    (lkNatFromU64Spec_of_reach hs)

theorem sfCanonΓL1_has_lit_hash (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_lit_hash" lkLitHashSpec :=
  rl_has_db_extra ro hnd 45 (by decide) lk_lit_hash rfl (by t_kernel_rfl) rfl

theorem sfCanonΓL1_has_lit_mk_nat_reach (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_lit_mk_nat" lkLitMkNatReachSpec := by
  have hO : List.Sublist [lk_dec, lk_alloc_ctor, lk_ctor_set] lkObj_fns :=
    rl_sub_filt (fun f => f.name == "lk_dec" || f.name == "lk_alloc_ctor" ||
      f.name == "lk_ctor_set") rfl
  have hE : List.Sublist [lk_lit_mk_nat] lkExpr_fns := rl_sub_filt (·.name == "lk_lit_mk_nat") rfl
  have hCore : List.Sublist ([lk_dec, lk_alloc_ctor, lk_ctor_set] ++ [lk_lit_mk_nat])
      lkCoreFullMod.fns := by
    have h := rl_core_sub_parts8 (List.nil_sublist _) hO (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) hE (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_dec, lk_alloc_ctor, lk_ctor_set])
    (f := lk_lit_mk_nat) (lkCore_sub_rtCoreEnv_d2 hCore) (by t_kernel_rfl) lk_lit_mk_nat_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_lit_mk_nat_reach_wp _ (sfCanonΓL1_has_alloc_ctor_region ro hnd)
      (sfCanonΓL1_has_dec_reach ro hnd) (sfCanonΓL1_has_ctor_set ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_expr_mk_lit_reach (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_mk_lit" lkExprMkLitReachSpec := by
  have hO : List.Sublist [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64] lkObj_fns :=
    rl_sub_filt (fun f => f.name == "lk_dec" || f.name == "lk_alloc_ctor" ||
      f.name == "lk_ctor_set" || f.name == "lk_ctor_set_uint64") rfl
  have hN : List.Sublist [lk_mix_hash] lkName_fns := rl_sub_filt (·.name == "lk_mix_hash") rfl
  have hE : List.Sublist [lk_expr_mk_data, lk_lit_hash, lk_expr_mk_lit] lkExpr_fns :=
    rl_sub_filt (fun f => f.name == "lk_expr_mk_data" || f.name == "lk_lit_hash" ||
      f.name == "lk_expr_mk_lit") rfl
  have hCore : List.Sublist ([lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64,
      lk_mix_hash, lk_expr_mk_data, lk_lit_hash] ++ [lk_expr_mk_lit]) lkCoreFullMod.fns := by
    have h := rl_core_sub_parts8 (List.nil_sublist _) hO (List.nil_sublist _) hN
      (List.nil_sublist _) hE (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64,
      lk_mix_hash, lk_expr_mk_data, lk_lit_hash])
    (f := lk_expr_mk_lit) (lkCore_sub_rtCoreEnv_d2 hCore) (by t_kernel_rfl) lk_expr_mk_lit_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_expr_mk_lit_reach_wp _ (sfCanonΓL1_has_lit_hash ro hnd)
      (sfCanonΓL1_has_mix_hash ro hnd) (sfCanonΓL1_has_expr_mk_data_q ro hnd)
      (sfCanonΓL1_has_alloc_ctor_region ro hnd) (sfCanonΓL1_has_dec_reach ro hnd)
      (sfCanonΓL1_has_ctor_set ro hnd) (sfCanonΓL1_has_ctor_set_u64 ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_expr_mk_app_reach_pg (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_mk_app" lkExprMkAppReachSpec := by
  have hO : List.Sublist [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64,
      lk_expr_data] lkObj_fns :=
    rl_sub_filt (fun f => f.name == "lk_dec" || f.name == "lk_alloc_ctor" ||
      f.name == "lk_ctor_set" || f.name == "lk_ctor_set_uint64" || f.name == "lk_expr_data") rfl
  have hE : List.Sublist [lk_expr_mk_app_data, lk_expr_mk_app] lkExpr_fns :=
    rl_sub_filt (fun f => f.name == "lk_expr_mk_app_data" || f.name == "lk_expr_mk_app") rfl
  have hCore : List.Sublist ([lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64,
      lk_expr_data, lk_expr_mk_app_data] ++ [lk_expr_mk_app]) lkCoreFullMod.fns := by
    have h := rl_core_sub_parts8 (List.nil_sublist _) hO (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) hE (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64,
      lk_expr_data, lk_expr_mk_app_data])
    (f := lk_expr_mk_app) (lkCore_sub_rtCoreEnv_d2 hCore) (by t_kernel_rfl) lk_expr_mk_app_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => UnivSafeAddIndGlueBaseWp.lk_expr_mk_app_reach_wp _
      (sfCanonΓL1_has_expr_data ro hnd) (sfCanonΓL1_has_expr_mk_app_data_q ro hnd)
      (sfCanonΓL1_has_alloc_ctor_region ro hnd) (sfCanonΓL1_has_dec_reach ro hnd)
      (sfCanonΓL1_has_ctor_set ro hnd) (sfCanonΓL1_has_ctor_set_u64 ro hnd) xs m Q _ hs)

theorem sfCanonΓ1b_has_mk_nat_lit_reach {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro).Has "lk_cpp0_mk_nat_lit_expr"
      lkCpp0MkNatLitExprReachSpec := by
  have hxb : EnvXFree (sfCanonΓL1 L1Mod ro) := by unfold sfCanonΓL1; exact foldFnEnv_xFree _ _ _ _
  have hLit : (sfCanonΓL1 L1Mod ro).Has "lk_lit_mk_nat" lkLitMkNatReachSpec := fun xs m Q X hs =>
    hL1Le _ _ _ _ _ _ _ (sfCanonΓL1_has_lit_mk_nat_reach ro hndRt xs m Q X hs)
  have hELit : (sfCanonΓL1 L1Mod ro).Has "lk_expr_mk_lit" lkExprMkLitReachSpec := fun xs m Q X hs =>
    hL1Le _ _ _ _ _ _ _ (sfCanonΓL1_has_expr_mk_lit_reach ro hndRt xs m Q X hs)
  have hEq : lkSfAccHook_fns = (lk_tc_set_err :: lkTcAccel_fns.take 8) ++
      lk_cpp0_mk_nat_lit_expr :: (lkTcAccel_fns.drop 9 ++ lkTcAccelLive_fns) := rfl
  unfold sfCanonΓ1b; dsimp only [lkSfAccHookMod]; rw [hEq]
  refine foldFnEnv_has_of_wpRoInd_split hxb (by decide) (fun xs m Q hs =>
    FullWpCanon.func_wp_to_wpRoInd (lk_cpp0_mk_nat_lit_expr_reach_wp _
      (fun x m' Q' X' h' => by
        rw [foldFnEnv_eq_of_not_mem (by decide : "lk_lit_mk_nat" ∉
          (lk_tc_set_err :: lkTcAccel_fns.take 8).map Fn.name)]
        exact hxb _ _ _ _ _ _ X' _ (hLit x m' Q' X' h'))
      (fun x m' Q' X' h' => by
        rw [foldFnEnv_eq_of_not_mem (by decide : "lk_expr_mk_lit" ∉
          (lk_tc_set_err :: lkTcAccel_fns.take 8).map Fn.name)]
        exact hxb _ _ _ _ _ _ X' _ (hELit x m' Q' X' h')) xs m Q _ hs)) (fun _ _ _ _ _ h => h)

theorem sfCanonΓL1_has_sf_list_nil (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_list_nil" lkSfListNilSpec := fun xs m Q X hs =>
  sfCanonΓL1_has_list_nil ro hnd xs m Q X hs

theorem sfCanonΓL1_has_env_find_clean_cinfo (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_find_clean_cinfo" lkEnvFindCleanCinfoSpec := by
  have hN : List.Sublist [lk_name_hash, lk_name_eq] lkName_fns :=
    rl_sub_filt (fun f => f.name == "lk_name_hash" || f.name == "lk_name_eq") rfl
  have hCore : List.Sublist [lk_name_hash, lk_name_eq] lkCoreFullMod.fns := by
    have h := rl_core_sub_parts8 (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) hN
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil] using h
  have hSc : List.Sublist [lk_env_clean_valid, lk_env_find_clean_cinfo] lkStd3CleanCache_fns :=
    rl_sub_filt (fun f => f.name == "lk_env_clean_valid" ||
      f.name == "lk_env_find_clean_cinfo") rfl
  have hSub : List.Sublist ([lk_name_hash, lk_name_eq, lk_env_clean_valid] ++
      [lk_env_find_clean_cinfo]) lkSfRtCoreEnv_fns := by
    have h := rl_std3Clean_sub_rtCoreEnv hCore (List.nil_sublist _) hSc
    simpa only [List.append_nil, List.cons_append, List.nil_append] using h
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_name_hash, lk_name_eq, lk_env_clean_valid])
    (f := lk_env_find_clean_cinfo) hSub (by t_kernel_rfl) lk_env_find_clean_cinfo_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_env_find_clean_cinfo_wp _ (sfCanonΓL1_has_env_clean_valid_full ro hnd)
      (sfCanonΓL1_has_name_hash ro hnd) (sfCanonΓL1_has_name_eq_ro ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_sc_fast_app_lit_eq_ro (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_fast_app_lit_eq" lkScFastAppLitEqRoSpec := by
  have hO : List.Sublist [lk_obj_tag, lk_ctor_get] lkObj_fns :=
    rl_sub_filt (fun f => f.name == "lk_obj_tag" || f.name == "lk_ctor_get") rfl
  have hMp : List.Sublist [lk_nat_beq] lkMpz_fns := rl_sub_filt (·.name == "lk_nat_beq") rfl
  have hN : List.Sublist [lk_name_eq] lkName_fns := rl_sub_filt (·.name == "lk_name_eq") rfl
  have hCore : List.Sublist [lk_obj_tag, lk_ctor_get, lk_nat_beq, lk_name_eq]
      lkCoreFullMod.fns := by
    have h := rl_core_sub_parts8 (List.nil_sublist _) hO hMp hN (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  have hSc : List.Sublist [lk_sc_fast_app_lit_eq] lkStd3CleanCache_fns :=
    rl_sub_filt (·.name == "lk_sc_fast_app_lit_eq") rfl
  have hSub : List.Sublist ([lk_obj_tag, lk_ctor_get, lk_nat_beq, lk_name_eq] ++
      [lk_sc_fast_app_lit_eq]) lkSfRtCoreEnv_fns := by
    have h := rl_std3Clean_sub_rtCoreEnv hCore (List.nil_sublist _) hSc
    simpa only [List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_obj_tag, lk_ctor_get, lk_nat_beq, lk_name_eq])
    (f := lk_sc_fast_app_lit_eq) hSub (by t_kernel_rfl) lk_sc_fast_app_lit_eq_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sc_fast_app_lit_eq_wp _ (FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd)
      (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd) (sfCanonΓL1_has_name_eq_ro ro hnd)
      (sfCanonΓL1_has_nat_beq_ro ro hnd) xs m Q _ hs)

/-- **Unconditional Layer-1 Fast-Path Lifter with MR 116 `lk_expr_equal` Plugged In (`0` Hyps!):**
lifts real compiled `lk_env_const_proof_fastpath` directly into `sfCanonΓL1 lkSfRtLiveMod ro`,
wiring MR 116's unconditional `sfCanonΓL1_has_expr_equal_roSafe`! -/
theorem sfCanonΓL1_has_env_const_proof_fastpath_roSafe (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_const_proof_fastpath"
      (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
        (lkCinfoCValFieldSpec 2) lkScFastAppLitEqRoSpec lkExprEqualRoSafeSpec) := by
  have hO : List.Sublist [lk_obj_tag, lk_ctor_get] lkObj_fns :=
    rl_sub_filt (fun f => f.name == "lk_obj_tag" || f.name == "lk_ctor_get") rfl
  have hQ : List.Sublist [lk_expr_equal] lkExprEq_fns := rl_sub_filt (·.name == "lk_expr_equal") rfl
  have hCore : List.Sublist [lk_obj_tag, lk_ctor_get, lk_expr_equal] lkCoreFullMod.fns := by
    have h := rl_core_sub_parts8 (List.nil_sublist _) hO (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) hQ
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  have hD : List.Sublist [lk_cinfo_lparams, lk_cinfo_type] lkDecl_fns :=
    rl_sub_filt (fun f => f.name == "lk_cinfo_lparams" || f.name == "lk_cinfo_type") rfl
  have hSc : List.Sublist [lk_env_clean_valid, lk_env_find_clean_cinfo,
      lk_sc_fast_app_lit_eq, lk_env_const_proof_fastpath] lkStd3CleanCache_fns :=
    rl_sub_filt (fun f => f.name == "lk_env_clean_valid" || f.name == "lk_env_find_clean_cinfo" ||
      f.name == "lk_sc_fast_app_lit_eq" || f.name == "lk_env_const_proof_fastpath") rfl
  have hSub : List.Sublist ([lk_obj_tag, lk_ctor_get, lk_expr_equal, lk_cinfo_lparams,
      lk_cinfo_type, lk_env_clean_valid, lk_env_find_clean_cinfo, lk_sc_fast_app_lit_eq] ++
      [lk_env_const_proof_fastpath]) lkSfRtCoreEnv_fns := by
    have h := rl_std3Clean_sub_rtCoreEnv hCore hD hSc
    simpa only [List.cons_append, List.nil_append] using h
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_obj_tag, lk_ctor_get, lk_expr_equal, lk_cinfo_lparams,
      lk_cinfo_type, lk_env_clean_valid, lk_env_find_clean_cinfo, lk_sc_fast_app_lit_eq])
    (f := lk_env_const_proof_fastpath) hSub (by t_kernel_rfl) lk_env_const_proof_fastpath_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_env_const_proof_fastpath_wp _
      lkObjTagSpec_mono lkCtorGetSpec_mono (lkCinfoCValFieldSpec_mono 1)
      (lkCinfoCValFieldSpec_mono 2) lkScFastAppLitEqRoSpec_mono lkExprEqualRoSafeSpec_mono
      (sfCanonΓL1_has_env_clean_valid_full ro hnd)
      (sfCanonΓL1_has_env_find_clean_cinfo ro hnd)
      (FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd)
      (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd)
      (sfCanonΓL1_has_cinfo_lparams ro hnd)
      (sfCanonΓL1_has_cinfo_type ro hnd)
      (sfCanonΓL1_has_sc_fast_app_lit_eq_ro ro hnd)
      (sfCanonΓL1_has_expr_equal_roSafe ro hnd) xs m Q _ hs)

/-! ## 2. Layer-2, SyncPlain, & Pre-Env Proof-Gate Callee `.Has` Lifts -/

theorem sfL2_has_tc_init {semL2 : Env → Env} {stepCost minFloor maxB : Nat}
    {semAt : Env → Nat → Env} {ro : RoState} {Γ₀ : Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ₀)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {k : Nat} (hfl : minFloor ≤ k) (hsc : stepCost ≤ k) (hmb : k ≤ maxB) :
    (semAt Γ₀ k).Has "lk_tc_init" lkTcInitSpec := fun xs m Q X hs => by
  have hLc : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_lctx_init" lkLctxInitSpec := by
    rintro ⟨lctx, pool, ⟨⟩⟩ m0 Q0 X0 ⟨R0, hm0, hQ0⟩
    have h1 : (region lctx 8 ⋆ region (lctx + 8#64) 16 ⋆ R0) m0 := by
      have hs1 := region_split (a := lctx) (n1 := 8) (n2 := 16) (by decide)
      have h1' : (region lctx (8 + 16) ⋆ R0) m0 := hm0
      rw [hs1] at h1'; fperm h1'
    have h2 : (region (lctx + 8#64) 8 ⋆ region (lctx + 8#64 + 8#64) 8 ⋆ region lctx 8 ⋆ R0) m0 := by
      have hs2 := region_split (a := lctx + 8#64) (n1 := 8) (n2 := 8) (by decide)
      have h2' : (region (lctx + 8#64) (8 + 8) ⋆ (region lctx 8 ⋆ R0)) m0 := by fperm h1
      rw [hs2] at h2'; fperm h2'
    obtain ⟨w0, hm0'⟩ := region_to_cell64 (by framecalc using h2 : (region lctx 8 ⋆ _) m0)
    obtain ⟨w1, hm1'⟩ := region_to_cell64
      (by framecalc using hm0' : (region (lctx + 8#64) 8 ⋆ _) m0)
    obtain ⟨w2, hm2'⟩ := region_to_cell64
      (by have ha : lctx + 8#64 + 8#64 = lctx + 16#64 := by bv_omega
          rw [ha] at hm1'; framecalc using hm1' : (region (lctx + 16#64) 8 ⋆ _) m0)
    exact sfCanonΓL1_has_lctx_init ro hnd (lctx, pool, ()) m0 Q0 X0
      ⟨w0, w1, w2, R0, by unfold sfLocalCtxMem; framecalc using hm2',
       fun m1 hm1 => hQ0 m1
         (by unfold sfLocalCtxMem at hm1; unfold lkLocalCtxMem; framecalc using hm1)⟩
  exact api.hstep Γ₀ k lk_tc_init
    (rl_mem_l2_of_state (by simp [lkTcStateSrc_fns]) rfl rfl) hfl hsc hmb xs m Q X
    (lk_tc_init_wp _
      (sfL2_has_l1_d2 api hL1 (by decide) (by decide) hLc (k - stepCost)) xs m Q X hs)

theorem sfCanonΓSyncPlain_has_sync_ctx_env_ext {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (apiP : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2PSub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor ≤ maxB) (hsc : stepCost ≤ maxB) :
    (sfCanonΓSyncPlain L1Mod L2PlainMod semL2Plain ro).Has "lk_sf_sync_ctx_env"
      (lkSfSyncCtxEnvSpec lkTcStateClearCachesExtSpec) := by
  have h1bLe : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓ1bPlain L1Mod ro) := by
    have hEq : sfCanonΓ1b L1Mod L2PlainMod semL2Plain false ro = sfCanonΓ1bPlain L1Mod ro := by
      unfold sfCanonΓ1b sfCanonΓ1bPlain sfCanonΨ1b; rfl
    rw [← hEq]; exact sfCanonΓ1b_of_L1 deps false ro hL1Le
  have hClr : (sfCanonΓ2Plain L1Mod L2PlainMod semL2Plain ro).Has "lk_tc_state_clear_caches"
      lkTcStateClearCachesExtSpec := fun xs m Q X hs => by
    have hmem : lk_tc_state_clear_caches ∈ lkSfTcEngineSccMod.fns :=
      rl_mem_l2_of_state (by simp [lkTcStateSrc_fns]) rfl rfl
    have hmemN : "lk_tc_state_clear_caches" ∈ L2PlainMod.fns.map Fn.name :=
      List.mem_map_of_mem (hL2PSub _ hmem)
    unfold sfCanonΓ2Plain extendSemEnv
    rw [ite_eq_left hmemN]
    exact apiP.hsem (sfCanonΓ1bPlain L1Mod ro) "lk_tc_state_clear_caches" [i64] [] xs m Q
      (fun _ _ _ _ => False)
      (sfL2_has_tc_state_clear_caches_ext apiP h1bLe hndRt hfl hsc (Nat.le_refl _) xs m Q
        (fun _ _ _ _ => False) (lkTcStateClearCachesExtSpec_mono _ _ _ _ _ _ hs fun _ _ h => h))
  have hxf2 : EnvXFree (sfCanonΓ2Plain L1Mod L2PlainMod semL2Plain ro) := by
    unfold sfCanonΓ2Plain; exact extendSemEnv_xFree _ _ _
  have hClr0 : (foldFnEnv ro sfBotCodeSpec (sfCanonΓ2Plain L1Mod L2PlainMod semL2Plain ro) []).Has
      "lk_tc_state_clear_caches" lkTcStateClearCachesExtSpec := fun xs m Q X hs => by
    rw [foldFnEnv_eq_of_not_mem (by decide)]
    exact hxf2 _ _ _ _ _ _ X _ (hClr xs m Q X hs)
  unfold sfCanonΓSyncPlain
  change (foldFnEnv ro sfBotCodeSpec _ ([] ++ lk_sf_sync_ctx_env :: [])).Has
    "lk_sf_sync_ctx_env" (lkSfSyncCtxEnvSpec lkTcStateClearCachesExtSpec)
  exact foldFnEnv_has_of_funcWp_split hxf2 (by decide)
    (fun xs m Q hs => lk_sf_sync_ctx_env_wp _ lkTcStateClearCachesExtSpec_mono hClr0 xs m Q _ hs)
    (fun _ _ _ _ _ h => h)

theorem sfFinalMvCheckProofPreEnv_has_mk_expected_cs_type {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfFinalMvCheckProofPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_sf_mk_expected_cs_type"
      (lkSfMkExpectedCsTypeSpec
        (lkSfMkCsApp3Spec lkIncSpec lkDecReachSpec lkCpp0MkNatLitExprReachSpec
          lkNatFromU64ReachSpec lkExprMkAppReachSpec)
        lkDecReachSpec lkNatFromU64ReachSpec lkCpp0MkNatLitExprReachSpec lkExprMkAppReachSpec) := by
  let Γs := sfCanonΓSyncPlain L1Mod L2PlainMod semL2Plain ro
  let Ψ := sfCoreVmCodeSpec (sfCanonΓL1 L1Mod) ro
  have hxb : EnvXFree Γs := by unfold Γs sfCanonΓSyncPlain; exact foldFnEnv_xFree _ _ _ _
  have hL1ToS : ∀ {g a b} {S : Spec a b}, (sfCanonΓL1 lkSfRtLiveMod ro).Has g S →
      g ∉ lkSfModeVSrc_fns.map Fn.name → Γs.Has g S := fun hg hnin xs m Q X hs => by
    have h1 := sfCanonΓplain_of_L1 deps ro hL1Le hg xs m Q X hs
    unfold sfCanonΓplain at h1; rw [foldFnEnv_eq_of_not_mem hnin] at h1
    exact hxb _ _ _ _ _ _ _ X h1
  have hInc := hL1ToS (sfCanonΓL1_has_inc ro hndRt) (by decide)
  have hDec := hL1ToS (sfCanonΓL1_has_dec_reach ro hndRt) (by decide)
  have hNat := hL1ToS (sfCanonΓL1_has_nat_from_u64_reach ro hndRt) (by decide)
  have hApp := hL1ToS (sfCanonΓL1_has_expr_mk_app_reach_pg ro hndRt) (by decide)
  have hMkLit : Γs.Has "lk_cpp0_mk_nat_lit_expr" lkCpp0MkNatLitExprReachSpec :=
    sfCanonΓSyncPlain_of_1bPlain deps ro (by decide)
      (sfCanonΓ1b_has_mk_nat_lit_reach false ro hL1Le hndRt) (by decide)
  have hLift0 : ∀ {g a b} {S : Spec a b}, Γs.Has g S →
      (foldFnEnv ro Ψ Γs []).Has g S := fun hg xs m Q X hs => by
    rw [foldFnEnv_eq_of_not_mem (by simp)]
    exact hxb _ _ _ _ _ _ X _ (hg xs m Q X hs)
  have hApp3 : (foldFnEnv ro Ψ Γs [lk_sf_mk_cs_app3]).Has "lk_sf_mk_cs_app3"
      (lkSfMkCsApp3Spec lkIncSpec lkDecReachSpec lkCpp0MkNatLitExprReachSpec
        lkNatFromU64ReachSpec lkExprMkAppReachSpec) :=
    foldFnEnv_has_of_wpRoInd_split (pre := []) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_mk_cs_app3_wp ro _ Ψ rl_incSpec_mono lkDecReachSpec_mono
        lkCpp0MkNatLitExprReachSpec_mono lkNatFromU64ReachSpec_mono lkExprMkAppReachSpec_mono
        (hLift0 hInc) (hLift0 hDec) (hLift0 hMkLit) (hLift0 hNat) (hLift0 hApp) xs m Q _ hs)
      (fun _ _ _ _ _ h => h)
  have hLift1 : ∀ {g a b} {S : Spec a b}, Γs.Has g S → g ≠ "lk_sf_mk_cs_app3" →
      (foldFnEnv ro Ψ Γs [lk_sf_mk_cs_app3]).Has g S := fun hg hne xs m Q X hs => by
    rw [foldFnEnv_eq_of_not_mem (by simp [lk_sf_mk_cs_app3, hne])]
    exact hxb _ _ _ _ _ _ X _ (hg xs m Q X hs)
  unfold sfFinalMvCheckProofPreEnv
  change (foldFnEnv ro Ψ Γs ([lk_sf_mk_cs_app3] ++ lk_sf_mk_expected_cs_type :: [])).Has _ _
  exact foldFnEnv_has_of_wpRoInd_split hxb (by decide)
    (fun xs m Q hs => lk_sf_mk_expected_cs_type_wp ro _ Ψ rl_mkCsApp3_mono lkDecReachSpec_mono
      lkNatFromU64ReachSpec_mono lkCpp0MkNatLitExprReachSpec_mono lkExprMkAppReachSpec_mono
      hApp3 (hLift1 hDec (by decide)) (hLift1 hNat (by decide))
      (hLift1 hMkLit (by decide)) (hLift1 hApp (by decide)) xs m Q _ hs)
    (fun _ _ _ _ _ h => h)

theorem sfFinalNbCheckProofPreEnv_has_nb_mk_expected_type {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (bins : List VerifiedNativeBin) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfFinalNbCheckProofPreEnv L1Mod L2PlainMod semL2Plain bins ro).Has
      "lk_sf_nb_mk_expected_type"
      (lkSfNbMkExpectedTypeSpec
        (lkSfNbMkAppBorrowedNatSpec lkIncSpec lkCpp0MkNatLitExprReachSpec lkExprMkAppReachSpec)
        (lkSfNbMkU64ExprSpec lkNatFromU64ReachSpec lkCpp0MkNatLitExprReachSpec lkIncSpec
          lkExprMkAppReachSpec)
        lkIncSpec lkDecReachSpec lkExprMkAppReachSpec) := by
  let Γp := sfCanonΓplain L1Mod L2PlainMod semL2Plain ro
  let Ψ := lkSfNativeBinsCodeSpec ro bins
  have hxb : EnvXFree Γp := by unfold Γp sfCanonΓplain; exact foldFnEnv_xFree _ _ _ _
  have hL1p : ∀ {g a b} {S : Spec a b}, (sfCanonΓL1 lkSfRtLiveMod ro).Has g S → Γp.Has g S :=
    fun hg => sfCanonΓplain_of_L1 deps ro hL1Le hg
  have hIncP := hL1p (sfCanonΓL1_has_inc ro hndRt)
  have hDecP := hL1p (sfCanonΓL1_has_dec_reach ro hndRt)
  have hNatP := hL1p (sfCanonΓL1_has_nat_from_u64_reach ro hndRt)
  have hAppP := hL1p (sfCanonΓL1_has_expr_mk_app_reach_pg ro hndRt)
  have hMkLitP : Γp.Has "lk_cpp0_mk_nat_lit_expr" lkCpp0MkNatLitExprReachSpec :=
    sfCanonΓplain_of_1bPlain deps ro (by decide)
      (sfCanonΓ1b_has_mk_nat_lit_reach false ro hL1Le hndRt) (by decide) (by decide)
  have hLift : ∀ (fs : List Fn) {g a b} {S : Spec a b}, Γp.Has g S →
      g ∉ fs.map Fn.name → (foldFnEnv ro Ψ Γp fs).Has g S :=
    fun fs _ _ _ _ hg hnin xs m Q X hs => by
    rw [foldFnEnv_eq_of_not_mem hnin]; exact hxb _ _ _ _ _ _ X _ (hg xs m Q X hs)
  let p0 := nbPreZero ++ [lk_sf_nb_zero_bytes, lk_sf_nb_extract_args, lk_sf_nb_recognize_trigger]
  have hBn : (foldFnEnv ro Ψ Γp (p0 ++ [lk_sf_nb_mk_app_borrowed_nat])).Has
      "lk_sf_nb_mk_app_borrowed_nat"
      (lkSfNbMkAppBorrowedNatSpec lkIncSpec lkCpp0MkNatLitExprReachSpec lkExprMkAppReachSpec) :=
    foldFnEnv_has_of_wpRoInd_split (pre := p0) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_nb_mk_app_borrowed_nat_wp ro _ Ψ rl_incSpec_mono
        lkCpp0MkNatLitExprReachSpec_mono lkExprMkAppReachSpec_mono
        (hLift p0 hIncP (by decide)) (hLift p0 hMkLitP (by decide))
        (hLift p0 hAppP (by decide)) xs m Q _ hs)
      (fun _ _ _ _ _ h => h)
  have hU6 : (foldFnEnv ro Ψ Γp
      (p0 ++ [lk_sf_nb_mk_app_borrowed_nat, lk_sf_nb_mk_u64_expr])).Has "lk_sf_nb_mk_u64_expr"
      (lkSfNbMkU64ExprSpec lkNatFromU64ReachSpec lkCpp0MkNatLitExprReachSpec lkIncSpec
        lkExprMkAppReachSpec) := by
    have hEq : p0 ++ [lk_sf_nb_mk_app_borrowed_nat, lk_sf_nb_mk_u64_expr] =
        (p0 ++ [lk_sf_nb_mk_app_borrowed_nat]) ++ lk_sf_nb_mk_u64_expr :: [] := by
      simp [List.append_assoc]
    rw [hEq]
    exact foldFnEnv_has_of_wpRoInd_split hxb (by decide)
      (fun xs m Q hs => lk_sf_nb_mk_u64_expr_wp ro _ Ψ lkNatFromU64ReachSpec_mono
        lkCpp0MkNatLitExprReachSpec_mono rl_incSpec_mono lkExprMkAppReachSpec_mono
        (hLift _ hNatP (by decide)) (hLift _ hMkLitP (by decide))
        (hLift _ hIncP (by decide)) (hLift _ hAppP (by decide)) xs m Q _ hs)
      (fun _ _ _ _ _ h => h)
  have hEqTop : sfFinalNbPreCheckProofFns =
      (p0 ++ [lk_sf_nb_mk_app_borrowed_nat, lk_sf_nb_mk_u64_expr]) ++
        lk_sf_nb_mk_expected_type :: [] := by
    unfold sfFinalNbPreCheckProofFns p0; simp [List.append_assoc]
  unfold sfFinalNbCheckProofPreEnv; rw [hEqTop]
  exact foldFnEnv_has_of_wpRoInd_split hxb (by decide)
    (fun xs m Q hs => lk_sf_nb_mk_expected_type_wp ro _ Ψ rl_nbMkAppBorrowedNat_mono
      rl_nbMkU64Expr_mono rl_incSpec_mono lkDecReachSpec_mono lkExprMkAppReachSpec_mono
      (fun x m' Q' X' h' => by
        have hEq2 : p0 ++ [lk_sf_nb_mk_app_borrowed_nat, lk_sf_nb_mk_u64_expr] =
            (p0 ++ [lk_sf_nb_mk_app_borrowed_nat]) ++ [lk_sf_nb_mk_u64_expr] := by
          simp [List.append_assoc]
        rw [hEq2, foldFnEnv_append _ _ hxb, foldFnEnv_eq_of_not_mem (by decide)]
        have hxf1 : EnvXFree (foldFnEnv ro Ψ Γp (p0 ++ [lk_sf_nb_mk_app_borrowed_nat])) :=
          foldFnEnv_xFree _ _ _ _
        exact hxf1 _ _ _ _ _ _ X' _ (hBn x m' Q' X' h'))
      hU6 (hLift _ hIncP (by decide)) (hLift _ hDecP (by decide))
      (hLift _ hAppP (by decide)) xs m Q _ hs)
    (fun _ _ _ _ _ h => h)

/-! ## 3. Plugged MR 83 + MR 116 Proof-Gate Safety (`0` `lk_expr_equal`, `0` `.Has` Hyps!) -/

/-- **Direct Plugged MR 83 + MR 116 Mode-V Proof-Gate Total Safety:**
discharges `sfFinalMvCheckProofSpec` unconditionally from `deps`, `apiP`, `core`, `hDeqPost`
— with MR 116's `sfCanonΓL1_has_expr_equal_totalSafe` AND ALL 11 callee `.Has` facts plugged in! -/
theorem sfFinalMvCheckProofSpec_total_safe_plugged
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (apiP : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2PSub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor + stepCost ≤ maxB) (hsc : 2 * stepCost ≤ maxB) {rt : BitVec 64}
    (core : SfTcCoreTotalSafe L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain false ro rt)
    (hDeqPost : SfDeqAfterChkSafe core.S_tcIsDefEq rt)
    {wctx envP blk hkCfg trig roH pm cw cs pExec u8 u9 mrd fl u12 : BitVec 64}
    {wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64} {uc pi cpi : BitVec 32}
    {k32 p32 : BitVec 32} {pN iN sL fu pf : BitVec 64} {mctx : BitVec 64}
    {cwE csE proofExpr : LkExpr} {progNat inBufNat : Nat}
    {envData : LkDecodeEnvData} {mvTc : LkDecodeTcStateData} {mvEnv : BitVec 64}
    {st : DecodeSt} {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hrtNe : rt ≠ 0#64) (hEnv : UnivDeclStepTotalSafeBase.sfSafeEnvInv st envP envData)
    (hMvTc : UnivSafeAddIndGlueBase.sfSafeMvTcInv st blk mvEnv mvTc)
    (hCw : cw ≠ 0#64 → LiveExprIn st.1 cw cwE ∧
      HeapReach st.1 (fun q => 0 < bagAdd envData.bag (bagAdd mvTc.bag roots) q) cw)
    (hCs : cs ≠ 0#64 → LiveExprIn st.1 cs csE ∧
      HeapReach st.1 (fun q => 0 < bagAdd envData.bag (bagAdd mvTc.bag roots) q) cs)
    (hProg : LiveNatIn st.1 pN progNat) (hIn : LiveNatIn st.1 iN inBufNat)
    (hPrf : LiveExprIn st.1 pf proofExpr)
    (hRPn : HeapReach st.1 (fun q => 0 < roots q) pN)
    (hRIn : HeapReach st.1 (fun q => 0 < roots q) iN)
    (hRPrf : HeapReach st.1 (fun q => 0 < bagAdd envData.bag roots q) pf)
    (hm : (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd mvTc.bag roots)) ⋆
           TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
             fuel0 0#32 uc pi cpi cenv cver ⋆
           envData.mem st envP ⋆ mvTc.mem st blk rt 0#64 mvEnv ⋆
           lkSfWpTriggerMem trig k32 p32 pN iN sL fu pf ⋆
           lkSfModeVCtxMem mctx blk hkCfg trig roH pm cw cs pExec u8 u9 mrd fl u12 ⋆ F) m)
    (hQ : ∀ (prfOk werr' : BitVec 32) (st' : DecodeSt) (ex' : Bag)
        (mvTc' : LkDecodeTcStateData) (mvEnv' : BitVec 64) (m' : Mem 64),
      LkDecodePreservesReach st st' roots
        (fun q => q = blk ∨ q = envP ∨ ∀ mF, F mF → q ∈ mF) →
      UnivDeclStepTotalSafeBase.sfSafeEnvInv st' envP envData →
      UnivSafeAddIndGlueBase.sfSafeMvTcInv st' blk mvEnv' mvTc' →
      (prfOk ≠ 0#32 → werr' = 0#32 ∧
        lkDecodeModel.den st' pN (.nat progNat) ∧
        lkDecodeModel.den st' iN (.nat inBufNat)) →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd envData.bag (bagAdd mvTc'.bag roots))) ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
         fuel0 werr' uc pi cpi cenv cver ⋆
       envData.mem st' envP ⋆ mvTc'.mem st' blk rt 0#64 mvEnv' ⋆
       lkSfWpTriggerMem trig k32 p32 pN iN sL fu pf ⋆
       lkSfModeVCtxMem mctx blk hkCfg trig roH pm cw cs pExec u8 u9 mrd fl u12 ⋆ F) m' →
      Q (prfOk, ()) m') :
    sfFinalMvCheckProofSpec L1Mod L2PlainMod semL2Plain ro (rt, wctx, mctx, ()) m Q X := by
  let Γ := sfFinalMvCheckProofPreEnv L1Mod L2PlainMod semL2Plain ro
  have hEqPack := sfCanonΓL1_has_expr_equal_totalSafe ro rt
  have hxbS : EnvXFree (sfCanonΓSyncPlain L1Mod L2PlainMod semL2Plain ro) := by
    unfold sfCanonΓSyncPlain; exact foldFnEnv_xFree _ _ _ _
  have hxb2 : EnvXFree (sfCanonΓ2Plain L1Mod L2PlainMod semL2Plain ro) := by
    unfold sfCanonΓ2Plain; exact extendSemEnv_xFree _ _ _
  have h1bLe : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓ1bPlain L1Mod ro) := by
    have hEq : sfCanonΓ1b L1Mod L2PlainMod semL2Plain false ro = sfCanonΓ1bPlain L1Mod ro := by
      unfold sfCanonΓ1b sfCanonΓ1bPlain sfCanonΨ1b; rfl
    rw [← hEq]; exact sfCanonΓ1b_of_L1 deps false ro hL1Le
  have hL1ToPre : ∀ {g a b} {S : Spec a b}, (sfCanonΓL1 lkSfRtLiveMod ro).Has g S →
      g ∉ lkSfModeVSrc_fns.map Fn.name → Γ.Has g S := fun hg hnin xs m' Q' X' hs => by
    have h1 := sfCanonΓplain_of_L1 deps ro hL1Le hg xs m' Q' X' hs
    unfold sfCanonΓplain at h1; rw [foldFnEnv_eq_of_not_mem hnin] at h1
    unfold Γ sfFinalMvCheckProofPreEnv
    rw [foldFnEnv_eq_of_not_mem (fun hm => hnin (by
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
      simp only [lkSfModeVSrc_fns, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false]
      rcases hm with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)))]
    exact hxbS _ _ _ _ _ _ _ _ h1
  have h2PToPre : ∀ {g a b} {S : Spec a b},
      (sfCanonΓ2Plain L1Mod L2PlainMod semL2Plain ro).Has g S →
      g ≠ "lk_sf_sync_ctx_env" → g ≠ "lk_sf_mk_cs_app3" → g ≠ "lk_sf_mk_expected_cs_type" →
      Γ.Has g S := fun hg h1 h2 h3 xs m' Q' X' hs => by
    unfold Γ sfFinalMvCheckProofPreEnv
    rw [foldFnEnv_eq_of_not_mem (by simp [lk_sf_mk_cs_app3, lk_sf_mk_expected_cs_type, h2, h3])]
    unfold sfCanonΓSyncPlain
    rw [foldFnEnv_eq_of_not_mem (by simp [lk_sf_sync_ctx_env, h1])]
    exact hxb2 _ _ _ _ _ _ X' _ (hg xs m' Q' X' hs)
  have hΓ2Eq : sfCanonΓ2 L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain false ro =
      sfCanonΓ2Plain L1Mod L2PlainMod semL2Plain ro := by
    unfold sfCanonΓ2 sfCanonΓ2Plain sfCanonΓ1b sfCanonΓ1bPlain sfCanonΨ1b; rfl
  have hL2ApiP : ∀ {f : Fn} {S : Spec f.as f.rs}, f ∈ lkSfTcEngineSccMod.fns → S.XFree →
      (semAt (sfCanonΓ1bPlain L1Mod ro) maxB).Has f.name S →
      (sfCanonΓ2Plain L1Mod L2PlainMod semL2Plain ro).Has f.name S := by
    intro f S hf hxf hS xs m' Q' X' hs
    unfold sfCanonΓ2Plain extendSemEnv
    rw [ite_eq_left (List.mem_map_of_mem (hL2PSub _ hf))]
    exact apiP.hsem (sfCanonΓ1bPlain L1Mod ro) f.name f.as f.rs xs m' Q' (fun _ _ _ _ => False)
      (hS xs m' Q' (fun _ _ _ _ => False) (hxf _ _ _ _ _ hs))
  have hSync : Γ.Has "lk_sf_sync_ctx_env" (lkSfSyncCtxEnvSpec lkTcStateClearCachesExtSpec) := by
    intro xs m' Q' X' hs
    unfold Γ sfFinalMvCheckProofPreEnv; rw [foldFnEnv_eq_of_not_mem (by decide)]
    exact hxbS _ _ _ _ _ _ X' _
      (sfCanonΓSyncPlain_has_sync_ctx_env_ext deps apiP hL2PSub ro hL1Le hndRt
        (by omega) (by omega) xs m' Q' X' hs)
  have hTcInit : Γ.Has "lk_tc_init" lkTcInitSpec :=
    h2PToPre (hL2ApiP (f := lk_tc_init) (rl_mem_l2_of_state (by simp [lkTcStateSrc_fns]) rfl rfl)
      (fun _ _ _ _ _ h => h)
      (sfL2_has_tc_init apiP h1bLe hndRt (by omega) (by omega) (Nat.le_refl _)))
      (by decide) (by decide) (by decide)
  have hTcDest : Γ.Has "lk_tc_destroy" lkTcDestroyExtSpec :=
    h2PToPre (hL2ApiP (f := lk_tc_destroy) (rl_mem_l2_of_state (by simp [lkTcStateSrc_fns]) rfl rfl)
      (fun _ _ _ _ _ h => h)
      (sfL2_has_tc_destroy_ext apiP h1bLe hndRt hfl hsc (Nat.le_refl _)))
      (by decide) (by decide) (by decide)
  exact lk_sf_mode_v_check_proof_compiled_total_safe ro Γ
    (sfCoreVmCodeSpec (sfCanonΓL1 L1Mod) ro) core hDeqPost hEqPack.1 hEqPack.2.2
    (sfFinalMvCheckProofPreEnv_has_mk_expected_cs_type deps ro hL1Le hndRt)
    (hL1ToPre (sfCanonΓL1_has_env_const_proof_fastpath_roSafe ro hndRt) (by decide))
    hSync
    (hL1ToPre (sfCanonΓL1_has_mheap_malloc ro hndRt) (by decide))
    (hL1ToPre (sfCanonΓL1_has_mheap_free ro hndRt) (by decide))
    hTcInit hTcDest
    (hL1ToPre (sfCanonΓL1_has_sf_list_nil ro hndRt) (by decide))
    (h2PToPre (hΓ2Eq ▸ core.hChkHas) (by decide) (by decide) (by decide))
    (h2PToPre (hΓ2Eq ▸ core.hDeqHas) (by decide) (by decide) (by decide))
    (hL1ToPre (sfCanonΓL1_has_dec_reach ro hndRt) (by decide))
    hrtNe hEnv hMvTc hCw hCs hProg hIn hPrf hRPn hRIn hRPrf hm hQ

/-- **Direct Plugged MR 83 + MR 116 NativeBin Proof-Gate Total Safety:**
discharges `sfFinalNbCheckProofSpec` unconditionally from `deps`, `apiP`, `core`, `hDeqPost`
— with MR 116's `sfCanonΓL1_has_expr_equal_totalSafe` AND ALL 11 callee `.Has` facts plugged in! -/
theorem sfFinalNbCheckProofSpec_total_safe_plugged
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (apiP : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2PSub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (bins : List VerifiedNativeBin) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor + stepCost ≤ maxB) (hsc : 2 * stepCost ≤ maxB) {rt : BitVec 64}
    (core : SfTcCoreTotalSafe L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain false ro rt)
    (hDeqPost : SfDeqAfterChkSafe core.S_tcIsDefEq rt)
    {wctx cbCtx envP blk pins np tbl nEnt trBuf singH sbaH zbaH u64H mrd fl rsv : BitVec 64}
    {wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64} {uc pi cpi : BitVec 32}
    {idx : Nat} {shW : List (BitVec 64)} (hidx : idx < shW.length)
    {b0N b1N b0Sz b1Sz wc proofE t7 : BitVec 64}
    {shE sbaE zbaE proofExpr : LkExpr} {n0 n1 : Nat}
    {envData : LkDecodeEnvData} {mvTc : LkDecodeTcStateData} {mvEnv : BitVec 64}
    {st : DecodeSt} {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hrtNe : rt ≠ 0#64) (hEnv : UnivDeclStepTotalSafeBase.sfSafeEnvInv st envP envData)
    (hMvTc : UnivSafeAddIndGlueBase.sfSafeMvTcInv st blk mvEnv mvTc)
    (hSh : shW[idx]'hidx ≠ 0#64 → LiveExprIn st.1 (shW[idx]'hidx) shE ∧
      HeapReach st.1 (fun q => 0 < bagAdd envData.bag (bagAdd mvTc.bag roots) q) (shW[idx]'hidx))
    (hSba : LiveExprIn st.1 sbaH sbaE)
    (hRSba : HeapReach st.1 (fun q => 0 < bagAdd envData.bag (bagAdd mvTc.bag roots) q) sbaH)
    (hZba : LiveExprIn st.1 zbaH zbaE)
    (hRZba : HeapReach st.1 (fun q => 0 < bagAdd envData.bag (bagAdd mvTc.bag roots) q) zbaH)
    (hB0 : LiveNatIn st.1 b0N n0) (hB1 : LiveNatIn st.1 b1N n1)
    (hPrf : LiveExprIn st.1 proofE proofExpr)
    (hRB0 : HeapReach st.1 (fun q => 0 < roots q) b0N)
    (hRB1 : HeapReach st.1 (fun q => 0 < roots q) b1N)
    (hRPrf : HeapReach st.1 (fun q => 0 < bagAdd envData.bag roots q) proofE)
    (hm : (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd mvTc.bag roots)) ⋆
           TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
             fuel0 0#32 uc pi cpi cenv cver ⋆
           envData.mem st envP ⋆ mvTc.mem st blk rt 0#64 mvEnv ⋆
           lkSfNativeBinCtxMem cbCtx blk pins np tbl nEnt trBuf singH sbaH zbaH u64H mrd fl rsv ⋆
           array64 trBuf [BitVec.ofNat 64 idx, b0N, b1N, b0Sz, b1Sz, wc, proofE, t7] ⋆
           array64 singH shW ⋆ F) m)
    (hQ : ∀ (prfOk werr' : BitVec 32) (st' : DecodeSt) (ex' : Bag)
        (mvTc' : LkDecodeTcStateData) (mvEnv' : BitVec 64) (m' : Mem 64),
      LkDecodePreservesReach st st' roots
        (fun q => q = blk ∨ q = envP ∨ ∀ mF, F mF → q ∈ mF) →
      UnivDeclStepTotalSafeBase.sfSafeEnvInv st' envP envData →
      UnivSafeAddIndGlueBase.sfSafeMvTcInv st' blk mvEnv' mvTc' →
      (prfOk ≠ 0#32 → werr' = 0#32 ∧
        lkDecodeModel.den st' b0N (.nat n0) ∧
        lkDecodeModel.den st' b1N (.nat n1)) →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd envData.bag (bagAdd mvTc'.bag roots))) ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
         fuel0 werr' uc pi cpi cenv cver ⋆
       envData.mem st' envP ⋆ mvTc'.mem st' blk rt 0#64 mvEnv' ⋆
       lkSfNativeBinCtxMem cbCtx blk pins np tbl nEnt trBuf singH sbaH zbaH u64H mrd fl rsv ⋆
       array64 trBuf [BitVec.ofNat 64 idx, b0N, b1N, b0Sz, b1Sz, wc, proofE, t7] ⋆
       array64 singH shW ⋆ F) m' →
      Q (prfOk, ()) m') :
    sfFinalNbCheckProofSpec L1Mod L2PlainMod semL2Plain bins ro (rt, wctx, cbCtx, ()) m Q X := by
  let Γ := sfFinalNbCheckProofPreEnv L1Mod L2PlainMod semL2Plain bins ro
  have hEqPack := sfCanonΓL1_has_expr_equal_totalSafe ro rt
  have hxbP : EnvXFree (sfCanonΓplain L1Mod L2PlainMod semL2Plain ro) := by
    unfold sfCanonΓplain; exact foldFnEnv_xFree _ _ _ _
  have hxbS : EnvXFree (sfCanonΓSyncPlain L1Mod L2PlainMod semL2Plain ro) := by
    unfold sfCanonΓSyncPlain; exact foldFnEnv_xFree _ _ _ _
  have hxb2 : EnvXFree (sfCanonΓ2Plain L1Mod L2PlainMod semL2Plain ro) := by
    unfold sfCanonΓ2Plain; exact extendSemEnv_xFree _ _ _
  have h1bLe : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓ1bPlain L1Mod ro) := by
    have hEq : sfCanonΓ1b L1Mod L2PlainMod semL2Plain false ro = sfCanonΓ1bPlain L1Mod ro := by
      unfold sfCanonΓ1b sfCanonΓ1bPlain sfCanonΨ1b; rfl
    rw [← hEq]; exact sfCanonΓ1b_of_L1 deps false ro hL1Le
  have hPToPre : ∀ {g a b} {S : Spec a b},
      (sfCanonΓplain L1Mod L2PlainMod semL2Plain ro).Has g S →
      g ∉ sfFinalNbPreCheckProofFns.map Fn.name → Γ.Has g S := fun hg hnin xs m' Q' X' hs => by
    unfold Γ sfFinalNbCheckProofPreEnv; rw [foldFnEnv_eq_of_not_mem hnin]
    exact hxbP _ _ _ _ _ _ X' _ (hg xs m' Q' X' hs)
  have hL1ToPre : ∀ {g a b} {S : Spec a b}, (sfCanonΓL1 lkSfRtLiveMod ro).Has g S →
      g ∉ sfFinalNbPreCheckProofFns.map Fn.name → Γ.Has g S := fun hg hnin =>
    hPToPre (sfCanonΓplain_of_L1 deps ro hL1Le hg) hnin
  have h2PToPre : ∀ {g a b} {S : Spec a b},
      (sfCanonΓ2Plain L1Mod L2PlainMod semL2Plain ro).Has g S →
      g ≠ "lk_sf_sync_ctx_env" → g ∉ lkSfModeVSrc_fns.map Fn.name →
      g ∉ sfFinalNbPreCheckProofFns.map Fn.name → Γ.Has g S := fun hg h1 h2 h3 =>
    hPToPre (fun xs m' Q' X' hs => by
      unfold sfCanonΓplain; rw [foldFnEnv_eq_of_not_mem h2]
      unfold sfCanonΓSyncPlain; rw [foldFnEnv_eq_of_not_mem (by simp [lk_sf_sync_ctx_env, h1])]
      exact hxb2 _ _ _ _ _ _ X' _ (hg xs m' Q' X' hs)) h3
  have hΓ2Eq : sfCanonΓ2 L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain false ro =
      sfCanonΓ2Plain L1Mod L2PlainMod semL2Plain ro := by
    unfold sfCanonΓ2 sfCanonΓ2Plain sfCanonΓ1b sfCanonΓ1bPlain sfCanonΨ1b; rfl
  have hL2ApiP : ∀ {f : Fn} {S : Spec f.as f.rs}, f ∈ lkSfTcEngineSccMod.fns → S.XFree →
      (semAt (sfCanonΓ1bPlain L1Mod ro) maxB).Has f.name S →
      (sfCanonΓ2Plain L1Mod L2PlainMod semL2Plain ro).Has f.name S := by
    intro f S hf hxf hS xs m' Q' X' hs
    unfold sfCanonΓ2Plain extendSemEnv
    rw [ite_eq_left (List.mem_map_of_mem (hL2PSub _ hf))]
    exact apiP.hsem (sfCanonΓ1bPlain L1Mod ro) f.name f.as f.rs xs m' Q' (fun _ _ _ _ => False)
      (hS xs m' Q' (fun _ _ _ _ => False) (hxf _ _ _ _ _ hs))
  have hSync : Γ.Has "lk_sf_sync_ctx_env" (lkSfSyncCtxEnvSpec lkTcStateClearCachesExtSpec) :=
    hPToPre (fun xs m' Q' X' hs => by
      unfold sfCanonΓplain; rw [foldFnEnv_eq_of_not_mem (by decide)]
      exact hxbS _ _ _ _ _ _ X' _
        (sfCanonΓSyncPlain_has_sync_ctx_env_ext deps apiP hL2PSub ro hL1Le hndRt
          (by omega) (by omega) xs m' Q' X' hs)) (by decide)
  have hTcInit : Γ.Has "lk_tc_init" lkTcInitSpec :=
    h2PToPre (hL2ApiP (f := lk_tc_init) (rl_mem_l2_of_state (by simp [lkTcStateSrc_fns]) rfl rfl)
      (fun _ _ _ _ _ h => h)
      (sfL2_has_tc_init apiP h1bLe hndRt (by omega) (by omega) (Nat.le_refl _)))
      (by decide) (by decide) (by decide)
  have hTcDest : Γ.Has "lk_tc_destroy" lkTcDestroyExtSpec :=
    h2PToPre (hL2ApiP (f := lk_tc_destroy) (rl_mem_l2_of_state (by simp [lkTcStateSrc_fns]) rfl rfl)
      (fun _ _ _ _ _ h => h)
      (sfL2_has_tc_destroy_ext apiP h1bLe hndRt hfl hsc (Nat.le_refl _)))
      (by decide) (by decide) (by decide)
  exact lk_sf_nb_check_proof_compiled_total_safe ro Γ (lkSfNativeBinsCodeSpec ro bins)
    core hDeqPost hEqPack.1 hEqPack.2.2
    (sfFinalNbCheckProofPreEnv_has_nb_mk_expected_type deps bins ro hL1Le hndRt)
    (hL1ToPre (sfCanonΓL1_has_env_const_proof_fastpath_roSafe ro hndRt) (by decide))
    hSync
    (hL1ToPre (sfCanonΓL1_has_mheap_malloc ro hndRt) (by decide))
    (hL1ToPre (sfCanonΓL1_has_mheap_free ro hndRt) (by decide))
    hTcInit hTcDest
    (hL1ToPre (sfCanonΓL1_has_sf_list_nil ro hndRt) (by decide))
    (h2PToPre (hΓ2Eq ▸ core.hChkHas) (by decide) (by decide) (by decide))
    (h2PToPre (hΓ2Eq ▸ core.hDeqHas) (by decide) (by decide) (by decide))
    (hL1ToPre (sfCanonΓL1_has_dec_reach ro hndRt) (by decide))
    hidx hrtNe hEnv hMvTc hSh hSba hRSba hZba hRZba hB0 hB1 hPrf hRB0 hRB1 hRPrf hm hQ

/-! ## 4. Rooted `sfCanonΓplain` Mode-V Callback Lifter (`lkRoRecognizeWpTriggerRootedSpec`) -/

/-- **Rooted `sfCanonΓplain` Lifter for `lk_sf_mode_v_cb` (`0` Mocks):**
wires real compiled `lk_sf_mode_v_cb` to rooted `lkRoRecognizeWpTriggerRootedSpec` AND
compiled `sfFinalMvCheckProofSpec` directly inside `sfCanonΓplain`! -/
theorem sfCanonΓplain_has_mode_v_cb_rooted {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓplain L1Mod L2PlainMod semL2Plain ro).Has "lk_sf_mode_v_cb"
      (lkSfModeVCbSpec lkRoRecognizeWpTriggerRootedSpec
        (lkSfModeVCbGatesSpec lkSfCheckExprStd3RoSpec lkSfVerifyEnvPinnedRealSpec
          (lkSfModeVExecSpec (sfFinalMvCheckProofSpec L1Mod L2PlainMod semL2Plain ro)
            (lkSfModeVRunJitSpec (sfCoreVmCodeSpec (sfCanonΓL1 L1Mod) ro)
              (lkDecObjSpec lkDecodeModel) lkDecMkResOkSpec lkDecMkProdSpec)))) := by
  let Γs := sfCanonΓSyncPlain L1Mod L2PlainMod semL2Plain ro
  let Ψ := sfCoreVmCodeSpec (sfCanonΓL1 L1Mod) ro
  let S_cp := sfFinalMvCheckProofSpec L1Mod L2PlainMod semL2Plain ro
  have hCpM : SpecMono S_cp := sfFinalMvCheckProofSpec_mono L1Mod L2PlainMod semL2Plain ro
  have hChkPrf := sfFinalMvCheckProof_has_compiled L1Mod L2PlainMod semL2Plain ro
  have hxb : EnvXFree Γs := by unfold Γs sfCanonΓSyncPlain; exact foldFnEnv_xFree _ _ _ _
  have hL1ToS : ∀ {g a b} {S : Spec a b}, (sfCanonΓL1 lkSfRtLiveMod ro).Has g S →
      g ∉ lkSfModeVSrc_fns.map Fn.name → Γs.Has g S := fun hg hnin xs m Q X hs => by
    have h1 := sfCanonΓplain_of_L1 deps ro hL1Le hg xs m Q X hs
    unfold sfCanonΓplain at h1; rw [foldFnEnv_eq_of_not_mem hnin] at h1
    exact hxb _ _ _ _ _ _ _ X h1
  have hRecogS := hL1ToS (sfCanonΓL1_has_ro_recognize_wp_trigger_rooted ro hndRt) (by decide)
  have hStd3S := hL1ToS (sfCanonΓL1_has_check_expr_std3_ro ro hndRt) (by decide)
  have hPinS := hL1ToS (sfCanonΓL1_has_verify_env_pinned ro hndRt) (by decide)
  have hDecS := hL1ToS (sfCanonΓL1_has_dec_obj ro hndRt) (by decide)
  have hMkResS : Γs.Has "lk_cpp0_mk_res_ok_pair_expr" lkDecMkResOkSpec :=
    sfCanonΓSyncPlain_of_1bPlain deps ro (by decide)
      (sfCanonΓ1b_has_mk_res_ok false ro hL1Le hndRt) (by decide)
  have hMkProdS : Γs.Has "lk_cpp0_mk_prod_nat_nat_expr" lkDecMkProdSpec :=
    sfCanonΓSyncPlain_of_1bPlain deps ro (by decide)
      (sfCanonΓ1b_has_mk_prod false ro hL1Le hndRt) (by decide)
  have hPsiM : ∀ p a b xs m P1 P2 E1 E2, (∀ r m', P1 r m' → P2 r m') →
      (∀ g c y m', E1 g c y m' → E2 g c y m') → Ψ p a b xs m P1 E1 → Ψ p a b xs m P2 E2 := by
    intro p a b xs m P1 P2 E1 E2 hP hE ⟨has, hbs, ha, hΓ⟩
    refine ⟨has, hbs, ha, ?_⟩; cases has; cases hbs
    unfold sfCanonΓL1 at hΓ ⊢
    exact lkSfFoldFnEnv_mono ro sfBotCodeSpec L1Mod.fns (fun _ _ _ _ _ _ _ => False)
      (fun _ _ _ _ _ _ _ _ _ _ _ h => False.elim h) _ _ _ _ _ _ _ _ _ hP hE hΓ
  let pre3 := [lk_sf_mk_cs_app3, lk_sf_mk_expected_cs_type, lk_sf_mode_v_check_proof]
  have hLiftPre : ∀ (fs : List Fn) {g a b} {S : Spec a b}, Γs.Has g S →
      g ∉ fs.map Fn.name → (foldFnEnv ro Ψ Γs fs).Has g S :=
    fun fs _ _ _ _ hg hnin xs m Q X hs => by
    rw [foldFnEnv_eq_of_not_mem hnin]; exact hxb _ _ _ _ _ _ X _ (hg xs m Q X hs)
  have hRunJit : (foldFnEnv ro Ψ Γs (pre3 ++ [lk_sf_mode_v_run_jit])).Has "lk_sf_mode_v_run_jit"
      (lkSfModeVRunJitSpec Ψ (lkDecObjSpec lkDecodeModel) lkDecMkResOkSpec lkDecMkProdSpec) :=
    foldFnEnv_has_of_wpRoInd_split (pre := pre3) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_mode_v_run_jit_wp ro _ Ψ rl_decObjSpec_mono lkDecMkResOkSpec_mono
        lkDecMkProdSpec_mono (hLiftPre pre3 hDecS (by decide))
        (hLiftPre pre3 hMkResS (by decide)) (hLiftPre pre3 hMkProdS (by decide)) xs m Q _ hs)
      (fun _ _ _ _ _ h => h)
  have hExec : (foldFnEnv ro Ψ Γs (pre3 ++ [lk_sf_mode_v_run_jit, lk_sf_mode_v_exec])).Has
      "lk_sf_mode_v_exec"
      (lkSfModeVExecSpec S_cp (lkSfModeVRunJitSpec Ψ (lkDecObjSpec lkDecodeModel)
        lkDecMkResOkSpec lkDecMkProdSpec)) := by
    have hEq : pre3 ++ [lk_sf_mode_v_run_jit, lk_sf_mode_v_exec] =
        (pre3 ++ [lk_sf_mode_v_run_jit]) ++ lk_sf_mode_v_exec :: [] := rfl
    rw [hEq]
    exact foldFnEnv_has_of_wpRoInd_split hxb (by decide)
      (fun xs m Q hs => lk_sf_mode_v_exec_wp ro _ Ψ hCpM
        (lkSfModeVRunJitSpec_mono hPsiM rl_decObjSpec_mono lkDecMkResOkSpec_mono
          lkDecMkProdSpec_mono)
        (fun x m' Q' X' h' => by
          rw [foldFnEnv_append _ _ hxb, foldFnEnv_eq_of_not_mem (by decide)]
          have hxf3 : EnvXFree (foldFnEnv ro Ψ Γs pre3) := foldFnEnv_xFree _ _ _ _
          exact hxf3 _ _ _ _ _ _ X' _ (hChkPrf x m' Q' X' h'))
        hRunJit xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hGates : (foldFnEnv ro Ψ Γs
      (pre3 ++ [lk_sf_mode_v_run_jit, lk_sf_mode_v_exec, lk_sf_mode_v_cb_gates])).Has
      "lk_sf_mode_v_cb_gates"
      (lkSfModeVCbGatesSpec lkSfCheckExprStd3RoSpec lkSfVerifyEnvPinnedRealSpec
        (lkSfModeVExecSpec S_cp (lkSfModeVRunJitSpec Ψ (lkDecObjSpec lkDecodeModel)
          lkDecMkResOkSpec lkDecMkProdSpec))) := by
    have hEq : pre3 ++ [lk_sf_mode_v_run_jit, lk_sf_mode_v_exec, lk_sf_mode_v_cb_gates] =
        (pre3 ++ [lk_sf_mode_v_run_jit, lk_sf_mode_v_exec]) ++ lk_sf_mode_v_cb_gates :: [] := rfl
    rw [hEq]
    exact foldFnEnv_has_of_wpRoInd_split hxb (by decide)
      (fun xs m Q hs => lk_sf_mode_v_cb_gates_wp ro _ Ψ lkSfCheckExprStd3RoSpec_mono
        lkSfVerifyEnvPinnedRealSpec_mono
        (lkSfModeVExecSpec_mono hCpM (lkSfModeVRunJitSpec_mono hPsiM rl_decObjSpec_mono
          lkDecMkResOkSpec_mono lkDecMkProdSpec_mono))
        (hLiftPre _ hStd3S (by decide)) (hLiftPre _ hPinS (by decide)) hExec xs m Q _ hs)
      (fun _ _ _ _ _ h => h)
  have hMvEq : lkSfModeVSrc_fns =
      (pre3 ++ [lk_sf_mode_v_run_jit, lk_sf_mode_v_exec, lk_sf_mode_v_cb_gates]) ++
        lk_sf_mode_v_cb :: [] := rfl
  unfold sfCanonΓplain; rw [hMvEq]
  exact foldFnEnv_has_of_wpRoInd_split hxb (by decide)
    (fun xs m Q hs => lk_sf_mode_v_cb_wp ro _ Ψ lkRoRecognizeWpTriggerRootedSpec_mono
      (lkSfModeVCbGatesSpec_mono lkSfCheckExprStd3RoSpec_mono lkSfVerifyEnvPinnedRealSpec_mono
        (lkSfModeVExecSpec_mono hCpM (lkSfModeVRunJitSpec_mono hPsiM rl_decObjSpec_mono
          lkDecMkResOkSpec_mono lkDecMkProdSpec_mono)))
      (hLiftPre _ hRecogS (by decide)) hGates xs m Q _ hs)
    (fun _ _ _ _ _ h => h)

end

#assert_std3 sfCanonΓL1_has_nat_from_u64_reach
#assert_std3 sfCanonΓL1_has_lit_hash
#assert_std3 sfCanonΓL1_has_lit_mk_nat_reach
#assert_std3 sfCanonΓL1_has_expr_mk_lit_reach
#assert_std3 sfCanonΓL1_has_expr_mk_app_reach_pg
#assert_std3 sfCanonΓ1b_has_mk_nat_lit_reach
#assert_std3 sfCanonΓL1_has_sf_list_nil
#assert_std3 sfCanonΓL1_has_env_find_clean_cinfo
#assert_std3 sfCanonΓL1_has_sc_fast_app_lit_eq_ro
#assert_std3 sfCanonΓL1_has_env_const_proof_fastpath_roSafe
#assert_std3 sfL2_has_tc_init
#assert_std3 sfCanonΓSyncPlain_has_sync_ctx_env_ext
#assert_std3 sfFinalMvCheckProofPreEnv_has_mk_expected_cs_type
#assert_std3 sfFinalNbCheckProofPreEnv_has_nb_mk_expected_type
#assert_std3 sfFinalMvCheckProofSpec_total_safe_plugged
#assert_std3 sfFinalNbCheckProofSpec_total_safe_plugged
#assert_std3 sfCanonΓplain_has_mode_v_cb_rooted

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeLifts
