/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeState
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Option-B `SimpleInductV2` Sync/TC-Alloc & Core Helpers (`12/32` Functions)
(`SingleFile/UnivV2SimpleIndSafeBase`)

100% architecture-free (`0` ISA imports `#eval` guard, `XPost := False`, `<= std3`, `100%` direct
`#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
`structure`/`inductive`/`class`/`abbrev .*Hyp`**) memory-safety verification for:
1. All `4` `lkSfV2SyncSrc_fns`: `lk_sf_v2_tc_err_to_ad_err`, `lk_sf_v2_sync_ctx_env`,
   `lk_sf_v2_alloc_tc`, `lk_sf_v2_free_tc`;
2. First `8` `lkSfV2IndHelperSrc_fns`: `lk_v2_ind_name_in_list`, `lk_v2_ind_check_dup_lparams`,
   `lk_v2_ind_check_no_mvar_fvar`, `lk_v2_ind_dec_arr`, `lk_v2_ind_mk_short_str`,
   `lk_v2_ind_mk_short_name`, `lk_v2_ind_mk_app_n`, `lk_v2_ind_has_occ`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeBase

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsLeanObj2
open Runtime.ProofsLeanObjDec Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsData Core.ProofsTwoZone
open Core.ProofsCoreAlgName Core.ProofsReplaceUpdaters
open Env.Decl Env.Spec Env.ProofsDecl Env.ProofsEnv
open TypeChecker.LocalCtx TypeChecker.LocalCtxProofs TypeChecker.EngineProofs
open TypeChecker.EngineWpState TypeChecker.EngineWpFullCic
open Kernel SimpleInductV2 Wp FullWpCanon FullWpEmbed FullWpBadHdr FullWpL1Env FullWpL1Env2
open FullWpL1Dec FullWpL1Check FullWpL2Api FullWpL2Plain FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase
open UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec
open UnivV2SimpleIndSafeState
open UnivTcCicRuntimeWpBase (LkExprEmptyMData)
open UnivTcCicEnvWpBase (liveCtor_sep liveNameIn_to_lkNameMemAt lkNameMemAt_det_of_wf)
open UnivTcCicEnvWpCtors (lkNameMkStrExtSpec lkExprMkAppExtSpec)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkTwoZoneExt_unpack_mh lkDecExtCoreSpec
  lkTwoZoneExt_malloc_buf lkTwoZoneExt_free_buf)
open UnivTcInferCoreWpRc (LkHeapNoDanglingH)
open UnivTcWhnfDeepWpBase (LkLiveObjAtH rcAdd1 rcSupp)
open UnivTcTotalTermBase (LiveLctxChainMemSafe lkExprSize lkExprSize_pos)
open UnivAlgExprWpBase (rcAddList)
open UnivAlgNatRecWpBase (LkHeapMpzBoundLe LkAlgHeapInvLe)
open UnivMpzBoundLeBase (LkHeapMpzBoundWfOnReach LkHeapStrictSub lkHeapReachPart
  heapReach_mono_le_sub)
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2SimpleIndSafeBase leaked arch imports: {arch.toList}"

public section

/-! ## 1. All `4` `lkSfV2SyncSrc_fns` + Read-Only List/Expr Helpers (`7/32`) -/

/-- Exact WP of `lk_sf_v2_tc_err_to_ad_err(tc_err)`: matches `lkSfTcErrToAdErrSpec` verbatim. -/
theorem lk_sf_v2_tc_err_to_ad_err_wp (Γ : Env) :
    ∀ xs m Q X, lkSfTcErrToAdErrSpec xs m Q X →
      Func.wp Γ lk_sf_v2_tc_err_to_ad_err.body xs m Q X := by
  dsimp [lk_sf_v2_tc_err_to_ad_err]; rintro ⟨e, ⟨⟩⟩ m Q X hQ
  unfold Func.wp lk_sf_v2_tc_err_to_ad_err_body; dsimp only [lkSfTcErrToAdErrSpec] at hQ
  by_cases h13 : e.ule 13#32 = true
  · have hEq : lkSfTcErrToAdErr e = e := by unfold lkSfTcErrToAdErr; rw [ite_eq_left h13]
    rw [hEq] at hQ; sym => fsteps
  · have h13f : e.ule 13#32 = false := Bool.eq_false_iff.mpr h13
    by_cases h14 : e = 14#32
    · subst h14; have hEq : lkSfTcErrToAdErr 14#32 = 16#32 := by decide
      rw [hEq] at hQ; sym => fsteps
    · by_cases h15 : e = 15#32
      · subst h15; have hEq : lkSfTcErrToAdErr 15#32 = 15#32 := by decide
        rw [hEq] at hQ; sym => fsteps
      · by_cases h16 : e = 16#32
        · subst h16; have hEq : lkSfTcErrToAdErr 16#32 = 13#32 := by decide
          rw [hEq] at hQ; sym => fsteps
        · by_cases h17 : e = 17#32
          · subst h17; have hEq : lkSfTcErrToAdErr 17#32 = 14#32 := by decide
            rw [hEq] at hQ; sym => fsteps
          · have hEq : lkSfTcErrToAdErr e = 13#32 := by
              unfold lkSfTcErrToAdErr
              rw [ite_eq_right h13, ite_eq_right h14, ite_eq_right h15,
                  ite_eq_right h16, ite_eq_right h17]
            rw [hEq] at hQ; sym => fsteps

/-- Exact WP of `lk_sf_v2_sync_ctx_env(st, env)`: identical to `lkSfSyncCtxEnvSpec`. -/
theorem lk_sf_v2_sync_ctx_env_wp (Γ : Env) {S_clr : Spec [i64] []}
    (hClrM : SpecMono S_clr) (hClr : Γ.Has "lk_tc_state_clear_caches" S_clr) :
    ∀ xs m Q X, lkSfSyncCtxEnvSpec S_clr xs m Q X →
      Func.wp Γ lk_sf_v2_sync_ctx_env.body xs m Q X := by
  dsimp [lk_sf_v2_sync_ctx_env]; rintro ⟨st, env, ⟨⟩⟩ m Q X ⟨ce, cv, ev, R0, hm0, hbr⟩
  unfold Func.wp lk_sf_v2_sync_ctx_env_body; dsimp only at hbr
  by_cases he0 : env = 0#64
  · subst he0; simp only [↓reduceIte, lkSfMixEnvVer] at hm0 hbr
    by_cases hne : ce ≠ 0#64
    · rw [ite_eq_left hne] at hbr; sym => fsteps; ftactic =>
        refine wp_call_m hClr hClrM hbr fun () m1 ⟨e1, v1, R1, hm1, hk⟩ => ?_
        sym => fsteps; ftactic => framecalc
    · rw [ite_eq_right hne] at hbr
      have hce0 : ce = 0#64 := Classical.not_not.mp hne; subst hce0
      by_cases hv : cv ≠ 0#64
      · rw [ite_eq_left hv] at hbr; sym => fsteps; ftactic =>
          refine wp_call_m hClr hClrM hbr fun () m1 ⟨v1, R1, hm1, hk⟩ => ?_
          sym => fsteps; ftactic => framecalc
      · rw [ite_eq_right hv] at hbr
        have hcv0 : cv = 0#64 := Classical.not_not.mp hv; subst hcv0; sym => fsteps
  · simp only [he0, ↓reduceIte, lkSfMixEnvVer] at hm0 hbr
    by_cases hne : ce ≠ env
    · rw [ite_eq_left hne] at hbr; sym => fsteps; ftactic =>
        refine wp_call_m hClr hClrM hbr fun () m1 ⟨e1, v1, R1, hm1, hk⟩ => ?_
        sym => fsteps; ftactic => framecalc
    · rw [ite_eq_right hne] at hbr
      have hceq : ce = env := Classical.not_not.mp hne; subst ce
      by_cases hv : cv ≠ ev ^^^ env * 0x9E3779B97F4A7C15#64
      · rw [ite_eq_left hv] at hbr; sym => fsteps; ftactic =>
          refine wp_call_m hClr hClrM hbr fun () m1 ⟨v1, R1, hm1, hk⟩ => ?_
          sym => fsteps; ftactic => framecalc
      · rw [ite_eq_right hv] at hbr
        have hveq : cv = ev ^^^ env * 0x9E3779B97F4A7C15#64 := Classical.not_not.mp hv
        subst hveq; sym => fsteps

/-- Exact WP specification of `lk_sf_v2_alloc_tc(ctx, env, lctx, safety)`: syncs env, allocates
`120` B `LkTypeChecker`, clamps `max_rd ≤ 64` & `fuel ≤ 128`, calls `lk_tc_init`, and when
`lctx ≠ 0` increments `lctx->head` and copies `(head, num_indices, pool)` into `tc->lctx`. -/
@[expose] def lkSfV2AllocTcSpec (S_sync : Spec [i64, i64] []) (S_mal : Spec [i64, i64] [i64])
    (S_init : Spec [i64, i64, i32, i64, i64, i64] []) (S_inc : Spec [i64] []) :
    Spec [i64, i64, i64, i32] [i64] :=
  fun (ctx, env, lctx, safety, ()) m Q _ =>
    if ctx = 0#64 then Q (0#64, ()) m
    else
      ∃ (st : BitVec 64) (R0 : Mem 64 → Prop),
        (cell64 ctx st ⋆ R0) m ∧
        if st = 0#64 then Q (0#64, ()) m
        else
          S_sync (st, env, ()) m (fun () m1 =>
            ∃ (rt : BitVec 64) (R1 : Mem 64 → Prop),
              (cell64 st rt ⋆ R1) m1 ∧
              S_mal (rt, 120#64, ()) m1 (fun (raw, ()) m2 =>
                if raw = 0#64 then Q (0#64, ()) m2
                else
                  ∃ (hooks mrd fuel : BitVec 64) (R2 : Mem 64 → Prop),
                    (cell64 (ctx + 8#64) hooks ⋆ cell64 (ctx + 16#64) mrd ⋆
                     cell64 (ctx + 24#64) fuel ⋆ R2) m2 ∧
                    S_init (raw, st, safety, v2ClampMaxRd mrd, v2ClampFuel fuel, hooks, ()) m2
                      (fun () m3 =>
                        if lctx = 0#64 then Q (raw, ()) m3
                        else
                          ∃ (lh ln lp oh on op : BitVec 64) (R3 : Mem 64 → Prop),
                            (sfLocalCtxMem lctx lh ln lp ⋆
                             sfLocalCtxMem (raw + 8#64) oh on op ⋆ R3) m3 ∧
                            S_inc (lh, ()) m3 (fun () m4 =>
                              ∃ (lh' ln' lp' oh' on' op' : BitVec 64) (R4 : Mem 64 → Prop),
                                (sfLocalCtxMem lctx lh' ln' lp' ⋆
                                 sfLocalCtxMem (raw + 8#64) oh' on' op' ⋆ R4) m4 ∧
                                ∀ m5,
                                  (sfLocalCtxMem lctx lh' ln' lp' ⋆
                                   sfLocalCtxMem (raw + 8#64) lh' ln' lp' ⋆ R4) m5 →
                                  Q (raw, ()) m5)
                              (fun _ _ _ _ => False))
                      (fun _ _ _ _ => False))
                (fun _ _ _ _ => False))
            (fun _ _ _ _ => False)

theorem lk_sf_v2_alloc_tc_wp (Γ : Env)
    {S_sync : Spec [i64, i64] []} {S_mal : Spec [i64, i64] [i64]}
    {S_init : Spec [i64, i64, i32, i64, i64, i64] []} {S_inc : Spec [i64] []}
    (hSyncM : SpecMono S_sync) (hMalM : SpecMono S_mal)
    (hInitM : SpecMono S_init) (hIncM : SpecMono S_inc)
    (hSync : Γ.Has "lk_sf_v2_sync_ctx_env" S_sync)
    (hMal : Γ.Has "c0_mheap_malloc" S_mal)
    (hInit : Γ.Has "lk_tc_init" S_init)
    (hInc : Γ.Has "lk_inc" S_inc) :
    ∀ xs m Q X, lkSfV2AllocTcSpec S_sync S_mal S_init S_inc xs m Q X →
      Func.wp Γ lk_sf_v2_alloc_tc.body xs m Q X := by
  dsimp [lk_sf_v2_alloc_tc]; rintro ⟨ctx, env, lctx, safety, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_sf_v2_alloc_tc_body; dsimp only [lkSfV2AllocTcSpec] at hspec
  by_cases hctx0 : ctx = 0#64
  · subst hctx0; rw [ite_eq_left rfl] at hspec; sym => fsteps
  · rw [ite_eq_right hctx0] at hspec; rcases hspec with ⟨st, R0, hm0, hbr0⟩
    by_cases hst0 : st = 0#64
    · subst hst0; rw [ite_eq_left rfl] at hbr0; sym => fsteps
    · rw [ite_eq_right hst0] at hbr0
      sym => fsteps_nogrp; ftactic =>
        refine wp_call_m hSync hSyncM hbr0 fun () m1 ⟨rt, R1, hm1, hmal⟩ => ?_
        sym => fsteps_nogrp; ftactic =>
          refine wp_call_m hMal hMalM hmal fun ⟨raw, ⟨⟩⟩ m2 hbr2 => ?_
          by_cases hraw0 : raw = 0#64
          · subst hraw0; rw [ite_eq_left rfl] at hbr2; sym => fsteps
          · rw [ite_eq_right hraw0] at hbr2
            rcases hbr2 with ⟨hooks, mrd, fuel, R2, hm2, hinit⟩
            have hPostInit : ∀ (maxRd0 fuel0 : BitVec 64) (m2' : Mem 64),
                maxRd0 = v2ClampMaxRd mrd → fuel0 = v2ClampFuel fuel → m2' = m2 →
                S_init (raw, st, safety, maxRd0, fuel0, hooks, ()) m2'
                  (fun () m3 =>
                    if lctx = 0#64 then Q (raw, ()) m3
                    else
                      ∃ (lh ln lp oh on op : BitVec 64) (R3 : Mem 64 → Prop),
                        (sfLocalCtxMem lctx lh ln lp ⋆
                         sfLocalCtxMem (raw + 8#64) oh on op ⋆ R3) m3 ∧
                        S_inc (lh, ()) m3 (fun () m4 =>
                          ∃ (lh' ln' lp' oh' on' op' : BitVec 64) (R4 : Mem 64 → Prop),
                            (sfLocalCtxMem lctx lh' ln' lp' ⋆
                             sfLocalCtxMem (raw + 8#64) oh' on' op' ⋆ R4) m4 ∧
                            ∀ m5,
                              (sfLocalCtxMem lctx lh' ln' lp' ⋆
                               sfLocalCtxMem (raw + 8#64) lh' ln' lp' ⋆ R4) m5 →
                              Q (raw, ()) m5)
                          (fun _ _ _ _ => False))
                  (fun _ _ _ _ => False) := by
              rintro _ _ _ rfl rfl rfl; exact hinit
            -- Join 1 (`max_rd` clamp) & Join 2 (`fuel` clamp):
            sym => fsteps_nogrp; ftactic =>
              refine wp_join_state1 (α := BitVec 64) (t := i64) id
                (fun v m' => v = v2ClampMaxRd mrd ∧ m' = m2) ?_ ?_
              · rintro _J1 maxRd0 m' ⟨hM, hm2eq⟩; dsimp only [Blocks.get]; subst hm2eq
                sym => fsteps_nogrp; ftactic =>
                  refine wp_join_state1 (α := BitVec 64) (t := i64) id
                    (fun v m'' => v = v2ClampFuel fuel ∧ m'' = m') ?_ ?_
                  · rintro _J2 fuel0 m'' ⟨hF, hm2eq2⟩; dsimp only [Blocks.get]; subst hm2eq2
                    sym => fsteps_nogrp; ftactic =>
                      refine wp_call_m hInit hInitM (hPostInit maxRd0 fuel0 m'' hM hF rfl)
                        fun () m3 hbr3 => ?_
                      sym => fsteps_nogrp; ftactic =>
                        rintro ⟨_Jret, ⟨⟩⟩ ⟨hJret, _⟩; dsimp only [Blocks.get] at hJret
                        by_cases hlc0 : lctx = 0#64
                        · subst hlc0; rw [ite_eq_left rfl] at hbr3; sym => fsteps
                        · rw [ite_eq_right hlc0] at hbr3
                          rcases hbr3 with ⟨lh, ln, lp, oh, on, op, R3, hm3, hinc⟩
                          unfold sfLocalCtxMem at hm3
                          sym => fsteps_nogrp; ftactic =>
                            refine wp_call_m hInc hIncM hinc
                              fun () m4 ⟨lh', ln', lp', oh', on', op', R4, hm4, hk⟩ => ?_
                            unfold sfLocalCtxMem at hm4
                            sym => fsteps; ftactic =>
                              unfold sfLocalCtxMem; framecalc
                  · intro _J2 hJ2
                    by_cases hfl0 : fuel = 0#64
                    · subst hfl0; sym => fsteps; ftactic =>
                        exact ⟨by unfold v2ClampFuel; simp, rfl⟩
                    · by_cases hgtF : 128 < fuel.toNat
                      · have hultF : (128#64 : BitVec 64).ult fuel = true := by
                          simpa [BitVec.ult] using hgtF
                        sym => fsteps; ftactic =>
                          exact ⟨by unfold v2ClampFuel; simp [hgtF], rfl⟩
                      · have hultF : (128#64 : BitVec 64).ult fuel = false :=
                          Bool.eq_false_iff.mpr (by simpa [BitVec.ult] using hgtF)
                        sym => fsteps; ftactic =>
                          exact ⟨by unfold v2ClampFuel; simp [hfl0, hgtF], rfl⟩
              · intro _J1 hJ1
                by_cases hmrd0 : mrd = 0#64
                · subst hmrd0; sym => fsteps; ftactic =>
                    exact ⟨by unfold v2ClampMaxRd; simp, rfl⟩
                · by_cases hgtM : 64 < mrd.toNat
                  · have hultM : (64#64 : BitVec 64).ult mrd = true := by
                      simpa [BitVec.ult] using hgtM
                    sym => fsteps; ftactic =>
                      exact ⟨by unfold v2ClampMaxRd; simp [hgtM], rfl⟩
                  · have hultM : (64#64 : BitVec 64).ult mrd = false :=
                      Bool.eq_false_iff.mpr (by simpa [BitVec.ult] using hgtM)
                    sym => fsteps; ftactic =>
                      exact ⟨by unfold v2ClampMaxRd; simp [hmrd0, hgtM], rfl⟩

/-- Exact WP of `lk_sf_v2_free_tc(tc)`: identical to `lkSfFreeTcSpec`. -/
theorem lk_sf_v2_free_tc_wp (Γ : Env) {S_dest : Spec [i64] []} {S_free : Spec [i64, i64] []}
    (hDestM : SpecMono S_dest) (hFreeM : SpecMono S_free)
    (hDest : Γ.Has "lk_tc_destroy" S_dest) (hFree : Γ.Has "c0_mheap_free" S_free) :
    ∀ xs m Q X, lkSfFreeTcSpec S_dest S_free xs m Q X →
      Func.wp Γ lk_sf_v2_free_tc.body xs m Q X := by
  dsimp [lk_sf_v2_free_tc]; rintro ⟨tc, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_sf_v2_free_tc_body; dsimp only [lkSfFreeTcSpec] at hspec
  by_cases htc0 : tc = 0#64
  · subst htc0; rw [ite_eq_left rfl] at hspec; sym => fsteps
  · rw [ite_eq_right htc0] at hspec; rcases hspec with ⟨st, rt, R, hm, hdest⟩
    sym => fsteps_nogrp; ftactic =>
      refine wp_call_m hDest hDestM hdest fun () m1 hfree => ?_
      sym => fsteps_nogrp; ftactic =>
        refine wp_call_m hFree hFreeM hfree fun () m2 hq => ?_
        sym => fsteps

private theorem v2_ctor_get2 {rt cur a b : BitVec 64} {H : LkHeapMap} {m : Mem 64} {tag : Nat}
    {sc : List UInt8} (hinv : LkLiveHeapInv rt H m)
    (hc : LkTwoZoneCtor H LkPersistMap.empty cur tag [a, b] sc) :
    (∀ Q X, Q (a, ()) m → lkCtorGetSpec (cur, 0#32, ()) m Q X) ∧
    (∀ Q X, Q (b, ()) m → lkCtorGetSpec (cur, 1#32, ()) m Q X) := by
  obtain ⟨hdr, F, _, _, _, hm⟩ := liveCtor_sep hinv hc
  rw [array64_cons, array64_cons, array64_nil,
    show cur + 8#64 + 8 = cur + 16#64 by rw [BitVec.add_assoc]; rfl] at hm
  refine ⟨fun Q X hQ => ?_, fun Q X hQ => ?_⟩
  · dsimp only [lkCtorGetSpec]
    have ha0 : cur + 8#64 + BitVec.setWidth 64 0#32 <<< 3 = cur + 8#64 := by bv_omega
    exact ⟨a, _, by rw [ha0]; fperm hm, hQ⟩
  · dsimp only [lkCtorGetSpec]
    have ha1 : cur + 8#64 + BitVec.setWidth 64 1#32 <<< 3 = cur + 16#64 := by bv_omega
    exact ⟨b, _, by rw [ha1]; fperm hm, hQ⟩

private theorem v2_liveHeapInv_wf {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) : LkHeapWf H := by
  rcases hinv with ⟨F0, hsep⟩
  obtain ⟨m1, m2, _, _, ⟨_, _, _, _, _, _, hwf, _⟩, _⟩ := sep_iff.mp hsep
  exact fun p o hp => ⟨(hwf p o hp).1, (hwf p o hp).2.1⟩

/-- Exact WP spec of `lk_v2_ind_name_in_list(pool, xs, target)`: pure read-only search in a
`LiveLpsIn H xs lps` name list returning `1#32` iff `targetNm ∈ lps`. -/
@[expose] def lkV2IndNameInListSpec : Spec [i64, i64, i64] [i32] :=
  fun (_pool, xs, target, ()) m Q _ =>
    ∃ (H : LkHeapMap) (rt : BitVec 64) (lps : List LkName) (targetNm : LkName),
      LkLiveHeapInv rt H m ∧ LkNatPairCompat (LiveNatIn H) m ∧
      LiveLpsIn H xs lps ∧ LiveNameIn H target targetNm ∧
      Q (if targetNm ∈ lps then 1#32 else 0#32, ()) m

theorem lkV2IndNameInListSpec_mono : SpecMono lkV2IndNameInListSpec := by
  rintro ⟨pl, xs, tg, ⟨⟩⟩ m Q1 Q2 _ _ ⟨H, rt, lps, tgN, hinv, hpc, hlps, htg, hQ⟩ hi
  exact ⟨H, rt, lps, tgN, hinv, hpc, hlps, htg, hi _ _ hQ⟩

theorem lk_v2_ind_name_in_list_wp (Γ : Env)
    (hScal : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hNEq : Γ.Has "lk_name_eq" Core.ProofsCoreAlgName.lkNameEqSpec) :
    ∀ xs m Q X, lkV2IndNameInListSpec xs m Q X → Func.wp Γ lk_v2_ind_name_in_list.body xs m Q
      X := by
  dsimp [lk_v2_ind_name_in_list]; rintro ⟨pool, xs0, target, ⟨⟩⟩ m Q X
    ⟨H, rt, lps0, tgN, hinv, hPair, hlps0, htg, hQ⟩
  unfold Func.wp lk_v2_ind_name_in_list_body
  have hDet := lkNameMemAt_det_of_wf (m := m) (v2_liveHeapInv_wf hinv)
  have hTgAt := liveNameIn_to_lkNameMemAt hinv htg
  refine wp_while_record (ts := [i64]) (α := BitVec 64 × List LkName)
    (fun s => (s.1, ())) (fun s => s.2.length)
    (fun s => LiveLpsIn H s.1 s.2 ∧ (tgN ∈ s.2 ↔ tgN ∈ lps0)) (fun _ => Eq m) emp
    (fun _L hL => hL (xs0, lps0) m ⟨hlps0, Iff.rfl⟩ (by rw [sep_emp]))
    fun _L ⟨cur, lps⟩ m1 ⟨hlps, hiff⟩ hm1 ih => ?_
  rw [sep_emp] at hm1; subst hm1; dsimp only [Blocks.get]
  apply wp_call_of_spec; apply hScal; dsimp only [vals, Arg.val, lkIsScalarSpec]
  cases lps with
  | nil =>
    have hcur1 : cur = 1#64 := hlps
    subst hcur1
    have hsc : isTaggedScalar 1#64 = true := by decide
    have hNot : ¬ tgN ∈ lps0 := fun h => nomatch (hiff.mpr h)
    rw [ite_eq_right hNot] at hQ
    rw [hsc]; simp only [↓reduceIte]
    sym => fsteps
  | cons hd tl =>
    rcases hlps with ⟨hdp, tlp, hc, hhd, htl⟩
    have hns : isTaggedScalar cur = false := hc.2.1
    rw [hns]; simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hhdGet, htlGet⟩ := v2_ctor_get2 hinv hc
    have hHdAt := liveNameIn_to_lkNameMemAt hinv hhd
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine hhdGet _ _ ?_
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hNEq
        dsimp only [vals, Arg.val, Core.ProofsCoreAlgName.lkNameEqSpec]
        refine ⟨LiveNatIn H, hd, tgN, hPair, hDet, hHdAt, hTgAt, ?_⟩
        by_cases heq : hd = tgN
        · subst heq
          have hmem : hd ∈ lps0 := hiff.mp List.mem_cons_self
          rw [ite_eq_left hmem] at hQ
          simp only [beq_self_eq_true, ↓reduceIte]
          sym => fsteps
        · have hbeq : (hd == tgN) = false := beq_false_of_ne heq
          rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
            refine htlGet _ _ ?_
            sym => fsteps; ftactic =>
              exact ih (tlp, tl) m (by simp) ⟨htl, by
                constructor
                · intro h; exact hiff.mp (List.mem_cons_of_mem _ h)
                · intro h; rcases List.mem_cons.mp (hiff.mpr h) with rfl | h'
                  · exact absurd rfl heq
                  · exact h'⟩ (by rw [sep_emp])

/-- Exact WP spec of `lk_v2_ind_check_dup_lparams(pool, lparams)`: pure read-only check returning
`0#32` (`LK_V2_AD_OK`) iff `lps.Nodup`, else `4#32` (`LK_V2_AD_DUP_UNIV`). -/
@[expose] def lkV2IndCheckDupLparamsSpec : Spec [i64, i64] [i32] :=
  fun (_pool, lparams, ()) m Q _ =>
    ∃ (H : LkHeapMap) (rt : BitVec 64) (lps : List LkName),
      LkLiveHeapInv rt H m ∧ LkNatPairCompat (LiveNatIn H) m ∧ LiveLpsIn H lparams lps ∧
      Q (if lps.Nodup then 0#32 else 4#32, ()) m

theorem lkV2IndCheckDupLparamsSpec_mono : SpecMono lkV2IndCheckDupLparamsSpec := by
  rintro ⟨pl, lp, ⟨⟩⟩ m Q1 Q2 _ _ ⟨H, rt, lps, hinv, hpc, hlps, hQ⟩ hi
  exact ⟨H, rt, lps, hinv, hpc, hlps, hi _ _ hQ⟩

theorem lk_v2_ind_check_dup_lparams_wp (Γ : Env)
    (hScal : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hIn : Γ.Has "lk_v2_ind_name_in_list" lkV2IndNameInListSpec) :
    ∀ xs m Q X, lkV2IndCheckDupLparamsSpec xs m Q X →
      Func.wp Γ lk_v2_ind_check_dup_lparams.body xs m Q X := by
  dsimp [lk_v2_ind_check_dup_lparams]; rintro ⟨pool, lp0, ⟨⟩⟩ m Q X
    ⟨H, rt, lps0, hinv, hPair, hlps0, hQ⟩
  unfold Func.wp lk_v2_ind_check_dup_lparams_body
  refine wp_while_record (ts := [i64]) (α := BitVec 64 × List LkName)
    (fun s => (s.1, ())) (fun s => s.2.length)
    (fun s => LiveLpsIn H s.1 s.2 ∧ (s.2.Nodup ↔ lps0.Nodup)) (fun _ => Eq m) emp
    (fun _L hL => hL (lp0, lps0) m ⟨hlps0, Iff.rfl⟩ (by rw [sep_emp]))
    fun _L ⟨cur, lps⟩ m1 ⟨hlps, hiff⟩ hm1 ih => ?_
  rw [sep_emp] at hm1; subst hm1; dsimp only [Blocks.get]
  apply wp_call_of_spec; apply hScal; dsimp only [vals, Arg.val, lkIsScalarSpec]
  cases lps with
  | nil =>
    have hcur1 : cur = 1#64 := hlps
    subst hcur1
    have hsc : isTaggedScalar 1#64 = true := by decide
    have hnd : lps0.Nodup := hiff.mp List.nodup_nil
    rw [ite_eq_left hnd] at hQ; rw [hsc]; simp only [↓reduceIte]; sym => fsteps
  | cons hd tl =>
    rcases hlps with ⟨hdp, tlp, hc, hhd, htl⟩
    have hns : isTaggedScalar cur = false := hc.2.1
    rw [hns]; simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hhdGet, htlGet⟩ := v2_ctor_get2 hinv hc
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine hhdGet _ _ ?_
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine htlGet _ _ ?_
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hIn; dsimp only [vals, Arg.val, lkV2IndNameInListSpec]
          refine ⟨H, rt, tl, hd, hinv, hPair, htl, hhd, ?_⟩
          by_cases hmem : hd ∈ tl
          · have hNotNd : ¬ lps0.Nodup := fun h => ((List.nodup_cons.mp (hiff.mpr h)).1) hmem
            rw [ite_eq_left hmem]; rw [ite_eq_right hNotNd] at hQ
            sym => fsteps
          · rw [ite_eq_right hmem]
            sym => fsteps; ftactic =>
              exact ih (tlp, tl) m (by simp) ⟨htl, by
                rw [← hiff, List.nodup_cons]; exact ⟨fun h => ⟨hmem, h⟩, fun h => h.2⟩⟩
                (by rw [sep_emp])

private theorem v2_bytes8_eq_cell64 (p : BitVec 64) (bs : List UInt8) (hlen : bs.length = 8) :
    ∃ w : BitVec 64, bytes p bs = cell64 p w := by
  refine ⟨BitVec.ofInt 64 (Int.ofBytes bs), ?_⟩
  funext m
  show bytes p bs m = bytes p (Int.toBytes 8 (BitVec.ofInt 64 (Int.ofBytes bs)).toInt) m
  rw [toBytes_ofInt_ofBytes 64 8 rfl hlen]

private theorem v2_liveExpr_ctor_data {rt e : BitVec 64} {H : LkHeapMap} {eE : LkExpr} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H e eE) :
    ∃ (tag : Nat) (objs : List (BitVec 64)) (sc : List UInt8),
      LkTwoZoneCtor H LkPersistMap.empty e tag objs sc ∧
      (∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
        (LeanObjHdr.bytesRep.atPtr e hdr ⋆
         cell64 (e + 8#64 + (hdr.other.setWidth 64 <<< 3)) eE.data ⋆ R) m) := by
  have mk : ∀ {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8},
      LkTwoZoneCtor H LkPersistMap.empty e tag objs sc →
      sc.take 8 = scalarToBytes i64 eE.data → sc.length < 2 ^ 64 →
      ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
        (LeanObjHdr.bytesRep.atPtr e hdr ⋆
         cell64 (e + 8#64 + (hdr.other.setWidth 64 <<< 3)) eE.data ⋆ R) m := by
    intro tag objs sc hc htake hscLt
    obtain ⟨hdr, R0, _, hoth, _, hm⟩ := liveCtor_sep hinv hc
    have hsb8 : (scalarToBytes i64 eE.data).length = 8 := by
      rw [scalarToBytes_length]; rfl
    have hscGe : 8 ≤ sc.length := by
      have h1 := congrArg List.length htake
      rw [List.length_take, hsb8] at h1; omega
    have hsplit : sc = scalarToBytes i64 eE.data ++ sc.drop 8 := by
      rw [← htake]; exact (List.take_append_drop 8 sc).symm
    have htotLe : (scalarToBytes i64 eE.data ++ sc.drop 8).length ≤ 2 ^ 64 := by
      rw [List.length_append, hsb8, List.length_drop]; omega
    rw [hsplit] at hm
    rw [bytes_append_split (e + BitVec.ofNat 64 (8 + objs.length * 8))
      (scalarToBytes i64 eE.data) (sc.drop 8) 8 hsb8 htotLe] at hm
    have hcell : bytes (e + BitVec.ofNat 64 (8 + objs.length * 8)) (scalarToBytes i64 eE.data) =
        cell64 (e + 8#64 + (hdr.other.setWidth 64 <<< 3)) eE.data := by
      have hoff : e + BitVec.ofNat 64 (8 + objs.length * 8) =
          e + 8#64 + (hdr.other.setWidth 64 <<< 3) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        have hlen256 : objs.length < 256 := hoth ▸ hdr.other.isLt
        rw [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
          Nat.shiftLeft_eq, hoth, show 2 ^ 3 = 8 from rfl,
          show (8#64 : BitVec 64).toNat = 8 from rfl,
          Nat.mod_eq_of_lt (by omega : objs.length < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : objs.length * 8 < 2 ^ 64)]
      rw [hoff]; rfl
    rw [hcell] at hm; exact ⟨hdr, _, by fperm hm⟩
  have htakeSelf : (scalarToBytes i64 eE.data).take 8 = scalarToBytes i64 eE.data := by
    have h8 : (scalarToBytes i64 eE.data).length = 8 := by rw [scalarToBytes_length]; rfl
    rw [← h8]; exact List.take_length
  have hlen8 : (scalarToBytes i64 eE.data).length < 2 ^ 64 := by
    rw [scalarToBytes_length]; decide
  have htakeApp : ∀ b : UInt8,
      (scalarToBytes i64 eE.data ++ [b]).take 8 = scalarToBytes i64 eE.data := fun b => by
    have h8 : (scalarToBytes i64 eE.data).length = 8 := by rw [scalarToBytes_length]; rfl
    rw [List.take_append_of_le_length (by omega), ← h8, List.take_length]
  have hlen9 : ∀ b : UInt8, (scalarToBytes i64 eE.data ++ [b]).length < 2 ^ 64 := fun b => by
    have h8 : (scalarToBytes i64 eE.data).length = 8 := by rw [scalarToBytes_length]; rfl
    rw [List.length_append, h8, List.length_singleton]; decide
  cases eE with
  | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
    rcases he with ⟨_, hc, _⟩; exact ⟨_, _, _, hc, mk hc htakeSelf hlen8⟩
  | const _ _ | app _ _ | mdata _ _ =>
    rcases he with ⟨_, _, hc, _⟩; exact ⟨_, _, _, hc, mk hc htakeSelf hlen8⟩
  | lam _ _ _ bi =>
    rcases he with ⟨_, _, _, hc, _⟩
    exact ⟨_, _, _, hc, mk hc (htakeApp (UInt8.ofBitVec bi.toU8)) (hlen9 _)⟩
  | forallE _ _ _ bi =>
    rcases he with ⟨_, _, _, hc, _⟩
    exact ⟨_, _, _, hc, mk hc (htakeApp (UInt8.ofBitVec bi.toU8)) (hlen9 _)⟩
  | proj _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩; exact ⟨_, _, _, hc, mk hc htakeSelf hlen8⟩
  | letE _ _ _ _ nd =>
    rcases he with ⟨_, _, _, _, hc, _⟩
    exact ⟨_, _, _, hc, mk hc (htakeApp (if nd then 1 else 0)) (hlen9 _)⟩

/-- Exact read-only WP spec of `lk_v2_ind_check_no_mvar_fvar(e)` on any `LiveExprIn H e eE`:
preserves memory identically and returns `0#32` (`LK_V2_AD_OK`) or `13#32` (`LK_V2_AD_OTHER`). -/
@[expose] def lkV2IndCheckNoMvarFvarSpec : Spec [i64] [i32] :=
  fun (e, ()) m Q _ =>
    ∃ (rt : BitVec 64) (H : LkHeapMap) (eE : LkExpr),
      LkLiveHeapInv rt H m ∧ LiveExprIn H e eE ∧
      ∀ rc : BitVec 32, (rc = 0#32 ∨ rc = 13#32) → Q (rc, ()) m

theorem lkV2IndCheckNoMvarFvarSpec_mono : SpecMono lkV2IndCheckNoMvarFvarSpec := by
  rintro ⟨e, ⟨⟩⟩ m Q1 Q2 _ _ ⟨rt, H, eE, hinv, he, hQ⟩ hi
  exact ⟨rt, H, eE, hinv, he, fun rc hrc => hi _ _ (hQ rc hrc)⟩

theorem lk_v2_ind_check_no_mvar_fvar_wp (Γ : Env)
    (hScal : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hMvar : Γ.Has "lk_expr_has_mvar" lkExprHasMVarSpec)
    (hFvar : Γ.Has "lk_expr_has_fvar" lkExprHasFVarSpec) :
    ∀ xs m Q X, lkV2IndCheckNoMvarFvarSpec xs m Q X →
      Func.wp Γ lk_v2_ind_check_no_mvar_fvar.body xs m Q X := by
  dsimp [lk_v2_ind_check_no_mvar_fvar]; rintro ⟨e, ⟨⟩⟩ m Q X ⟨rt, H, eE, hinv, he, hQ⟩
  unfold Func.wp lk_v2_ind_check_no_mvar_fvar_body
  obtain ⟨tag, objs, sc, hc, hdrD, RD, hmData⟩ := v2_liveExpr_ctor_data hinv he
  have he0 : e ≠ 0#64 := hc.1
  have hns : isTaggedScalar e = false := hc.2.1
  obtain ⟨w, hwEq⟩ := v2_bytes8_eq_cell64 e (LeanObjHdr.bytesRep.toBytes hdrD)
    (LeanObjHdr.bytesRep.toBytes_length hdrD)
  have hCellHdr :
      (cell64 e w ⋆ (cell64 (e + 8#64 + (hdrD.other.setWidth 64 <<< 3)) eE.data ⋆ RD)) m := by
    have : LeanObjHdr.bytesRep.atPtr e hdrD = cell64 e w := hwEq
    rw [← this]; fperm hmData
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hScal; dsimp only [vals, Arg.val, lkIsScalarSpec]
    rw [hns]; simp only [Bool.false_eq_true, ↓reduceIte]
    sym => fsteps; all_goals (ftactic => first
      | exact Or.inr rfl
      | (apply wp_call_of_spec; apply hMvar
         dsimp only [vals, Arg.val, lkExprHasMVarSpec, lkExprDataSpec]
         refine ⟨hdrD, eE.data, RD, hmData, ?_⟩
         by_cases hmv : (lkDataHasExprMVar eE.data || lkDataHasLevelMVar eE.data) = true
         · rw [hmv]; simp only [↓reduceIte]; sym => fsteps; ftactic => exact Or.inr rfl
         · rw [Bool.eq_false_iff.mpr hmv]; simp only [Bool.false_eq_true, ↓reduceIte]
           sym => fsteps_nogrp; ftactic =>
             apply wp_call_of_spec; apply hFvar
             dsimp only [vals, Arg.val, lkExprHasFVarSpec, lkExprDataSpec]
             refine ⟨hdrD, eE.data, RD, hmData, ?_⟩
             by_cases hfv : lkDataHasFVar eE.data = true
             · rw [hfv]; simp only [↓reduceIte]; sym => fsteps; ftactic => exact Or.inr rfl
             · rw [Bool.eq_false_iff.mpr hfv]; simp only [Bool.false_eq_true, ↓reduceIte]
               sym => fsteps; ftactic => exact Or.inl rfl))

/-! ## 2. `v2HeapInv` Helpers (`dec_arr`, `mk_short_{str,name}`, `mk_app_n`, `has_occ`, `12/32`) -/

/-- Split an element out of `array64 a xs` with a round-trip setter closure. -/
theorem array64_split_idx {a : BitVec 64} :
    ∀ {xs : List (BitVec 64)} {i : Nat} (hi : i < xs.length) (_hfit : xs.length * 8 < 2 ^ 64)
      {R : Mem 64 → Prop} {m : Mem 64},
      (array64 a xs ⋆ R) m →
      (cell64 (a + BitVec.ofNat 64 i * 8#64) (xs[i]'hi) ⋆
        (fun mRest => ∀ v m1, (cell64 (a + BitVec.ofNat 64 i * 8#64) v ⋆ Eq mRest) m1 →
          (array64 a (xs.set i v) ⋆ R) m1)) m
  | [], _, hi, _, _, _, _ => nomatch hi
  | x :: tl, 0, _, _, R, m, hm => by
    unfold array64 at hm
    obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp (by fperm hm :
      (cell64 a x ⋆ (array64 (a + 8#64) tl ⋆ R)) m)
    refine sep_iff.mpr ⟨m1, m2, hu, hd, by simpa using hm1, fun v m' h' => ?_⟩
    obtain ⟨ma, mb, hu', hd', hma, hmb⟩ := sep_iff.mp h'; subst hmb
    have h1 : (cell64 a v ⋆ (array64 (a + 8#64) tl ⋆ R)) m' :=
      sep_iff.mpr ⟨ma, m2, hu', hd', by simpa using hma, hm2⟩
    dsimp [List.set, array64]; fperm h1
  | x :: tl, j + 1, hi, hfit, R, m, hm => by
    have hj : j < tl.length := Nat.lt_of_succ_lt_succ hi
    have htlFit : tl.length * 8 < 2 ^ 64 := by simp at hfit; omega
    unfold array64 at hm
    have hstep := array64_split_idx (a := a + 8#64) (xs := tl) (i := j) hj htlFit
      (R := cell64 a x ⋆ R) (by fperm hm)
    have haddr : a + 8#64 + BitVec.ofNat 64 j * 8#64 = a + BitVec.ofNat 64 (j + 1) * 8#64 := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
        show (8#64 : BitVec 64).toNat = 8 from rfl,
        Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : j + 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : j * 8 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 8 + j * 8 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : (j + 1) * 8 < 2 ^ 64)]; omega
    rw [haddr] at hstep
    refine sep_mono_r (fun mRest hRest v m1 h1 => ?_) hstep
    have h2 := hRest v m1 h1
    dsimp [List.set, array64]; fperm h2

/-- Updating `array64 arr xs` in-place preserves `LkExtFramed ext (array64 arr _ ⋆ F)`. -/
theorem v2_extFramed_array64_len {ext : AllocMap} {arr : BitVec 64}
    {xs ys : List (BitVec 64)} {F : Mem 64 → Prop}
    (hlen : xs.length = ys.length) (hFr : LkExtFramed ext (array64 arr xs ⋆ F)) :
    LkExtFramed ext (array64 arr ys ⋆ F) := by
  intro q c hq m hm
  obtain ⟨mA, mF, hu, hd, hmA, hmF⟩ := sep_iff.mp hm
  have hMemU : ∀ (a b : Mem 64) (k : BitVec 64), k ∈ a.union b ↔ k ∈ a ∨ k ∈ b := by
    intro a b k; simp [ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
  have hDisj : ∀ (a a' b : Mem 64), a.inter b = ∅ → (∀ k, k ∈ a' ↔ k ∈ a) → a'.inter b = ∅ := by
    intro a a' b hab hdom
    simp only [ExtHashMap.eq_empty_iff_forall_not_mem, ExtHashMap.inter_eq,
      ExtHashMap.mem_inter_iff] at hab ⊢
    intro k ⟨hk1, hk2⟩; exact hab k ⟨(hdom k).mp hk1, hk2⟩
  obtain ⟨mX0, hmX0, hdom⟩ : ∃ mX0, array64 arr xs mX0 ∧ ∀ k, k ∈ mX0 ↔ k ∈ mA := by
    clear hFr hq hu hd hmF mF hm m
    induction xs generalizing arr ys mA with
    | nil =>
      cases ys with
      | nil => exact ⟨mA, hmA, fun _ => Iff.rfl⟩
      | cons _ _ => cases hlen
    | cons x xt ih =>
      cases ys with
      | nil => cases hlen
      | cons y yt =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        unfold array64 at hmA
        obtain ⟨m1, m2, hu1, hd1, hm1, hm2⟩ := sep_iff.mp hmA
        obtain ⟨m2', hm2', hdom2⟩ := ih (arr := arr + 8#64) (ys := yt) (mA := m2) hlen hm2
        have h1 : ∃ m1', cell64 arr x m1' ∧ ∀ k, k ∈ m1' ↔ k ∈ m1 := by
          refine ⟨(Int.toBytes 8 x.toInt).At arr, rfl, fun k => ?_⟩
          have hmy : m1 = (Int.toBytes 8 y.toInt).At arr := hm1.symm
          rw [hmy, ExtHashMap.mem_iff_isSome_getElem?, ExtHashMap.mem_iff_isSome_getElem?,
            get?_At _ _ _ (by rw [Int.toBytes_length]; decide),
            get?_At _ _ _ (by rw [Int.toBytes_length]; decide)]
          simp only [Option.isSome_iff_exists, List.getElem?_eq_some_iff, Int.toBytes_length]
          exact ⟨fun ⟨_, h, _⟩ => ⟨_, h, rfl⟩, fun ⟨_, h, _⟩ => ⟨_, h, rfl⟩⟩
        obtain ⟨m1', hm1', hdom1⟩ := h1
        have hd1' : m1'.inter m2 = ∅ := hDisj m1 m1' m2 hd1 hdom1
        have hd' : m1'.inter m2' = ∅ :=
          disjoint_symm (hDisj m2 m2' m1' (disjoint_symm hd1') hdom2)
        refine ⟨m1'.union m2', sep_iff.mpr ⟨m1', m2', rfl, hd', hm1', hm2'⟩, fun k => ?_⟩
        rw [← hu1, hMemU, hMemU, hdom1, hdom2]
  have hd' : mX0.inter mF = ∅ := hDisj mA mX0 mF hd hdom
  have hmX : (array64 arr xs ⋆ F) (mX0.union mF) := sep_iff.mpr ⟨mX0, mF, rfl, hd', hmX0, hmF⟩
  have hqX : q ∈ mX0.union mF := hFr q c hq (mX0.union mF) hmX
  rw [← hu, hMemU, ← hdom]; exact (hMemU mX0 mF q).mp hqX

/-- Exact WP spec of `lk_v2_ind_dec_arr(rt, arr, n)` over `LkTwoZoneExtInv` + `v2HeapInv` (`0`
leaks): zeroes and decrements `arr[0..n)`, releasing `v2BagOfArrPrefix n xs`! -/
@[expose] def lkV2IndDecArrSpec : Spec [i64, i64, i64] [] :=
  fun (rt, arr, n, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (xs : List (BitVec 64)) (F : Mem 64 → Prop),
      n.toNat ≤ xs.length ∧ xs.length * 8 < 2 ^ 64 ∧
      v2HeapInv H (bagAdd (v2BagOfArrPrefix n.toNat xs) R) ∧
      LkExtFramed ext (array64 arr xs ⋆ F) ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 arr xs ⋆ F) m ∧
      ∀ (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        (∀ p o', H' p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay) →
        v2HeapInv H' R →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
         array64 arr (List.replicate n.toNat 0#64 ++ xs.drop n.toNat) ⋆ F) m' →
        Q () m'

theorem lkV2IndDecArrSpec_mono : SpecMono lkV2IndDecArrSpec := by
  rintro ⟨rt, arr, n, ⟨⟩⟩ m Q1 Q2 _ _ ⟨H, ext, R, xs, F, hle, hfit, hinv, hFr, hm, hQ⟩ hi
  exact ⟨H, ext, R, xs, F, hle, hfit, hinv, hFr, hm,
    fun H' m' hle' hsub' hinv' hm' => hi _ _ (hQ H' m' hle' hsub' hinv' hm')⟩

private theorem v2BagOfArrPrefix_split {xs : List (BitVec 64)} :
    ∀ {i n : Nat} (hin : i < n) (hle : n ≤ xs.length),
      v2BagOfArrPrefix (n - i) (xs.drop i) =
        bagAdd (v2BagOfOptPtr (xs[i]'(by omega))) (v2BagOfArrPrefix (n - (i + 1)) (xs.drop (i + 1)))
  | i, n, hin, hle => by
    have hsub : n - i = (n - (i + 1)) + 1 := by omega
    have hdrop : xs.drop i = (xs[i]'(by omega)) :: xs.drop (i + 1) :=
      List.drop_eq_getElem_cons (by omega)
    rw [hsub, hdrop]; rfl

theorem lk_v2_ind_dec_arr_wp (Γ : Env) (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec) :
    ∀ xs m Q X, lkV2IndDecArrSpec xs m Q X → Func.wp Γ lk_v2_ind_dec_arr.body xs m Q X := by
  dsimp [lk_v2_ind_dec_arr]; rintro ⟨rt, arr, n, ⟨⟩⟩ m0 Q X
    ⟨H0, ext, R, xs0, F, hle, hfit, hinv0, hFr0, hm0, hQ⟩
  unfold Func.wp lk_v2_ind_dec_arr_body
  let inv : (BitVec 64 × LkHeapMap) → Mem 64 → Prop := fun ⟨i, HI⟩ mI =>
    i.toNat ≤ n.toNat ∧
    LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 HI ∧
    (∀ p o', HI p = some o' → ∃ o0, H0 p = some o0 ∧ o'.pay = o0.pay) ∧
    v2HeapInv HI (bagAdd (v2BagOfArrPrefix (n.toNat - i.toNat) (xs0.drop i.toNat)) R) ∧
    (LkTwoZoneExtInv rt HI LkPersistMap.empty ext ⋆
     array64 arr (List.replicate i.toNat 0#64 ++ xs0.drop i.toNat) ⋆ F) mI
  refine wp_while_record (ts := [i64]) (α := BitVec 64 × LkHeapMap)
    (fun s => (s.1, ())) (fun s => n.toNat - s.1.toNat)
    (fun _ => True) inv emp
    (fun _L hL => hL (0#64, H0) m0 trivial (by
      rw [sep_emp]; exact ⟨Nat.zero_le _, LkHeapLeOn.refl _ H0, fun _ o ho => ⟨o, ho, rfl⟩,
        by simpa using hinv0, by simpa using hm0⟩))
    fun _L ⟨i, HI⟩ mI _ hmI ih => ?_
  rw [sep_emp] at hmI; rcases hmI with ⟨hiLe, hleI, hsubI, hinvI, hmI⟩
  dsimp only [Blocks.get]
  by_cases hilt : i.toNat < n.toNat
  · have hult : i.ult n = true := by simpa [BitVec.ult] using hilt
    let xsI := List.replicate i.toNat 0#64 ++ xs0.drop i.toNat
    have hlenI : xsI.length = xs0.length := by simp [xsI]; omega
    have hiXs : i.toNat < xsI.length := by omega
    have hgetI : xsI[i.toNat]'hiXs = xs0[i.toNat]'(by omega) := by
      rw [List.getElem_append_right (by simp : (List.replicate i.toNat 0#64).length ≤ i.toNat)]
      simp [List.getElem_drop]
    have hsetI : xsI.set i.toNat 0#64 =
        List.replicate (i.toNat + 1) 0#64 ++ xs0.drop (i.toNat + 1) := by
      have h1 : xs0.drop i.toNat = (xs0[i.toNat]'(by omega)) :: xs0.drop (i.toNat + 1) :=
        List.drop_eq_getElem_cons (by omega)
      have hlenR : (List.replicate i.toNat 0#64).length = i.toNat := List.length_replicate
      dsimp only [xsI]; rw [h1, List.set_append]
      rw [ite_eq_right (by omega : ¬ i.toNat < (List.replicate i.toNat 0#64).length), hlenR,
        Nat.sub_self, List.set_cons_zero, List.replicate_succ', List.append_assoc,
        List.singleton_append]
    generalize hoDef : xs0[i.toNat]'(by omega) = o
    have hsp := array64_split_idx (a := arr) (xs := xsI) (i := i.toNat) hiXs (by omega)
      (R := LkTwoZoneExtInv rt HI LkPersistMap.empty ext ⋆ F) (by fperm hmI)
    rw [hgetI, hoDef, show BitVec.ofNat 64 i.toNat = i from by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]] at hsp
    obtain ⟨mCell, mRest, huR, hdR, hmCell, hRestFn⟩ := sep_iff.mp hsp
    have hmZero : (cell64 (arr + i * 8#64) o ⋆ Eq mRest) mI :=
      sep_iff.mpr ⟨mCell, mRest, huR, hdR, hmCell, rfl⟩
    have hbagSplit := v2BagOfArrPrefix_split hilt hle
    rw [hoDef] at hbagSplit
    have hiNextToNat : (i + 1#64).toNat = i.toNat + 1 := by
      have hnLt : n.toNat < 2 ^ 64 := n.isLt
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hltStep : n.toNat - (i + 1#64).toNat < n.toNat - i.toNat := by rw [hiNextToNat]; omega
    clear hmI hsp hmCell huR hdR
    by_cases ho0 : o = 0#64
    · subst ho0
      rw [hbagSplit, show v2BagOfOptPtr 0#64 = bagEmpty from rfl, bagAdd_empty_left] at hinvI
      sym => fsteps_nogrp; ftactic =>
        rename_i m1 hm1
        have hm1' := hRestFn 0#64 m1 (by framecalc using hm1)
        rw [hsetI] at hm1'
        sym => fsteps; ftactic =>
          exact ih (i + 1#64, HI) m1 hltStep trivial
            (by rw [sep_emp]; refine ⟨by rw [hiNextToNat]; omega, hleI, hsubI,
                by rw [hiNextToNat]; exact hinvI, by rw [hiNextToNat]; fperm hm1'⟩)
    · sym => fsteps; ftactic =>
        rename_i m1 hm1
        have hm1' := hRestFn 0#64 m1 (by framecalc using hm1)
        rw [hsetI] at hm1'
        let Rnext := bagAdd (v2BagOfArrPrefix (n.toNat - (i.toNat + 1)) (xs0.drop (i.toNat + 1))) R
        have hR1 : bagAdd (v2BagOfArrPrefix (n.toNat - i.toNat) (xs0.drop i.toNat)) R =
            rcAdd1 Rnext o := by
          rw [hbagSplit, show v2BagOfOptPtr o = bagSingle o by
            unfold v2BagOfOptPtr; rw [ite_eq_right ho0]]
          funext q; simp only [Rnext, bagAdd, bagSingle, rcAdd1]; split <;> omega
        rw [hR1] at hinvI
        have hFr1 : LkExtFramed ext
            (array64 arr (List.replicate (i.toNat + 1) 0#64 ++ xs0.drop (i.toNat + 1)) ⋆ F) :=
          v2_extFramed_array64_len (by simp; omega) hFr0
        apply wp_call_of_spec; apply hDec
        refine v2HeapInv_dec hFr1 hinvI (by fperm hm1') fun _ H2 m2 hle2 hsub2 hinv2 hm2 => ?_
        have hle02 : LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H2 :=
          lkHeapLeOn_reach_trans hleI (hle2.anti fun q hq =>
            heapReach_mono_roots (fun x hx => by
              unfold rcSupp at hx ⊢; dsimp only [Rnext, bagAdd]; omega) hq)
        have hsub02 : ∀ p o', H2 p = some o' → ∃ o0, H0 p = some o0 ∧ o'.pay = o0.pay := by
          intro p o' hp'; obtain ⟨o1, ho1, hp1⟩ := hsub2 p o' hp'
          obtain ⟨o0, ho0, hp0⟩ := hsubI p o1 ho1; exact ⟨o0, ho0, hp1.trans hp0⟩
        sym => fsteps; ftactic =>
          exact ih (i + 1#64, H2) m2 hltStep trivial
            (by rw [sep_emp]; refine ⟨by rw [hiNextToNat]; omega, hle02, hsub02,
                by rw [hiNextToNat]; exact hinv2, by rw [hiNextToNat]; fperm hm2⟩)
  · have hiEq : i.toNat = n.toNat := by omega
    have hult : i.ult n = false := Bool.eq_false_iff.mpr (by simpa [BitVec.ult] using hilt)
    rw [hiEq, Nat.sub_self] at hinvI
    have hbm : v2BagOfArrPrefix 0 (xs0.drop n.toNat) = bagEmpty := rfl
    rw [hbm, bagAdd_empty_left] at hinvI
    sym => fsteps; ftactic => exact hQ HI mI hleI hsubI hinvI (by rw [← hiEq]; exact hmI)

/-- Exact WP spec of `lk_v2_ind_mk_short_str(rt, w_le, len)` for `len ≤ 8` over `v2HeapInv` +
`LkTwoZoneExtInv`: allocates a fresh owned `LkString` carrying `v2ShortStrBytes w_le len.toNat`,
or returns `0#64` on OOM (`0` leaks!). -/
@[expose] def lkV2IndMkShortStrSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, w_le, len, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (F : Mem 64 → Prop),
      len.toNat ≤ 8 ∧ v2HeapInv H R ∧ (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      (∀ (m' : Mem 64), (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m' → Q (0#64, ()) m') ∧
      (∀ (s : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        s ≠ 0#64 → H ⊆_heap H' → H s = none →
        v2HeapInv H' (rcAdd1 R s) → LiveStrIn H' s (v2ShortStrBytes w_le len.toNat) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (s, ()) m')

theorem lkV2IndMkShortStrSpec_mono : SpecMono lkV2IndMkShortStrSpec := by
  rintro ⟨rt, w, len, ⟨⟩⟩ m Q1 Q2 _ _ ⟨H, ext, R, F, hle, hinv, hm, hOom, hOk⟩ hi
  exact ⟨H, ext, R, F, hle, hinv, hm, fun m' hm' => hi _ _ (hOom m' hm'),
    fun s H' m' hne hs hnone hinv' hstr hm' => hi _ _ (hOk s H' m' hne hs hnone hinv' hstr hm')⟩

theorem lk_v2_ind_mk_short_str_wp (Γ : Env)
    (hAllocStr : Γ.Has "lk_alloc_string" lkAllocStringSpec) :
    ∀ xs m Q X, lkV2IndMkShortStrSpec xs m Q X →
      Func.wp Γ lk_v2_ind_mk_short_str.body xs m Q X := by
  dsimp [lk_v2_ind_mk_short_str]; rintro ⟨rt, w_le, len, ⟨⟩⟩ m Q X
    ⟨H, ext, R, F, hlen8, hinv, hm, hOom, hOk⟩
  unfold Func.wp lk_v2_ind_mk_short_str_body
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  have hlenAdd : (len + 1#64).toNat = len.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hszOk : ¬ ((len + 1).toNat = 0 ∨ (len + 1).toNat < (len + 1).toNat ∨
      0x10000000 < (len + 1).toNat) := by
    change ¬ ((len + 1#64).toNat = 0 ∨ (len + 1#64).toNat < (len + 1#64).toNat ∨
      0x10000000 < (len + 1#64).toNat); omega
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hAllocStr; dsimp only [vals, Arg.val, lkAllocStringSpec]
    rw [ite_eq_right hszOk]
    refine ⟨regs, live, rm, R0, hmU, fun s mA hres => ?_⟩
    rcases hres with ⟨rfl, _, hmA⟩ |
      ⟨regs', cap, hgeom, hsNe, hsAl, hsNs, hcapLe, hcapAc, _, _, hsFit, hnone, hmA⟩
    · sym => fsteps; ftactic =>
        exact hOom mA (hKeep regs mA ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hmA)
    · have hcapEq : 32 + (len + 1#64).toNat = 32 + len.toNat + 1 := by omega
      have hlenSub : (len + 1).toNat - 1 = len.toNat := by
        change (len + 1#64).toNat - 1 = len.toNat; omega
      rw [hlenSub] at hmA
      let Frest : Mem 64 → Prop :=
        MultiHeapInv rt regs' (AllocMap.insert live s cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
        cell64 (s + 8#64) (len + 1#64) ⋆ cell64 (s + 16#64) (len + 1#64) ⋆
        cell64 (s + 24#64) len ⋆ cell (t := i8) (s + 32#64 + BitVec.ofNat 64 len.toNat) 0#8 ⋆
        region (s + BitVec.ofNat 64 (32 + (len + 1#64).toNat)) (cap - (32 + (len + 1#64).toNat)) ⋆
        R0
      sym => fsteps_nogrp; ftactic =>
        refine wp_while_record (ts := [i64]) (α := BitVec 64)
          (fun i => (i, ())) (fun i => len.toNat - i.toNat)
          (fun i => i.toNat ≤ len.toNat)
          (fun i => bytes (s + 32#64) (v2ShortStrBytes w_le i.toNat) ⋆
            region (s + 32#64 + i) (len.toNat - i.toNat)) Frest
          (fun _L hL => hL 0#64 mA (Nat.zero_le _) (by
            have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
            rw [h0, v2ShortStrBytes, bytes_nil, Nat.sub_zero, BitVec.add_zero]
            dsimp only [Frest]; fperm hmA))
          fun _L i mI hiLe hmI ih => ?_
        dsimp only [Blocks.get]
        by_cases hilt : i.toNat < len.toNat
        · have hult : i.ult len = true := by simpa [BitVec.ult] using hilt
          have hsp1 := region_split_at (p := s + 32#64 + i) (a := 1) (b := len.toNat - i.toNat)
            (by omega) (by omega)
          rw [hsp1] at hmI
          obtain ⟨b0, hb0⟩ : ∃ b0 : BitVec 8,
              (cell (t := i8) (s + 32#64 + i) b0 ⋆
               bytes (s + 32#64) (v2ShortStrBytes w_le i.toNat) ⋆
               region (s + 32#64 + i + 1#64) (len.toNat - i.toNat - 1) ⋆ Frest) mI := by
            obtain ⟨mR1, mOth, hu1, hd1, ⟨bs1, hbsLen, hmR1⟩, hmOth⟩ := sep_iff.mp (by fperm hmI :
              (region (s + 32#64 + i) 1 ⋆
                (bytes (s + 32#64) (v2ShortStrBytes w_le i.toNat) ⋆
                 region (s + 32#64 + i + 1#64) (len.toNat - i.toNat - 1) ⋆ Frest)) mI)
            refine ⟨BitVec.ofInt 8 (Int.ofBytes bs1), ?_⟩
            have hcell : cell (t := i8) (s + 32#64 + i) (BitVec.ofInt 8 (Int.ofBytes bs1)) mR1 := by
              show (Int.toBytes 1 (BitVec.ofInt 8 (Int.ofBytes bs1)).toInt).At (s + 32#64 + i) = mR1
              rw [toBytes_ofInt_ofBytes 8 1 rfl hbsLen]; exact hmR1.symm
            have hmTmp := sep_iff.mpr ⟨mR1, mOth, hu1, hd1, hcell, hmOth⟩
            fperm hmTmp
          have hiNext : (i + 1).toNat = i.toNat + 1 := by
            rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have hsh3 : ((i <<< (3 : Nat)).toNat % 64) = i.toNat * 8 := by
            rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show 2 ^ 3 = 8 from rfl,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          sym => fsteps; all_goals (ftactic => first
            | (rw [hiNext]; omega)
            | (rename_i mI1 _ hmI1
               have hblen : (v2ShortStrBytes w_le i.toNat).length = i.toNat := by
                 clear ih hmI hmI1 hb0 hsp1 hIns hKeep hOom hOk
                 induction i.toNat with
                 | zero => rfl
                 | succ k ihk => simp [v2ShortStrBytes, ihk]
               have hbyteEq : ((w_le >>> ((i <<< 3).toNat % 64) &&& 255#64).setWidth 8) =
                   ((w_le >>> (i.toNat * 8)).setWidth 8) := by
                 rw [hsh3]; apply BitVec.eq_of_toNat_eq
                 rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_and,
                   show (255#64 : BitVec 64).toNat = 255 from rfl,
                   Nat.and_two_pow_sub_one_eq_mod _ 8]
                 omega
               have hstepB : (bytes (s + 32#64) (v2ShortStrBytes w_le (i.toNat + 1)) ⋆
                   region (s + 32#64 + (i + 1#64)) (len.toNat - (i.toNat + 1)) ⋆ Frest) mI1 := by
                 dsimp only [v2ShortStrBytes]
                 rw [bytes_append_split (s + 32#64) _ _ i.toNat hblen (by simp [hblen]; omega)]
                 have haI : s + 32#64 + BitVec.ofNat 64 i.toNat = s + 32#64 + i := by
                   rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
                 have haNext : s + 32#64 + (i + 1#64) = s + 32#64 + i + 1#64 :=
                   (BitVec.add_assoc _ _ _).symm
                 rw [haI, haNext, show len.toNat - (i.toNat + 1) = len.toNat - i.toNat - 1 by omega]
                 have hcellB : ∀ b : BitVec 8,
                     cell (t := i8) (s + 32#64 + i) b =
                       bytes (s + 32#64 + i) [b.toNat.toUInt8] := by
                   intro b; funext mx
                   show bytes (s + 32#64 + i) (Int.toBytes 1 b.toInt) mx = _
                   have h1 : Int.toBytes 1 b.toInt = [b.toNat.toUInt8] := by
                     have hlt := b.isLt
                     have hmod : (b.toInt % 256).toNat = b.toNat := by
                       rw [BitVec.toInt]; split <;> omega
                     change [(b.toInt % 256).toNat.toUInt8] = [b.toNat.toUInt8]
                     rw [hmod]
                   rw [h1]
                 rw [← hcellB, ← hbyteEq]; fperm hmI1
               rw [hiNext]; fperm hstepB))
        · have hiEq : i.toNat = len.toNat := by omega
          have hult : i.ult len = false := Bool.eq_false_iff.mpr (by simpa [BitVec.ult] using hilt)
          rw [hiEq, Nat.sub_self, region_zero] at hmI
          have hmI1 : (bytes (s + 32#64) (v2ShortStrBytes w_le len.toNat) ⋆ Frest) mI := by
            fperm hmI
          dsimp only [Frest] at hmI1
          rw [show BitVec.ofNat 64 len.toNat = len from by
            rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]] at hmI1
          clear hmI; sym => fsteps; ftactic =>
            rename_i mFin hmFin
            let bs := v2ShortStrBytes w_le len.toNat
            have hbsLen : bs.length = len.toNat := by
              clear hmI1 hmFin hIns hKeep hOom hOk; dsimp only [bs]
              induction len.toNat with
              | zero => rfl
              | succ k ihk => simp [v2ShortStrBytes, ihk]
            let sObj : LkHeapObj :=
              { hdr := lkMkStringHdr, cap := cap, pay := .string (len.toNat + 1) (len.toNat + 1)
                  len.toNat (bs ++ [0]) }
            have heoWf : sObj.pay.Wf sObj.hdr sObj.cap := by
              dsimp only [sObj, LkObjPayload.Wf, lkMkStringHdr, lkTagString]
              refine ⟨by decide, by omega, Nat.le_refl _, by simp [hbsLen], by omega, by omega⟩
            have heoCs : LkObjCsSzWf sObj := fun _ _ h => by cases h
            have hmPay : (MultiHeapInv rt regs' (AllocMap.insert live s cap) ⋆
                lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
                LeanObjHdr.bytesRep.atPtr s sObj.hdr ⋆ sObj.pay.atPtr s cap ⋆ R0) mFin := by
              have hObjEq : sObj.pay.atPtr s cap =
                  (cell64 (s + 8#64) (len + 1#64) ⋆ cell64 (s + 16#64) (len + 1#64) ⋆
                   cell64 (s + 24#64) len ⋆ bytes (s + 32#64) (bs ++ [0]) ⋆
                   region (s + BitVec.ofNat 64 (32 + (len + 1#64).toNat))
                     (cap - (32 + (len + 1#64).toNat))) := by
                funext mx; apply propext
                simp only [LkObjPayload.atPtr, sObj, hlenAdd,
                  show (bs ++ [0]).length = len.toNat + 1 by simp [hbsLen],
                  show BitVec.ofNat 64 (len.toNat + 1) = len + 1#64 by
                    apply BitVec.eq_of_toNat_eq; rw [hlenAdd, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt (by omega)],
                  show BitVec.ofNat 64 len.toNat = len from by
                    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]]
              have hbsFit : (bs ++ [0]).length ≤ 2 ^ 64 := by simp [hbsLen]; omega
              dsimp only [sObj] at hObjEq ⊢
              rw [hObjEq, bytes_append_split (s + 32#64) bs [0] len.toNat hbsLen hbsFit,
                show BitVec.ofNat 64 len.toNat = len from by
                  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]]
              have hc0 : cell (t := i8) (s + 32#64 + len) 0#8 = bytes (s + 32#64 + len) [0] := rfl
              rw [← hc0]; fperm hmFin
            obtain ⟨hHnone, hmTZ'⟩ := hIns s cap regs' mFin sObj.hdr sObj.pay hgeom hsNe hsAl hsNs
              (show lkMkStringHdr.rc ≠ 0#32 by decide) hnone heoWf rfl hmPay
            have hMdS : ∀ e, LiveExprIn (LkHeapMap.insert H s sObj) s e →
                lkMDataDepth e ≤ 0 ∧ LkExprEmptyMData e := by
              intro e he; cases e with
              | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
                rcases he with ⟨_, ⟨_, _, ⟨o, ho, _, _, hp⟩ | ⟨_, hpe, _⟩⟩, _⟩
                · rw [lkHeapMap_insert_self] at ho; injection ho with ho; subst ho; cases hp
                · cases hpe
              | const _ _ | app _ _ | mdata _ _ =>
                rcases he with ⟨_, _, ⟨_, _, ⟨o, ho, _, _, hp⟩ | ⟨_, hpe, _⟩⟩, _⟩
                · rw [lkHeapMap_insert_self] at ho; injection ho with ho; subst ho; cases hp
                · cases hpe
              | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
                rcases he with ⟨_, _, _, ⟨_, _, ⟨o, ho, _, _, hp⟩ | ⟨_, hpe, _⟩⟩, _⟩
                · rw [lkHeapMap_insert_self] at ho; injection ho with ho; subst ho; cases hp
                · cases hpe
              | letE _ _ _ _ _ =>
                rcases he with ⟨_, _, _, _, ⟨_, _, ⟨o, ho, _, _, hp⟩ | ⟨_, hpe, _⟩⟩, _⟩
                · rw [lkHeapMap_insert_self] at ho; injection ho with ho; subst ho; cases hp
                · cases hpe
            have ⟨hle, hInv'⟩ := v2HeapInv_insert_fresh_steal (cs := []) hinv hsNe hsNs hHnone
              rfl rfl (fun _ _ _ _ _ h => by cases h) heoCs (fun _ hc => by cases hc) hMdS
            have hStrLive : LiveStrIn (LkHeapMap.insert H s sObj) s bs :=
              ⟨hsNe, hsNs, by omega, Or.inl ⟨sObj, len.toNat + 1, len.toNat + 1, len.toNat,
                lkHeapMap_insert_self H s sObj,
                by dsimp only [sObj, lkMkStringHdr, lkTagString]; decide, rfl, by omega⟩⟩
            exact hOk s (LkHeapMap.insert H s sObj) mFin hsNe hle hHnone hInv' hStrLive hmTZ'

/-- Exact WP spec of `lk_v2_ind_mk_short_name(rt, w_le, len)` for `len ≤ 8` over `v2HeapInv` +
`LkTwoZoneExtInv`: returns `0#64` on OOM or a fresh owned
`Name.str .anonymous (v2ShortStrBytes w_le len.toNat)` (`0` leaks!). -/
@[expose] def lkV2IndMkShortNameSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, w_le, len, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (F : Mem 64 → Prop),
      len.toNat ≤ 8 ∧ v2HeapInv H R ∧ LkExtFramed ext F ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      (∀ (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        v2HeapInv H' R → (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (0#64, ()) m') ∧
      (∀ (nm : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        nm ≠ 0#64 → H ⊆_heap H' → v2HeapInv H' (rcAdd1 R nm) →
        LiveNameIn H' nm (.str .anonymous (v2ShortStrBytes w_le len.toNat)) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (nm, ()) m')

theorem lkV2IndMkShortNameSpec_mono : SpecMono lkV2IndMkShortNameSpec := by
  rintro ⟨rt, w, len, ⟨⟩⟩ m Q1 Q2 _ _ ⟨H, ext, R, F, hle, hinv, hFr, hm, hOom, hOk⟩ hi
  exact ⟨H, ext, R, F, hle, hinv, hFr, hm,
    fun H' m' hle' hinv' hm' => hi _ _ (hOom H' m' hle' hinv' hm'),
    fun nm H' m' hne hs hinv' hnm hm' => hi _ _ (hOk nm H' m' hne hs hinv' hnm hm')⟩

theorem lk_v2_ind_mk_short_name_wp (Γ : Env)
    (hStr : Γ.Has "lk_v2_ind_mk_short_str" lkV2IndMkShortStrSpec)
    (hAnon : Γ.Has "lk_name_anon" lkNameAnonSpec)
    (hMkStr : Γ.Has "lk_name_mk_str" lkNameMkStrExtSpec) :
    ∀ xs m Q X, lkV2IndMkShortNameSpec xs m Q X →
      Func.wp Γ lk_v2_ind_mk_short_name.body xs m Q X := by
  dsimp [lk_v2_ind_mk_short_name]; rintro ⟨rt, w_le, len, ⟨⟩⟩ m Q X
    ⟨H0, ext, R, F, hlen8, hinv0, hFr, hm0, hOom, hOk⟩
  unfold Func.wp lk_v2_ind_mk_short_name_body
  apply wp_call_of_spec; apply hStr; dsimp only [vals, Arg.val, lkV2IndMkShortStrSpec]
  refine ⟨H0, ext, R, F, hlen8, hinv0, hm0,
    fun m1 hm1 => by sym => fsteps; ftactic => exact hOom H0 m1 (LkHeapLeOn.refl _ H0) hinv0 hm1,
    fun s H1 m1 hsNe hle1 _ hinv1 hsLive hm1 => ?_⟩
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hAnon; dsimp only [vals, Arg.val, lkNameAnonSpec]
    sym => fsteps_nogrp; ftactic =>
      have hinv1' : v2HeapInv H1 (rcAdd1 (rcAdd1 R 1#64) s) := by
        have hEq : rcAdd1 (rcAdd1 R 1#64) s = rcAdd1 (rcAdd1 R s) 1#64 := by
          funext q; unfold rcAdd1; split <;> split <;> omega
        rw [hEq]; exact v2HeapInv_add_scalar hinv1 (Or.inr (by decide))
      apply wp_call_of_spec; apply hMkStr; dsimp only [vals, Arg.val]
      refine v2HeapInv_name_mk_str_step hFr hinv1' (preN := .anonymous) rfl hsLive hm1
        fun r H2 m2 hres => ?_
      rcases hres with ⟨rfl, hle2, hinv2, hm2⟩ | ⟨hr0, hle2, _, hinv2, hnm2, hm2⟩
      · exact hOom H2 m2 (lkHeapLeOn_reach_trans (hle1.anti fun _ _ => trivial) hle2) hinv2 hm2
      · exact hOk r H2 m2 hr0 (hle1.trans hle2) hinv2 hnm2 hm2

/-- Exact WP spec of `lk_v2_ind_mk_app_n(rt, fn_owned, n, args)` over `v2HeapInv` +
`LkTwoZoneExtInv`: consumes `fn_owned`, borrows `args[0..n)`, returns `0#64` on OOM or an owned
iterated `Expr.app` (`0` leaks!). -/
@[expose] def lkV2IndMkAppNSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, fnOwned, n, args, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (fnE : LkExpr) (argPtrs : List (BitVec 64))
      (F : Mem 64 → Prop),
      n.toNat ≤ argPtrs.length ∧ argPtrs.length * 8 < 2 ^ 64 ∧
      v2HeapInv H (rcAdd1 R fnOwned) ∧ LkExtFramed ext (array64 args argPtrs ⋆ F) ∧
      LiveExprIn H fnOwned fnE ∧
      (∀ k (_hk : k < n.toNat) (hkl : k < argPtrs.length),
        ∃ aE, LiveExprIn H (argPtrs[k]'hkl) aE ∧ HeapReach H (rcSupp R) (argPtrs[k]'hkl)) ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 args argPtrs ⋆ F) m ∧
      (∀ (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' → v2HeapInv H' R →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ array64 args argPtrs ⋆ F) m' →
        Q (0#64, ()) m') ∧
      (∀ (acc : BitVec 64) (H' : LkHeapMap) (accE : LkExpr) (m' : Mem 64),
        acc ≠ 0#64 → H ⊆_heap H' → v2HeapInv H' (rcAdd1 R acc) → LiveExprIn H' acc accE →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ array64 args argPtrs ⋆ F) m' →
        Q (acc, ()) m')

theorem lkV2IndMkAppNSpec_mono : SpecMono lkV2IndMkAppNSpec := by
  rintro ⟨rt, fn, n, args, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨H, ext, R, fnE, argPtrs, F, hle, hfit, hinv, hFr, hfn, hargs, hm, hOom, hOk⟩ hi
  exact ⟨H, ext, R, fnE, argPtrs, F, hle, hfit, hinv, hFr, hfn, hargs, hm,
    fun H' m' hle' hinv' hm' => hi _ _ (hOom H' m' hle' hinv' hm'),
    fun acc H' accE m' hne hs hinv' hE hm' => hi _ _ (hOk acc H' accE m' hne hs hinv' hE hm')⟩

theorem lk_v2_ind_mk_app_n_wp (Γ : Env)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hMkApp : Γ.Has "lk_expr_mk_app" lkExprMkAppExtSpec) :
    ∀ xs m Q X, lkV2IndMkAppNSpec xs m Q X → Func.wp Γ lk_v2_ind_mk_app_n.body xs m Q X := by
  dsimp [lk_v2_ind_mk_app_n]; rintro ⟨rt, fn0, n, args, ⟨⟩⟩ m0 Q X
    ⟨H0, ext, R, fnE0, argPtrs, F, hle, hfit, hinv0, hFr, hfn0, hargs0, hm0, hOom, hOk⟩
  unfold Func.wp lk_v2_ind_mk_app_n_body
  let inv : (BitVec 64 × BitVec 64 × LkHeapMap × LkExpr) → Mem 64 → Prop :=
    fun ⟨acc, i, HI, accE⟩ mI =>
      i.toNat ≤ n.toNat ∧ acc ≠ 0#64 ∧ H0 ⊆_heap HI ∧
      v2HeapInv HI (rcAdd1 R acc) ∧ LiveExprIn HI acc accE ∧
      (LkTwoZoneExtInv rt HI LkPersistMap.empty ext ⋆ array64 args argPtrs ⋆ F) mI
  have hfn0Ne : fn0 ≠ 0#64 := by
    cases fnE0 with
    | bvar _ | fvar _ | mvar _ | sort _ | lit _ => rcases hfn0 with ⟨_, hc, _⟩; exact hc.1
    | const _ _ | app _ _ | mdata _ _ => rcases hfn0 with ⟨_, _, hc, _⟩; exact hc.1
    | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ => rcases hfn0 with ⟨_, _, _, hc, _⟩; exact hc.1
    | letE _ _ _ _ _ => rcases hfn0 with ⟨_, _, _, _, hc, _⟩; exact hc.1
  refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × LkHeapMap × LkExpr)
    (fun s => (s.1, s.2.1, ())) (fun s => n.toNat - s.2.1.toNat)
    (fun _ => True) inv emp
    (fun _L hL => hL (fn0, 0#64, H0, fnE0) m0 trivial (by
      rw [sep_emp]; exact ⟨Nat.zero_le _, hfn0Ne, LkHeapLe.refl H0, hinv0, hfn0, hm0⟩))
    fun _L ⟨acc, i, HI, accE⟩ mI _ hmI ih => ?_
  rw [sep_emp] at hmI; rcases hmI with ⟨hiLe, haccNe, hsubI, hinvI, haccLive, hmI⟩
  dsimp only [Blocks.get]
  by_cases hilt : i.toNat < n.toNat
  · have hult : i.ult n = true := by simpa [BitVec.ult] using hilt
    have hiLen : i.toNat < argPtrs.length := by omega
    have hsp := array64_split_idx (a := args) (xs := argPtrs) (i := i.toNat) hiLen hfit
      (R := LkTwoZoneExtInv rt HI LkPersistMap.empty ext ⋆ F) (by fperm hmI)
    rw [show BitVec.ofNat 64 i.toNat = i from by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]] at hsp
    let a := argPtrs[i.toNat]'hiLen
    obtain ⟨mCell, mRest, huC, hdC, hmCell, _⟩ := sep_iff.mp hsp
    have hmLoad : (cell64 (args + i * 8#64) a ⋆ Eq mRest) mI :=
      sep_iff.mpr ⟨mCell, mRest, huC, hdC, hmCell, rfl⟩
    obtain ⟨aE, haE0, haR0⟩ := hargs0 i.toNat hilt hiLen
    have haEI : LiveExprIn HI a aE := liveExprIn_mono hsubI haE0
    have haRI : HeapReach HI (rcSupp R) a := heapReach_mono_le_sub hsubI a haR0
    have haRI1 : HeapReach HI (rcSupp (rcAdd1 R acc)) a :=
      heapReach_mono_roots (fun q hq => by unfold rcSupp at hq ⊢; unfold rcAdd1; split <;> omega)
        haRI
    have haLive : LkLiveObjAtH HI a := by
      have haNe : a ≠ 0#64 ∧ isTaggedScalar a = false ∧ ∃ o, HI a = some o := by
        cases aE with
        | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
          rcases haEI with ⟨_, ⟨h1, h2, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
          · exact ⟨h1, h2, o, ho⟩
          · cases hp
        | const _ _ | app _ _ | mdata _ _ =>
          rcases haEI with ⟨_, _, ⟨h1, h2, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
          · exact ⟨h1, h2, o, ho⟩
          · cases hp
        | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
          rcases haEI with ⟨_, _, _, ⟨h1, h2, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
          · exact ⟨h1, h2, o, ho⟩
          · cases hp
        | letE _ _ _ _ _ =>
          rcases haEI with ⟨_, _, _, _, ⟨h1, h2, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
          · exact ⟨h1, h2, o, ho⟩
          · cases hp
      exact Or.inr (Or.inr haNe.2.2)
    have hmI_box : Unit →
        (LkTwoZoneExtInv rt HI LkPersistMap.empty ext ⋆ array64 args argPtrs ⋆ F) mI := fun () =>
          hmI
    clear hmI hsp hmCell huC hdC
    sym => fsteps_nogrp; ftactic =>
      have hmI := hmI_box ()
      apply wp_call_of_spec; apply hInc
      refine v2HeapInv_inc hinvI haLive (Or.inr (Or.inr haRI1)) (by fperm hmI)
        fun m1 hle1 hinv1 hm1 => ?_
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hMkApp
        refine v2HeapInv_expr_mk_app_step hFr hinv1 (liveExprIn_mono hle1 haccLive)
          (liveExprIn_mono hle1 haEI) hm1 fun r H2 m2 hres => ?_
        rcases hres with ⟨rfl, hle2, hinv2, hm2⟩ | ⟨hr0, hle2, _, hinv2, hAppLive, hm2⟩
        · sym => fsteps_nogrp; ftactic =>
            exact hOom H2 m2 (lkHeapLeOn_reach_trans ((hsubI.trans hle1).anti fun _ _ =>
              trivial) hle2)
              hinv2 (by fperm hm2)
        · have hiNext : (i + 1).toNat = i.toNat + 1 := by
            have hnLt : n.toNat < 2 ^ 64 := n.isLt
            rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          sym => fsteps; ftactic =>
            exact ih (r, i + 1, H2, .app accE aE) m2 (by dsimp only; rw [hiNext]; omega) trivial
              (by rw [sep_emp]; exact ⟨by rw [hiNext]; omega, hr0,
                  (hsubI.trans hle1).trans hle2, hinv2, hAppLive, by fperm hm2⟩)
  · have hult : i.ult n = false := Bool.eq_false_iff.mpr (by simpa [BitVec.ult] using hilt)
    sym => fsteps; ftactic => exact hOk acc HI accE mI haccNe hsubI hinvI haccLive hmI

/-- Exact WP spec of `lk_v2_ind_has_occ(rt, pool, ind_name, e)` over `v2HeapInv` +
`LkTwoZoneExtInv`: preserves heap `H` and raw allocation map `ext` identically (`0` leaks!) and
returns `0#32`, `1#32`, or `2#32` (`LK_V2_RES_OOM`). -/
@[expose] def lkV2IndHasOccSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, indNmP, e, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (indNm : LkName) (eE : LkExpr) (F : Mem 64 → Prop),
      v2HeapInv H R ∧ LkExtFramed ext F ∧
      LiveNameIn H indNmP indNm ∧ HeapReach H (rcSupp R) indNmP ∧
      LiveExprIn H e eE ∧ HeapReach H (rcSupp R) e ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (res : BitVec 32) (m' : Mem 64),
        (res = 0#32 ∨ res = 1#32 ∨ res = 2#32) →
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m' → Q (res, ()) m'

theorem lkV2IndHasOccSpec_mono : SpecMono lkV2IndHasOccSpec := by
  rintro ⟨rt, pool, indNmP, e, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨H, ext, R, indNm, eE, F, hinv, hFr, hnm, hnmR, he, heR, hm, hQ⟩ hi
  exact ⟨H, ext, R, indNm, eE, F, hinv, hFr, hnm, hnmR, he, heR, hm,
    fun res m' hres hm' => hi _ _ (hQ res m' hres hm')⟩

private theorem v2_expr_ctor_fields {rt p : BitVec 64} {H : LkHeapMap} {e : LkExpr} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H p e) :
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧
    ∃ (tag : Nat) (objs : List (BitVec 64)) (sc : List UInt8),
      LkTwoZoneCtor H LkPersistMap.empty p tag objs sc ∧ tag ≤ 11 ∧
      (∀ Q X, Q (BitVec.ofNat 32 tag, ()) m → lkObjTagSpec (p, ()) m Q X) ∧
      (∀ k (hk : k < objs.length) Q X,
        Q (objs[k]'hk, ()) m → lkCtorGetSpec (p, BitVec.ofNat 32 k, ()) m Q X) ∧
      (tag = 4 → ∃ nmP usP nm, objs = [nmP, usP] ∧ LiveNameIn H nmP nm ∧
        TwoZoneEdge H LkPersistMap.empty p nmP) ∧
      (tag = 5 → ∃ fP aP fE aE, objs = [fP, aP] ∧ LiveExprIn H fP fE ∧ LiveExprIn H aP aE ∧
        TwoZoneEdge H LkPersistMap.empty p fP ∧ TwoZoneEdge H LkPersistMap.empty p aP ∧
        lkExprSize fE + lkExprSize aE < lkExprSize e) ∧
      ((tag = 6 ∨ tag = 7) → ∃ nP dP bP dE bE, objs = [nP, dP, bP] ∧
        LiveExprIn H dP dE ∧ LiveExprIn H bP bE ∧
        TwoZoneEdge H LkPersistMap.empty p dP ∧ TwoZoneEdge H LkPersistMap.empty p bP ∧
        lkExprSize dE + lkExprSize bE < lkExprSize e) ∧
      (tag = 8 → ∃ nP tP vP bP tE vE bE, objs = [nP, tP, vP, bP] ∧
        LiveExprIn H tP tE ∧ LiveExprIn H vP vE ∧ LiveExprIn H bP bE ∧
        TwoZoneEdge H LkPersistMap.empty p tP ∧ TwoZoneEdge H LkPersistMap.empty p vP ∧
        TwoZoneEdge H LkPersistMap.empty p bP ∧
        lkExprSize tE + lkExprSize vE + lkExprSize bE < lkExprSize e) ∧
      (tag = 10 → ∃ mdP bP bE, objs = [mdP, bP] ∧ LiveExprIn H bP bE ∧
        TwoZoneEdge H LkPersistMap.empty p bP ∧ lkExprSize bE < lkExprSize e) ∧
      (tag = 11 → ∃ sP iP bP bE, objs = [sP, iP, bP] ∧ LiveExprIn H bP bE ∧
        TwoZoneEdge H LkPersistMap.empty p bP ∧ lkExprSize bE < lkExprSize e) := by
  have mkTagGet : ∀ {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8},
      LkTwoZoneCtor H LkPersistMap.empty p tag objs sc → tag ≤ 11 → objs.length ≤ 4 →
      (∀ Q X, Q (BitVec.ofNat 32 tag, ()) m → lkObjTagSpec (p, ()) m Q X) ∧
      (∀ k (hk : k < objs.length) Q X,
        Q (objs[k]'hk, ()) m → lkCtorGetSpec (p, BitVec.ofNat 32 k, ()) m Q X) := by
    intro tag objs sc hc htagLe hlenLe
    obtain ⟨hdr, R0, htagEq, _, _, hm⟩ := liveCtor_sep hinv hc
    refine ⟨fun Q X hQ => ?_, fun k hk Q X hQ => ?_⟩
    · dsimp only [lkObjTagSpec]; rw [hc.2.1]; simp only [Bool.false_eq_true, ↓reduceIte]
      have ht32 : hdr.tag.setWidth 32 = BitVec.ofNat 32 tag := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, htagEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact ⟨hdr, _, by fperm hm, by rw [ht32]; exact hQ⟩
    · have hsp := array64_split_idx (a := p + 8#64) (xs := objs) (i := k) hk (by omega)
        (R := LeanObjHdr.bytesRep.atPtr p hdr ⋆ bytes (p + BitVec.ofNat 64 (8 + objs.length *
          8)) sc ⋆ R0)
        (by fperm hm)
      have haEq : p + 8#64 + BitVec.ofNat 64 k * 8#64 =
          p + 8#64 + BitVec.setWidth 64 (BitVec.ofNat 32 k) <<< 3 := by
        congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
          BitVec.toNat_ofNat, Nat.shiftLeft_eq]
        omega
      dsimp only [lkCtorGetSpec]; rw [← haEq]
      exact ⟨objs[k]'hk, _, hsp, hQ⟩
  cases e with
  | bvar _ =>
    rcases he with ⟨_, hc, _⟩; obtain ⟨hT, hG⟩ := mkTagGet hc (by decide) (by simp)
    exact ⟨hc.1, hc.2.1, 0, _, _, hc, by decide, hT, hG, by simp, by simp, by simp, by simp, by
      simp, by simp⟩
  | fvar _ =>
    rcases he with ⟨_, hc, _⟩; obtain ⟨hT, hG⟩ := mkTagGet hc (by decide) (by simp)
    exact ⟨hc.1, hc.2.1, 1, _, _, hc, by decide, hT, hG, by simp, by simp, by simp, by simp, by
      simp, by simp⟩
  | mvar _ =>
    rcases he with ⟨_, hc, _⟩; obtain ⟨hT, hG⟩ := mkTagGet hc (by decide) (by simp)
    exact ⟨hc.1, hc.2.1, 2, _, _, hc, by decide, hT, hG, by simp, by simp, by simp, by simp, by
      simp, by simp⟩
  | sort _ =>
    rcases he with ⟨_, hc, _⟩; obtain ⟨hT, hG⟩ := mkTagGet hc (by decide) (by simp)
    exact ⟨hc.1, hc.2.1, 3, _, _, hc, by decide, hT, hG, by simp, by simp, by simp, by simp, by
      simp, by simp⟩
  | lit _ =>
    rcases he with ⟨_, hc, _⟩; obtain ⟨hT, hG⟩ := mkTagGet hc (by decide) (by simp)
    exact ⟨hc.1, hc.2.1, 9, _, _, hc, by decide, hT, hG, by simp, by simp, by simp, by simp, by
      simp, by simp⟩
  | const nm us =>
    rcases he with ⟨nmP, usP, hc, hnm, _⟩; obtain ⟨hT, hG⟩ := mkTagGet hc (by decide) (by simp)
    exact ⟨hc.1, hc.2.1, 4, [nmP, usP], _, hc, by decide, hT, hG,
      fun _ => ⟨nmP, usP, nm, rfl, hnm, Or.inl ⟨4, [nmP, usP], _, hc, by simp⟩⟩,
      by simp, by simp, by simp, by simp, by simp⟩
  | app fE aE =>
    rcases he with ⟨fP, aP, hc, hf, ha⟩; obtain ⟨hT, hG⟩ := mkTagGet hc (by decide) (by simp)
    exact ⟨hc.1, hc.2.1, 5, [fP, aP], _, hc, by decide, hT, hG, by simp,
      fun _ => ⟨fP, aP, fE, aE, rfl, hf, ha, Or.inl ⟨5, [fP, aP], _, hc, by simp⟩,
        Or.inl ⟨5, [fP, aP], _, hc, by simp⟩, by simp [lkExprSize]⟩,
      by simp, by simp, by simp, by simp⟩
  | lam _ dE bE _ =>
    rcases he with ⟨nP, dP, bP, hc, _, hd, hb⟩; obtain ⟨hT, hG⟩ := mkTagGet hc (by decide) (by simp)
    exact ⟨hc.1, hc.2.1, 6, [nP, dP, bP], _, hc, by decide, hT, hG, by simp, by simp,
      fun _ => ⟨nP, dP, bP, dE, bE, rfl, hd, hb, Or.inl ⟨6, [nP, dP, bP], _, hc, by simp⟩,
        Or.inl ⟨6, [nP, dP, bP], _, hc, by simp⟩, by simp [lkExprSize]⟩,
      by simp, by simp, by simp⟩
  | forallE _ dE bE _ =>
    rcases he with ⟨nP, dP, bP, hc, _, hd, hb⟩; obtain ⟨hT, hG⟩ := mkTagGet hc (by decide) (by simp)
    exact ⟨hc.1, hc.2.1, 7, [nP, dP, bP], _, hc, by decide, hT, hG, by simp, by simp,
      fun _ => ⟨nP, dP, bP, dE, bE, rfl, hd, hb, Or.inl ⟨7, [nP, dP, bP], _, hc, by simp⟩,
        Or.inl ⟨7, [nP, dP, bP], _, hc, by simp⟩, by simp [lkExprSize]⟩,
      by simp, by simp, by simp⟩
  | letE _ tE vE bE _ =>
    rcases he with ⟨nP, tP, vP, bP, hc, _, ht, hv, hb⟩
    obtain ⟨hT, hG⟩ := mkTagGet hc (by decide) (by simp)
    exact ⟨hc.1, hc.2.1, 8, [nP, tP, vP, bP], _, hc, by decide, hT, hG, by simp, by simp, by simp,
      fun _ => ⟨nP, tP, vP, bP, tE, vE, bE, rfl, ht, hv, hb,
        Or.inl ⟨8, [nP, tP, vP, bP], _, hc, by simp⟩,
        Or.inl ⟨8, [nP, tP, vP, bP], _, hc, by simp⟩,
        Or.inl ⟨8, [nP, tP, vP, bP], _, hc, by simp⟩, by simp [lkExprSize]⟩,
      by simp, by simp⟩
  | mdata _ bE =>
    rcases he with ⟨mdP, bP, hc, _, hb⟩; obtain ⟨hT, hG⟩ := mkTagGet hc (by decide) (by simp)
    exact ⟨hc.1, hc.2.1, 10, [mdP, bP], _, hc, by decide, hT, hG, by simp, by simp, by simp, by
      simp,
      fun _ => ⟨mdP, bP, bE, rfl, hb, Or.inl ⟨10, [mdP, bP], _, hc, by simp⟩,
        by simp [lkExprSize]⟩, by simp⟩
  | proj _ _ bE =>
    rcases he with ⟨sP, iP, bP, hc, _, _, hb⟩; obtain ⟨hT, hG⟩ := mkTagGet hc (by decide) (by simp)
    exact ⟨hc.1, hc.2.1, 11, [sP, iP, bP], _, hc, by decide, hT, hG, by simp, by simp, by simp, by
      simp,
      by simp, fun _ => ⟨sP, iP, bP, bE, rfl, hb, Or.inl ⟨11, [sP, iP, bP], _, hc, by simp⟩,
        by simp [lkExprSize]⟩⟩

private def v2ExprListSize : List LkExpr → Nat
  | [] => 0
  | e :: es => lkExprSize e + v2ExprListSize es

private theorem v2ExprListSize_append (xs ys : List LkExpr) :
    v2ExprListSize (xs ++ ys) = v2ExprListSize xs + v2ExprListSize ys := by
  induction xs with
  | nil => simp [v2ExprListSize]
  | cons x xt ih => simp [v2ExprListSize, ih]; omega


private theorem v2_ctor_off_eq (p : BitVec 64) {k : Nat} (hk : k < 4) :
    p + 8#64 + BitVec.ofNat 64 k * 8#64 = p + 8#64 + BitVec.setWidth 64 (BitVec.ofNat 32 k) <<<
      3 := by
  congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

private theorem v2_ctor_get_live {rt cur : BitVec 64} {H : LkHeapMap} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty cur tag objs sc)
    (hlen4 : objs.length ≤ 4) {k : Nat} (hk : k < objs.length) :
    ∀ Q X, Q (objs[k]'hk, ()) m → lkCtorGetSpec (cur, BitVec.ofNat 32 k, ()) m Q X := by
  intro Q X hQ
  obtain ⟨hdr, R0, _, _, _, hm⟩ := liveCtor_sep hinv hc
  have hsp := array64_split_idx (a := cur + 8#64) (xs := objs) (i := k) hk (by omega)
    (R := LeanObjHdr.bytesRep.atPtr cur hdr ⋆
      bytes (cur + BitVec.ofNat 64 (8 + objs.length * 8)) sc ⋆ R0) (by fperm hm)
  dsimp only [lkCtorGetSpec]; rw [← v2_ctor_off_eq cur (by omega)]
  exact ⟨objs[k]'hk, _, hsp, hQ⟩

private theorem v2_stk_elems_set1 {H : LkHeapMap} {R : Bag} {stk : List (BitVec 64)}
    {esRest : List LkExpr} {sp : Nat} {vP : BitVec 64} {vE : LkExpr}
    (hstk : stk.length = 512) (hspPos : 0 < sp) (hspLe : sp ≤ 512)
    (hdl : esRest.length = sp - 1)
    (hRest : ∀ k (hk : k < sp - 1),
      LiveExprIn H (stk[k]'(by omega)) (esRest[k]'(by omega)) ∧
      HeapReach H (rcSupp R) (stk[k]'(by omega)))
    (hvL : LiveExprIn H vP vE) (hvR : HeapReach H (rcSupp R) vP) :
    ∀ k (hk : k < sp),
      LiveExprIn H ((stk.set (sp - 1) vP)[k]'(by simp [hstk]; omega))
        ((esRest ++ [vE])[k]'(by simp [hdl]; omega)) ∧
      HeapReach H (rcSupp R) ((stk.set (sp - 1) vP)[k]'(by simp [hstk]; omega)) := by
  intro k hk
  by_cases hk1 : k < sp - 1
  · rw [List.getElem_set_ne (by omega), List.getElem_append_left (by omega)]
    exact hRest k hk1
  · have hkEq : k = sp - 1 := by omega
    subst hkEq
    rw [List.getElem_set_self, List.getElem_append_right (by omega)]
    simp [hdl]; exact ⟨hvL, hvR⟩

private theorem v2_stk_elems_set2 {H : LkHeapMap} {R : Bag} {stk : List (BitVec 64)}
    {esRest : List LkExpr} {sp : Nat} {v1P v2P : BitVec 64} {v1E v2E : LkExpr}
    (hstk : stk.length = 512) (hspPos : 0 < sp) (hsp2 : sp - 1 + 2 ≤ 512)
    (hdl : esRest.length = sp - 1)
    (hRest : ∀ k (hk : k < sp - 1),
      LiveExprIn H (stk[k]'(by omega)) (esRest[k]'(by omega)) ∧
      HeapReach H (rcSupp R) (stk[k]'(by omega)))
    (hv1L : LiveExprIn H v1P v1E) (hv1R : HeapReach H (rcSupp R) v1P)
    (hv2L : LiveExprIn H v2P v2E) (hv2R : HeapReach H (rcSupp R) v2P) :
    ∀ k (hk : k < sp - 1 + 2),
      LiveExprIn H (((stk.set (sp - 1) v1P).set sp v2P)[k]'(by simp [hstk]; omega))
        ((esRest ++ [v1E, v2E])[k]'(by simp [hdl]; omega)) ∧
      HeapReach H (rcSupp R) (((stk.set (sp - 1) v1P).set sp v2P)[k]'(by simp [hstk]; omega)) := by
  intro k hk
  by_cases hk1 : k < sp - 1
  · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
      List.getElem_append_left (by omega)]
    exact hRest k hk1
  · by_cases hk2 : k = sp - 1
    · subst hk2
      rw [List.getElem_set_ne (by omega), List.getElem_set_self,
        List.getElem_append_right (by omega)]
      simp [hdl]; exact ⟨hv1L, hv1R⟩
    · have hkEq : k = sp := by omega
      subst hkEq
      rw [List.getElem_set_self, List.getElem_append_right (by omega)]
      have hsub : k - esRest.length = 1 := by omega
      simp [hsub]; exact ⟨hv2L, hv2R⟩

private theorem v2_stk_elems_set3 {H : LkHeapMap} {R : Bag} {stk : List (BitVec 64)}
    {esRest : List LkExpr} {sp : Nat} {v1P v2P v3P : BitVec 64} {v1E v2E v3E : LkExpr}
    (hstk : stk.length = 512) (hspPos : 0 < sp) (hsp3 : sp - 1 + 3 ≤ 512)
    (hdl : esRest.length = sp - 1)
    (hRest : ∀ k (hk : k < sp - 1),
      LiveExprIn H (stk[k]'(by omega)) (esRest[k]'(by omega)) ∧
      HeapReach H (rcSupp R) (stk[k]'(by omega)))
    (hv1L : LiveExprIn H v1P v1E) (hv1R : HeapReach H (rcSupp R) v1P)
    (hv2L : LiveExprIn H v2P v2E) (hv2R : HeapReach H (rcSupp R) v2P)
    (hv3L : LiveExprIn H v3P v3E) (hv3R : HeapReach H (rcSupp R) v3P) :
    ∀ k (hk : k < sp - 1 + 3),
      LiveExprIn H ((((stk.set (sp - 1) v1P).set sp v2P).set (sp + 1) v3P)[k]'
        (by simp [hstk]; omega))
        ((esRest ++ [v1E, v2E, v3E])[k]'(by simp [hdl]; omega)) ∧
      HeapReach H (rcSupp R)
        ((((stk.set (sp - 1) v1P).set sp v2P).set (sp + 1) v3P)[k]'(by simp [hstk]; omega)) := by
  intro k hk
  by_cases hk1 : k < sp - 1
  · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
      List.getElem_set_ne (by omega), List.getElem_append_left (by omega)]
    exact hRest k hk1
  · by_cases hk2 : k = sp - 1
    · subst hk2
      rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega), List.getElem_set_self,
        List.getElem_append_right (by omega)]
      simp [hdl]; exact ⟨hv1L, hv1R⟩
    · by_cases hk3 : k = sp
      · subst hk3
        rw [List.getElem_set_ne (by omega), List.getElem_set_self,
          List.getElem_append_right (by omega)]
        have hsub : k - esRest.length = 1 := by omega
        simp [hsub]; exact ⟨hv2L, hv2R⟩
      · have hkEq : k = sp + 1 := by omega
        subst hkEq
        rw [List.getElem_set_self, List.getElem_append_right (by omega)]
        have hsub : sp + 1 - esRest.length = 2 := by omega
        simp [hsub]; exact ⟨hv3L, hv3R⟩

private theorem v2_list_dropLast_snoc {α : Type} :
    ∀ {xs : List α} (hne : xs ≠ []), xs = xs.dropLast ++ [xs.getLast hne]
  | [], hne => absurd rfl hne
  | [_], _ => rfl
  | x :: y :: tl, _ => by
    simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil y tl),
      List.getLast_cons (List.cons_ne_nil y tl), List.cons_append]
    exact congrArg (x :: ·) (v2_list_dropLast_snoc (List.cons_ne_nil y tl))

private theorem v2_stk_write_cell {raw idx : BitVec 64} {stk : List (BitVec 64)} {k : Nat}
    {Floop : Mem 64 → Prop} {m : Mem 64}
    (hstk : stk.length = 512) (hk : k < 512) (hidx : BitVec.ofNat 64 k = idx)
    (hm : (array64 raw stk ⋆ Floop) m) :
    ∃ (mRest : Mem 64),
      (cell64 (raw + idx * 8#64) (stk[k]'(by omega)) ⋆ Eq mRest) m ∧
      (∀ v m1, (cell64 (raw + idx * 8#64) v ⋆ Eq mRest) m1 →
        (array64 raw (stk.set k v) ⋆ Floop) m1) := by
  have hsp := array64_split_idx (a := raw) (xs := stk) (i := k) (by omega) (by
    omega) (R := Floop) hm
  rw [hidx] at hsp
  obtain ⟨mA, mB, hu, hd, hC, hSet⟩ := sep_iff.mp hsp
  exact ⟨mB, sep_iff.mpr ⟨mA, mB, hu, hd, hC, rfl⟩, hSet⟩

private theorem v2_has_occ_push1_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {raw cur bP : BitVec 64} {sp : BitVec 64} {k0 : Nat}
    {H : LkHeapMap} {R : Bag} {stk : List (BitVec 64)} {esRest : List LkExpr} {bE : LkExpr}
    {Floop : Mem 64 → Prop} {mI : Mem 64}
    {Jbrk : Cont [i64, i32]} {Jcont : Cont [i64, i32]}
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hstkLen : stk.length = 512) (hspPos : 0 < sp.toNat) (hspLe : sp.toNat ≤ 512)
    (hsp1ToNat : (sp - 1).toNat = sp.toNat - 1)
    (hdlLen : esRest.length = sp.toNat - 1)
    (hGet0 : ∀ Q' X', Q' (bP, ()) mI → lkCtorGetSpec (cur, BitVec.ofNat 32 k0, ()) mI Q' X')
    (hmPop : ∃ mPopR, (cell64 (raw + (sp - 1) * 8) (stk[sp.toNat - 1]'(by omega)) ⋆ Eq mPopR) mI ∧
      ∀ v m1, (cell64 (raw + (sp - 1) * 8) v ⋆ Eq mPopR) m1 →
        (array64 raw (stk.set (sp.toNat - 1) v) ⋆ Floop) m1)
    (hRestElems : ∀ k (hk : k < sp.toNat - 1),
      LiveExprIn H (stk[k]'(by omega)) (esRest[k]'(by omega)) ∧
      HeapReach H (rcSupp R) (stk[k]'(by omega)))
    (hbL : LiveExprIn H bP bE) (hbR : HeapReach H (rcSupp R) bP)
    (hJcont : ∀ stk' es' m', stk'.length = 512 → ((sp - 1) + 1).toNat ≤ 512 →
      es'.length = ((sp - 1) + 1).toNat → v2ExprListSize es' = v2ExprListSize esRest +
        lkExprSize bE →
      (∀ k (hk : k < ((sp - 1) + 1).toNat) (hkS : k < stk'.length) (hkE : k < es'.length),
        LiveExprIn H (stk'[k]'hkS) (es'[k]'hkE) ∧ HeapReach H (rcSupp R) (stk'[k]'hkS)) →
      (array64 raw stk' ⋆ Floop) m' → Jcont ((sp - 1) + 1, 0#32, ()) m') :
    wp Γ Q X
      (.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var (sp - 1), Arg.imm 1,
        ()) }
        fun p => .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                         args := (Arg.var p.1, Arg.imm 512, ()) }
        fun p1 => .jnz (Arg.var p1.1) (.jump Jbrk (Arg.var (sp - 1), Arg.imm 2, ()))
          (.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var (sp - 1), Arg.imm 8,
            ()) }
            fun p2 => .let_ { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var raw, Arg.var p2.1, ()) }
            fun p3 => .call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get"
                (Arg.var cur, Arg.imm (BitVec.ofNat 32 k0), ())
              fun p4 => .store (Arg.var p4.1) (Arg.var p3.1)
                (.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var (sp - 1), Arg.imm 1, ()) }
                  fun p5 => .jump Jcont (Arg.var p5.1, Arg.imm 0, ())))) mI := by
  obtain ⟨mPopR, hmP, hSetPop⟩ := hmPop
  have hsp1' : ((sp - 1) + 1).toNat = sp.toNat := by
    rw [BitVec.toNat_add, hsp1ToNat, show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  have hltO : (512#64 : BitVec 64).ult ((sp - 1) + 1) = false := by
    rw [BitVec.ult, hsp1']; exact decide_eq_false (by change ¬ 512 < sp.toNat; omega)
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGet; refine hGet0 _ _ ?_
    sym => fsteps_nogrp; ftactic =>
      rename_i mS1 hmS1
      have hmS1' := hSetPop bP mS1 (by framecalc using hmS1)
      sym => fsteps_nogrp; ftactic =>
        exact hJcont (stk.set (sp.toNat - 1) bP) (esRest ++ [bE]) mS1
          (by simp [hstkLen]) (by omega) (by simp [hdlLen]; omega)
          (by rw [v2ExprListSize_append]; simp [v2ExprListSize])
          (fun k hk _ _ => v2_stk_elems_set1 hstkLen hspPos hspLe hdlLen hRestElems hbL hbR k (hsp1'
            ▸ hk))
          hmS1'

private theorem v2_has_occ_push2_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {rt raw cur v1P v2P : BitVec 64} {sp : BitVec 64} {tag k0 k1 : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8}
    {H : LkHeapMap} {R : Bag} {ext : AllocMap} {cap : Nat}
    {stk : List (BitVec 64)} {esRest : List LkExpr} {v1E v2E : LkExpr}
    {F : Mem 64 → Prop} {mI : Mem 64}
    {Jbrk : Cont [i64, i32]} {Jcont : Cont [i64, i32]}
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hcCur : LkTwoZoneCtor H LkPersistMap.empty cur tag objs sc)
    (hlen4 : objs.length ≤ 4) (hk0 : k0 < objs.length) (hk1 : k1 < objs.length)
    (hv1Eq : objs[k0]'hk0 = v1P) (hv2Eq : objs[k1]'hk1 = v2P)
    (hstkLen : stk.length = 512) (hspPos : 0 < sp.toNat) (hspLe : sp.toNat ≤ 512)
    (hsp1ToNat : (sp - 1).toNat = sp.toNat - 1) (hdlLen : esRest.length = sp.toNat - 1)
    (hFloop : ∀ (stx : List (BitVec 64)) (mx : Mem 64),
      (array64 raw stx ⋆ (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext raw cap) ⋆
        region (raw + 4096#64) (cap - 4096) ⋆ F)) mx → LkLiveHeapInv rt H mx)
    (hmI : (array64 raw stk ⋆ (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext raw cap)
      ⋆
        region (raw + 4096#64) (cap - 4096) ⋆ F)) mI)
    (hRestElems : ∀ k (hk : k < sp.toNat - 1),
      LiveExprIn H (stk[k]'(by omega)) (esRest[k]'(by omega)) ∧
      HeapReach H (rcSupp R) (stk[k]'(by omega)))
    (hv1L : LiveExprIn H v1P v1E) (hv1R : HeapReach H (rcSupp R) v1P)
    (hv2L : LiveExprIn H v2P v2E) (hv2R : HeapReach H (rcSupp R) v2P)
    (hJbrk : Jbrk (sp - 1, 2#32, ()) mI)
    (hJcont : ∀ stk' es' m', stk'.length = 512 → ((sp - 1) + 2).toNat ≤ 512 →
      es'.length = ((sp - 1) + 2).toNat →
      v2ExprListSize es' = v2ExprListSize esRest + (lkExprSize v1E + lkExprSize v2E) →
      (∀ k (hk : k < ((sp - 1) + 2).toNat) (hkS : k < stk'.length) (hkE : k < es'.length),
        LiveExprIn H (stk'[k]'hkS) (es'[k]'hkE) ∧ HeapReach H (rcSupp R) (stk'[k]'hkS)) →
      (array64 raw stk' ⋆ (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext raw cap) ⋆
        region (raw + 4096#64) (cap - 4096) ⋆ F)) m' → Jcont ((sp - 1) + 2, 0#32, ()) m') :
    wp Γ Q X
      (.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var (sp - 1), Arg.imm 2,
        ()) }
        fun p => .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                         args := (Arg.var p.1, Arg.imm 512, ()) }
        fun p1 => .jnz (Arg.var p1.1) (.jump Jbrk (Arg.var (sp - 1), Arg.imm 2, ()))
          (.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var (sp - 1), Arg.imm 8,
            ()) }
            fun p2 => .let_ { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var raw, Arg.var p2.1, ()) }
            fun p3 => .call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get"
                (Arg.var cur, Arg.imm (BitVec.ofNat 32 k0), ())
              fun p4 => .store (Arg.var p4.1) (Arg.var p3.1)
                (.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var (sp - 1), Arg.imm 1, ()) }
                  fun p5 => .let_ { sig := [i64, i64], code := OpCode.mul i64,
                                    args := (Arg.var p5.1, Arg.imm 8, ()) }
                  fun p6 => .let_ { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var raw, Arg.var p6.1, ()) }
                  fun p7 => .call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get"
                      (Arg.var cur, Arg.imm (BitVec.ofNat 32 k1), ())
                    fun p8 => .store (Arg.var p8.1) (Arg.var p7.1)
                      (.let_ { sig := [i64, i64], code := OpCode.add i64,
                               args := (Arg.var (sp - 1), Arg.imm 2, ()) }
                        fun p9 => .jump Jcont (Arg.var p9.1, Arg.imm 0, ()))))) mI := by
  let Floop : Mem 64 → Prop :=
    LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext raw cap) ⋆
    region (raw + 4096#64) (cap - 4096) ⋆ F
  by_cases hovf : 512 < ((sp - 1) + 2).toNat
  · have hltO : (512#64 : BitVec 64).ult ((sp - 1) + 2) = true := by simpa [BitVec.ult] using hovf
    sym => fsteps_nogrp
  · have hltO : (512#64 : BitVec 64).ult ((sp - 1) + 2) = false :=
      Bool.eq_false_iff.mpr (by simpa [BitVec.ult] using hovf)
    have hsp2 : ((sp - 1) + 2).toNat = sp.toNat - 1 + 2 := by
      rw [BitVec.toNat_add, hsp1ToNat, show (2 : BitVec 64).toNat = 2 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hsp0Bv : BitVec.ofNat 64 (sp.toNat - 1) = sp - 1 := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, hsp1ToNat, Nat.mod_eq_of_lt (by omega)]
    have hsp1Bv : BitVec.ofNat 64 sp.toNat = (sp - 1) + 1 := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, BitVec.toNat_add, hsp1ToNat,
        show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]; omega
    have hliveI := hFloop stk mI hmI
    obtain ⟨mB0, hmW0, hSet0⟩ := v2_stk_write_cell hstkLen (by omega) hsp0Bv hmI
    clear hmI
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hGet
      refine v2_ctor_get_live hliveI hcCur hlen4 hk0 _ _ ?_
      rw [hv1Eq]
      sym => fsteps_nogrp; ftactic =>
        rename_i mS1 hmS1
        have hmS1' := hSet0 v1P mS1 (by framecalc using hmS1)
        have hliveS1 := hFloop _ mS1 hmS1'
        obtain ⟨mB1, hmW1, hSet1⟩ := v2_stk_write_cell (by simp [hstkLen]) (by omega) hsp1Bv hmS1'
        clear hmS1'
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hGet
          refine v2_ctor_get_live hliveS1 hcCur hlen4 hk1 _ _ ?_
          rw [hv2Eq]
          sym => fsteps_nogrp; ftactic =>
            rename_i mS2 hmS2
            have hmS2' := hSet1 v2P mS2 (by framecalc using hmS2)
            sym => fsteps_nogrp; ftactic =>
              exact hJcont ((stk.set (sp.toNat - 1) v1P).set sp.toNat v2P) (esRest ++ [v1E,
                v2E]) mS2
                (by simp [hstkLen]) (by omega) (by simp [hdlLen]; omega)
                (by rw [v2ExprListSize_append]; simp [v2ExprListSize])
                (fun k hk _ _ => v2_stk_elems_set2 hstkLen hspPos (by omega) hdlLen hRestElems
                  hv1L hv1R hv2L hv2R k (hsp2 ▸ hk)) hmS2'

private theorem v2_has_occ_push3_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {rt raw cur v1P v2P v3P : BitVec 64} {sp : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8}
    {H : LkHeapMap} {R : Bag} {ext : AllocMap} {cap : Nat}
    {stk : List (BitVec 64)} {esRest : List LkExpr} {v1E v2E v3E : LkExpr}
    {F : Mem 64 → Prop} {mI : Mem 64}
    {Jbrk : Cont [i64, i32]} {Jcont : Cont [i64, i32]}
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hcCur : LkTwoZoneCtor H LkPersistMap.empty cur tag objs sc)
    (hlen4 : objs.length ≤ 4) (hk1 : 1 < objs.length) (hk2 : 2 < objs.length) (hk3 : 3 <
      objs.length)
    (hv1Eq : objs[1]'hk1 = v1P) (hv2Eq : objs[2]'hk2 = v2P) (hv3Eq : objs[3]'hk3 = v3P)
    (hstkLen : stk.length = 512) (hspPos : 0 < sp.toNat) (hspLe : sp.toNat ≤ 512)
    (hsp1ToNat : (sp - 1).toNat = sp.toNat - 1) (hdlLen : esRest.length = sp.toNat - 1)
    (hFloop : ∀ (stx : List (BitVec 64)) (mx : Mem 64),
      (array64 raw stx ⋆ (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext raw cap) ⋆
        region (raw + 4096#64) (cap - 4096) ⋆ F)) mx → LkLiveHeapInv rt H mx)
    (hmI : (array64 raw stk ⋆ (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext raw cap)
      ⋆
        region (raw + 4096#64) (cap - 4096) ⋆ F)) mI)
    (hRestElems : ∀ k (hk : k < sp.toNat - 1),
      LiveExprIn H (stk[k]'(by omega)) (esRest[k]'(by omega)) ∧
      HeapReach H (rcSupp R) (stk[k]'(by omega)))
    (hv1L : LiveExprIn H v1P v1E) (hv1R : HeapReach H (rcSupp R) v1P)
    (hv2L : LiveExprIn H v2P v2E) (hv2R : HeapReach H (rcSupp R) v2P)
    (hv3L : LiveExprIn H v3P v3E) (hv3R : HeapReach H (rcSupp R) v3P)
    (hJbrk : Jbrk (sp - 1, 2#32, ()) mI)
    (hJcont : ∀ stk' es' m', stk'.length = 512 → ((sp - 1) + 3).toNat ≤ 512 →
      es'.length = ((sp - 1) + 3).toNat →
      v2ExprListSize es' = v2ExprListSize esRest + (lkExprSize v1E + lkExprSize v2E +
        lkExprSize v3E) →
      (∀ k (hk : k < ((sp - 1) + 3).toNat) (hkS : k < stk'.length) (hkE : k < es'.length),
        LiveExprIn H (stk'[k]'hkS) (es'[k]'hkE) ∧ HeapReach H (rcSupp R) (stk'[k]'hkS)) →
      (array64 raw stk' ⋆ (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext raw cap) ⋆
        region (raw + 4096#64) (cap - 4096) ⋆ F)) m' → Jcont ((sp - 1) + 3, 0#32, ()) m') :
    wp Γ Q X
      (.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var (sp - 1), Arg.imm 3,
        ()) }
        fun p => .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                         args := (Arg.var p.1, Arg.imm 512, ()) }
        fun p1 => .jnz (Arg.var p1.1) (.jump Jbrk (Arg.var (sp - 1), Arg.imm 2, ()))
          (.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var (sp - 1), Arg.imm 8,
            ()) }
            fun p2 => .let_ { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var raw, Arg.var p2.1, ()) }
            fun p3 => .call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get"
                (Arg.var cur, Arg.imm 1, ())
              fun p4 => .store (Arg.var p4.1) (Arg.var p3.1)
                (.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var (sp - 1), Arg.imm 1, ()) }
                  fun p5 => .let_ { sig := [i64, i64], code := OpCode.mul i64,
                                    args := (Arg.var p5.1, Arg.imm 8, ()) }
                  fun p6 => .let_ { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var raw, Arg.var p6.1, ()) }
                  fun p7 => .call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get"
                      (Arg.var cur, Arg.imm 2, ())
                    fun p8 => .store (Arg.var p8.1) (Arg.var p7.1)
                      (.let_ { sig := [i64, i64], code := OpCode.add i64,
                               args := (Arg.var (sp - 1), Arg.imm 2, ()) }
                        fun p9 => .let_ { sig := [i64, i64], code := OpCode.mul i64,
                                          args := (Arg.var p9.1, Arg.imm 8, ()) }
                        fun p10 => .let_ { sig := [i64, i64], code := OpCode.add i64,
                                           args := (Arg.var raw, Arg.var p10.1, ()) }
                        fun p11 => .call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get"
                            (Arg.var cur, Arg.imm 3, ())
                          fun p12 => .store (Arg.var p12.1) (Arg.var p11.1)
                            (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                     args := (Arg.var (sp - 1), Arg.imm 3, ()) }
                              fun p13 => .jump Jcont (Arg.var p13.1, Arg.imm 0, ())))))) mI := by
  by_cases hovf : 512 < ((sp - 1) + 3).toNat
  · have hltO : (512#64 : BitVec 64).ult ((sp - 1) + 3) = true := by simpa [BitVec.ult] using hovf
    sym => fsteps_nogrp
  · have hltO : (512#64 : BitVec 64).ult ((sp - 1) + 3) = false :=
      Bool.eq_false_iff.mpr (by simpa [BitVec.ult] using hovf)
    have hsp3 : ((sp - 1) + 3).toNat = sp.toNat - 1 + 3 := by
      rw [BitVec.toNat_add, hsp1ToNat, show (3 : BitVec 64).toNat = 3 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hsp0Bv : BitVec.ofNat 64 (sp.toNat - 1) = sp - 1 := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, hsp1ToNat, Nat.mod_eq_of_lt (by omega)]
    have hsp1Bv : BitVec.ofNat 64 sp.toNat = (sp - 1) + 1 := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, BitVec.toNat_add, hsp1ToNat,
        show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]; omega
    have hsp2Bv : BitVec.ofNat 64 (sp.toNat + 1) = (sp - 1) + 2 := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, BitVec.toNat_add, hsp1ToNat,
        show (2 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]; omega
    have hliveI := hFloop stk mI hmI
    obtain ⟨mB0, hmW0, hSet0⟩ := v2_stk_write_cell hstkLen (by omega) hsp0Bv hmI
    clear hmI
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hGet
      refine v2_ctor_get_live hliveI hcCur hlen4 hk1 _ _ ?_
      rw [hv1Eq]
      sym => fsteps_nogrp; ftactic =>
        rename_i mS1 hmS1
        have hmS1' := hSet0 v1P mS1 (by framecalc using hmS1)
        have hliveS1 := hFloop _ mS1 hmS1'
        obtain ⟨mB1, hmW1, hSet1⟩ := v2_stk_write_cell (by simp [hstkLen]) (by omega) hsp1Bv hmS1'
        clear hmS1'
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hGet
          refine v2_ctor_get_live hliveS1 hcCur hlen4 hk2 _ _ ?_
          rw [hv2Eq]
          sym => fsteps_nogrp; ftactic =>
            rename_i mS2 hmS2
            have hmS2' := hSet1 v2P mS2 (by framecalc using hmS2)
            have hliveS2 := hFloop _ mS2 hmS2'
            obtain ⟨mB2, hmW2, hSet2⟩ := v2_stk_write_cell (by simp [hstkLen]) (by
              omega) hsp2Bv hmS2'
            clear hmS2'
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hGet
              refine v2_ctor_get_live hliveS2 hcCur hlen4 hk3 _ _ ?_
              rw [hv3Eq]
              sym => fsteps_nogrp; ftactic =>
                rename_i mS3 hmS3
                have hmS3' := hSet2 v3P mS3 (by framecalc using hmS3)
                sym => fsteps_nogrp; ftactic =>
                  exact hJcont (((stk.set (sp.toNat - 1) v1P).set sp.toNat v2P).set (sp.toNat +
                    1) v3P)
                    (esRest ++ [v1E, v2E, v3E]) mS3 (by simp [hstkLen]) (by omega)
                    (by simp [hdlLen]; omega)
                    (by rw [v2ExprListSize_append]; simp [v2ExprListSize]; omega)
                    (fun k hk _ _ => v2_stk_elems_set3 hstkLen hspPos (by omega) hdlLen hRestElems
                      hv1L hv1R hv2L hv2R hv3L hv3R k (hsp3 ▸ hk)) hmS3'

theorem lk_v2_ind_has_occ_wp (Γ : Env)
    (hScal : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hNEq : Γ.Has "lk_name_eq" lkNameEqSpec) :
    ∀ xs m Q X, lkV2IndHasOccSpec xs m Q X → Func.wp Γ lk_v2_ind_has_occ.body xs m Q X := by
  dsimp [lk_v2_ind_has_occ]; rintro ⟨rt, pool, indNmP, e, ⟨⟩⟩ m0 Q X
    ⟨H, ext, R, indNm, eE, F, hinv, hFr, hnm, hnmR, he, heR, hm0, hQ⟩
  unfold Func.wp lk_v2_ind_has_occ_body
  have hlive0 : LkLiveHeapInv rt H m0 := lkTwoZoneExt_to_liveHeapInv hm0 hinv.1.2.2.2.2.2.1
  obtain ⟨heNe, heNs, _⟩ := v2_expr_ctor_fields hlive0 he
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hScal; dsimp only [vals, Arg.val, lkIsScalarSpec]
    rw [heNs]; simp only [Bool.false_eq_true, ↓reduceIte]
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val]
      refine lkTwoZoneExt_malloc_buf hm0 fun raw m1 hres => ?_
      rcases hres with ⟨rfl, hm1⟩ |
        ⟨cap, hrawNe, _, hcapGe, _, hcap16, _, hrawFit, hextNone, _, hm1⟩
      · sym => fsteps_nogrp; all_goals (ftactic => first | exact Or.inr (Or.inr rfl) | exact hm1)
      · have hcap4096 : 4096 ≤ cap := by
          have h4096 : ((512 : BitVec 64) <<< (3 : BitVec 64)).toNat = 4096 := by decide
          exact h4096 ▸ hcapGe
        clear hcapGe hcap16
        have hspReg := region_split_at (p := raw) (a := 4096) (b := cap) hcap4096 (by omega)
        rw [hspReg] at hm1
        obtain ⟨mBuf, mOth, huB, hdB, hmBuf, hmOth⟩ := sep_iff.mp (by fperm hm1 :
          (region raw 4096 ⋆ (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext raw cap)
            ⋆
            region (raw + 4096#64) (cap - 4096) ⋆ F)) m1)
        obtain ⟨stk0, hstk0Len, hmStk0⟩ := region_to_array64 512 (by decide) hmBuf
        let Floop : Mem 64 → Prop :=
          LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext raw cap) ⋆
          region (raw + 4096#64) (cap - 4096) ⋆ F
        have hFloopLive : ∀ stx mx, (array64 raw stx ⋆ Floop) mx → LkLiveHeapInv rt H mx :=
          fun _ _ hmx => lkTwoZoneExt_to_liveHeapInv (ext := AllocMap.insert ext raw cap)
            (F := array64 raw _ ⋆ region (raw + 4096#64) (cap - 4096) ⋆ F)
            (by dsimp only [Floop] at hmx; fperm hmx) hinv.1.2.2.2.2.2.1
        have hm1Arr : (array64 raw stk0 ⋆ Floop) m1 := by
          have t := sep_iff.mpr ⟨mBuf, mOth, huB, hdB, hmStk0, hmOth⟩; dsimp only [Floop]; fperm t
        obtain ⟨mR0, hmW0, hSet0⟩ :=
          v2_stk_write_cell hstk0Len (by decide) (idx := 0#64) rfl hm1Arr
        rw [show raw + 0#64 * 8#64 = raw from by simp] at hmW0 hSet0
        clear hm1 hm1Arr
        sym => fsteps_nogrp; ftactic =>
          rename_i m2 hm2
          have hm2Arr := hSet0 e m2 (by framecalc using hm2)
          let stk1 := stk0.set 0 e
          have hstk1Len : stk1.length = 512 := by simp [stk1, hstk0Len]
          refine wp_join_group (ts := [i64, i32])
            (fun (_, res, _) mF => (res = 0#32 ∨ res = 1#32 ∨ res = 2#32) ∧
              ∃ stkF, stkF.length = 512 ∧ (array64 raw stkF ⋆ Floop) mF)
            (fun _J (_, res, _) mF ⟨hresOk, stkF, hlenF, hmF⟩ => by
              dsimp only [Blocks.get]
              have hmRegF : (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext raw cap) ⋆
                  region raw cap ⋆ F) mF := by
                obtain ⟨mA, mB, huF, hdF, hmA, hmB⟩ := sep_iff.mp hmF
                have hregA : region raw 4096 mA := by
                  have h8 : 8 * stkF.length ≤ 2 ^ 64 := by rw [hlenF]; decide
                  simpa [hlenF] using array64_to_region h8 hmA
                have hmTmp : (region raw 4096 ⋆ region (raw + 4096#64) (cap - 4096) ⋆
                    LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext raw cap) ⋆
                      F) mF := by
                  have t := sep_iff.mpr ⟨mA, mB, huF, hdF, hregA, hmB⟩
                  dsimp only [Floop] at t; fperm t
                rw [← hspReg] at hmTmp; fperm hmTmp
              have hextErase : AllocMap.erase (AllocMap.insert ext raw cap) raw = ext := by
                funext q; by_cases hqr : q = raw
                · subst hqr; simp [AllocMap.erase, hextNone]
                · simp [AllocMap.erase, AllocMap.insert, hqr]
              apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
              refine lkTwoZoneExt_free_buf hrawNe (by omega)
                (AllocMap.insert_self ext raw cap) (hextErase.symm ▸ hFr) hmRegF fun mEnd hmEnd =>
                  ?_
              rw [hextErase] at hmEnd
              sym => fsteps_nogrp; all_goals (ftactic => first | exact hresOk | exact hmEnd))
            fun Jbrk hJbrk => ?_
          let inv : (BitVec 64 × List (BitVec 64) × List LkExpr) → Mem 64 → Prop :=
            fun ⟨sp, stk, es⟩ mI =>
              stk.length = 512 ∧ sp.toNat ≤ 512 ∧ es.length = sp.toNat ∧
              (∀ k (hk : k < sp.toNat) (hkS : k < stk.length) (hkE : k < es.length),
                LiveExprIn H (stk[k]'hkS) (es[k]'hkE) ∧ HeapReach H (rcSupp R) (stk[k]'hkS)) ∧
              (array64 raw stk ⋆ Floop) mI
          refine wp_while_record (ts := [i64]) (α := BitVec 64 × List (BitVec 64) × List LkExpr)
            (fun s => (s.1, ())) (fun s => v2ExprListSize s.2.2) (fun _ => True) inv emp
            (fun _L hL => hL (1#64, stk1, [eE]) m2 trivial (by
              rw [sep_emp]; refine ⟨hstk1Len, by decide, rfl, fun k hk hkS hkE => ?_, hm2Arr⟩
              have hk0 : k = 0 := by have h1 : (1#64 : BitVec 64).toNat = 1 := rfl; omega
              subst hk0; rw [show stk1[0]'hkS = e by simp [stk1]]; exact ⟨he, heR⟩))
            fun _L ⟨sp, stk, es⟩ mI _ hmI ih => ?_
          rw [sep_emp] at hmI; rcases hmI with ⟨hstkLen, hspLe, hesLen, hElems, hmI⟩
          dsimp only [Blocks.get]
          by_cases hspPos : 0 < sp.toNat
          · have hgt0 : (0#64 : BitVec 64).ult sp = true := by simpa [BitVec.ult] using hspPos
            have hsp1ToNat : (sp - 1).toNat = sp.toNat - 1 := by
              rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
                show (1 : BitVec 64).toNat = 1 from rfl]
            have hsp1Bv : BitVec.ofNat 64 (sp.toNat - 1) = sp - 1 := by
              apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, hsp1ToNat,
                Nat.mod_eq_of_lt (by omega)]
            have hesNe : es ≠ [] := fun h => by rw [h] at hesLen; simp at hesLen; omega
            let esRest := es.dropLast
            have hdlLen : esRest.length = sp.toNat - 1 := by simp [esRest, List.length_dropLast,
              hesLen]
            let curE := es.getLast hesNe
            have ⟨hcurLive, hcurR⟩ := hElems (sp.toNat - 1) (by omega) (by omega) (by omega)
            rw [show es[sp.toNat - 1]'(by omega) = curE by
              dsimp only [curE]; rw [List.getLast_eq_getElem]; congr 1; omega] at hcurLive
            have hszSplit : v2ExprListSize es = v2ExprListSize esRest + lkExprSize curE := by
              have hdropEq : es = esRest ++ [curE] := v2_list_dropLast_snoc hesNe
              calc v2ExprListSize es
                  = v2ExprListSize (esRest ++ [curE]) := congrArg v2ExprListSize hdropEq
                _ = v2ExprListSize esRest + lkExprSize curE := by
                    rw [v2ExprListSize_append]; simp [v2ExprListSize]
            have hszPos : 0 < lkExprSize curE := lkExprSize_pos curE
            let cur := stk[sp.toNat - 1]'(by omega)
            obtain ⟨mPopR, hmPop, hSetPop⟩ := v2_stk_write_cell hstkLen (by omega) hsp1Bv hmI
            have hliveI := hFloopLive stk mI hmI
            obtain ⟨hcurNe, hcurNs, tag, objs, sc, hcCur, htagLe11, hTagSp, hGetSp,
              hC4, hC5, hC67, hC8, hC10, hC11⟩ := v2_expr_ctor_fields hliveI hcurLive
            have hRestElems : ∀ k (hk : k < sp.toNat - 1),
                LiveExprIn H (stk[k]'(hstkLen.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hk
                  (Nat.sub_le _ 1)) hspLe))
                  (esRest[k]'(hdlLen.symm ▸ hk)) ∧
                HeapReach H (rcSupp R)
                  (stk[k]'(hstkLen.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hk (Nat.sub_le _
                    1)) hspLe)) := fun k hk => by
              have h1 : k < esRest.length := hdlLen.symm ▸ hk
              have h4 : k < sp.toNat := Nat.lt_of_lt_of_le hk (Nat.sub_le _ 1)
              have h2 : k < es.length := hesLen.symm ▸ h4
              have h3 : k < stk.length := hstkLen.symm ▸ Nat.lt_of_lt_of_le h4 hspLe
              rw [show esRest[k]'h1 = es[k]'h2 from List.getElem_dropLast h1]
              exact hElems k h4 h3 h2
            have hRestElemsBv : ∀ k (hk : k < (sp - 1).toNat) (hkS : k < stk.length)
                (hkE : k < esRest.length),
                LiveExprIn H (stk[k]'hkS) (esRest[k]'hkE) ∧
                HeapReach H (rcSupp R) (stk[k]'hkS) := fun k hk _ _ =>
              hRestElems k (hsp1ToNat ▸ hk)
            clear hElems
            have hmI_box : Unit → (array64 raw stk ⋆ Floop) mI := fun () => hmI
            clear hmI
            sym => fsteps_nogrp; ftactic =>
              have hmI := hmI_box ()
              apply wp_call_of_spec; apply hScal; dsimp only [vals, Arg.val, lkIsScalarSpec]
              rw [hcurNs]; simp only [Bool.false_eq_true, ↓reduceIte]
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hTag; refine hTagSp _ _ ?_
                clear hTagSp
                refine wp_join_group (ts := [i64, i32])
                  (fun (sp', _, _) m' => ∃ stk' es',
                    v2ExprListSize es' < v2ExprListSize es ∧
                    stk'.length = 512 ∧ sp'.toNat ≤ 512 ∧ es'.length = sp'.toNat ∧
                    (∀ k (hk : k < sp'.toNat) (hkS : k < stk'.length) (hkE : k < es'.length),
                      LiveExprIn H (stk'[k]'hkS) (es'[k]'hkE) ∧
                      HeapReach H (rcSupp R) (stk'[k]'hkS)) ∧
                    (array64 raw stk' ⋆ Floop) m')
                  (fun _J (sp', _, _) m' ⟨stk', es', hlt', hlen', hspLe', hesLen', hEl', hm'⟩ =>
                    ih (sp', stk', es') m' hlt' trivial
                      (by rw [sep_emp]; exact ⟨hlen', hspLe', hesLen', hEl', hm'⟩))
                  fun Jcont hJcont => ?_
                by_cases ht4 : tag = 4
                · subst ht4; obtain ⟨nmP, usP, nmV, hobs, hnmLive, hnmEdge⟩ := hC4 rfl
                  clear hC4 hC5 hC67 hC8 hC10 hC11
                  sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply hGet
                    refine hGetSp 0 (by rw [hobs]; simp) _ _ ?_
                    rw [show objs[0]'(by rw [hobs]; simp) = nmP by simp [hobs]]
                    sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply hNEq
                      refine v2HeapInv_name_eq_step hinv
                        (by dsimp only [Floop] at hmI; fperm hmI) hnmLive
                        (TwoZoneReach.step hcurR hnmEdge) hnm hnmR ?_
                      by_cases hEqN : (nmV == indNm) = true
                      · rw [hEqN]; simp only [↓reduceIte]
                        sym => fsteps; ftactic => exact ⟨Or.inr (Or.inl rfl), stk, hstkLen, hmI⟩
                      · rw [Bool.eq_false_iff.mpr hEqN]; simp only [Bool.false_eq_true, ↓reduceIte]
                        sym => fsteps; ftactic =>
                          exact ⟨stk, esRest, by omega, hstkLen, by rw [hsp1ToNat]; omega,
                            by rw [hsp1ToNat]; omega, hRestElemsBv, hmI⟩
                · by_cases ht5 : tag = 5
                  · subst ht5; obtain ⟨fP, aP, fE, aE, hobs, hfL, haL, hfEd, haEd, hszLt⟩ := hC5 rfl
                    clear hC4 hC5 hC67 hC8 hC10 hC11
                    sym => fsteps_nogrp; ftactic =>
                      refine wp_join_group (ts := [i64, i32]) _
                        (fun _ _ _ h => by dsimp only [Blocks.get]; exact hJcont _ _ h)
                        fun Jc1 hJc1 => ?_
                      sym => fstep; fstep; ftactic =>
                        exact v2_has_occ_push2_wp (objs := [fP, aP]) hGet (hobs ▸ hcCur)
                          (by simp) (k0 := 0) (k1 := 1) (by simp) (by simp) rfl rfl hstkLen hspPos
                          hspLe hsp1ToNat hdlLen hFloopLive hmI hRestElems hfL
                          (TwoZoneReach.step hcurR hfEd) haL (TwoZoneReach.step hcurR haEd)
                          (hJbrk _ _ ⟨Or.inr (Or.inr rfl), stk, hstkLen, hmI⟩)
                          fun stk' es' m' hl hsp' hes' hsz' hEl' hm' =>
                            hJc1 _ _ ⟨stk', es', by omega, hl, hsp', hes', hEl', hm'⟩
                  · by_cases ht67 : tag = 6 ∨ tag = 7
                    · obtain ⟨nP, dP, bP, dE, bE, hobs, hdL, hbL, hdEd, hbEd, hszLt⟩ := hC67 ht67
                      clear hC4 hC5 hC67 hC8 hC10 hC11
                      have hne4 : BitVec.ofNat 32 tag ≠ 4#32 := by
                        rcases ht67 with rfl | rfl <;> decide
                      have hne5 : BitVec.ofNat 32 tag ≠ 5#32 := by
                        rcases ht67 with rfl | rfl <;> decide
                      sym => fsteps_nogrp; ftactic =>
                        refine wp_join_group (ts := [i64, i32]) _
                          (fun _ _ _ h => by dsimp only [Blocks.get]; exact hJcont _ _ h)
                          fun Jc1 hJc1 => ?_
                        sym => fsteps_nogrp; ftactic =>
                          refine wp_join_group (ts := [i64, i32]) _
                            (fun _ _ _ h => by dsimp only [Blocks.get]; exact hJc1 _ _ h)
                            fun Jc2 hJc2 => ?_
                          refine wp_join_group (ts := []) (fun _ m => m = mI)
                            (fun _ _ m hmEq => by
                              subst hmEq; dsimp only [Blocks.get]
                              exact v2_has_occ_push2_wp (objs := [nP, dP, bP]) hGet
                                (hobs ▸ hcCur) (by simp) (k0 := 1) (k1 := 2) (by simp) (by simp)
                                rfl rfl hstkLen hspPos hspLe hsp1ToNat hdlLen hFloopLive hmI
                                hRestElems hdL (TwoZoneReach.step hcurR hdEd) hbL
                                (TwoZoneReach.step hcurR hbEd)
                                (hJbrk _ _ ⟨Or.inr (Or.inr rfl), stk, hstkLen, hmI⟩)
                                fun stk' es' m' hl hsp' hes' hsz' hEl' hm' =>
                                  hJc2 _ _ ⟨stk', es', by omega, hl, hsp', hes', hEl', hm'⟩)
                            fun J67 hJ67 => ?_
                          rcases ht67 with rfl | rfl
                          · sym => fsteps_nogrp; ftactic => exact rfl
                          · sym => fsteps_nogrp; ftactic => exact rfl
                    · by_cases ht8 : tag = 8
                      · subst ht8
                        obtain ⟨nP, tP, vP, bP, tE, vE, bE, hobs, htL, hvL, hbL,
                          htEd, hvEd, hbEd, hszLt⟩ := hC8 rfl
                        clear hC4 hC5 hC67 hC8 hC10 hC11
                        sym => fsteps_nogrp; ftactic =>
                          refine wp_join_group (ts := [i64, i32]) _
                            (fun _ _ _ h => by dsimp only [Blocks.get]; exact hJcont _ _ h)
                            fun Jc1 hJc1 => ?_
                          sym => fsteps_nogrp; ftactic =>
                            refine wp_join_group (ts := [i64, i32]) _
                              (fun _ _ _ h => by dsimp only [Blocks.get]; exact hJc1 _ _ h)
                              fun Jc2 hJc2 => ?_
                            refine wp_join_group (ts := []) (fun _ _ => False)
                              (fun _ _ _ h => False.elim h) fun _ _ => ?_
                            sym => fsteps_nogrp; ftactic =>
                              refine wp_join_group (ts := [i64, i32]) _
                                (fun _ _ _ h => by dsimp only [Blocks.get]; exact hJc2 _ _ h)
                                fun Jc3 hJc3 => ?_
                              sym => fstep; fstep; ftactic =>
                                exact v2_has_occ_push3_wp (objs := [nP, tP, vP, bP]) hGet
                                  (hobs ▸ hcCur) (by simp) (by simp) (by simp) (by simp)
                                  rfl rfl rfl hstkLen hspPos hspLe hsp1ToNat hdlLen hFloopLive hmI
                                  hRestElems htL (TwoZoneReach.step hcurR htEd)
                                  hvL (TwoZoneReach.step hcurR hvEd)
                                  hbL (TwoZoneReach.step hcurR hbEd)
                                  (hJbrk _ _ ⟨Or.inr (Or.inr rfl), stk, hstkLen, hmI⟩)
                                  fun stk' es' m' hl hsp' hes' hsz' hEl' hm' =>
                                    hJc3 _ _ ⟨stk', es', by omega, hl, hsp', hes', hEl', hm'⟩
                      · by_cases ht10 : tag = 10
                        · subst ht10; obtain ⟨mdP, bP, bE, hobs, hbL, hbEd, hszLt⟩ := hC10 rfl
                          clear hC4 hC5 hC67 hC8 hC10 hC11
                          sym => fsteps_nogrp; ftactic =>
                            refine wp_join_group (ts := [i64, i32]) _
                              (fun _ _ _ h => by dsimp only [Blocks.get]; exact hJcont _ _ h)
                              fun Jc1 hJc1 => ?_
                            sym => fsteps_nogrp; ftactic =>
                              refine wp_join_group (ts := [i64, i32]) _
                                (fun _ _ _ h => by dsimp only [Blocks.get]; exact hJc1 _ _ h)
                                fun Jc2 hJc2 => ?_
                              refine wp_join_group (ts := []) (fun _ _ => False)
                                (fun _ _ _ h => False.elim h) fun _ _ => ?_
                              sym => fsteps_nogrp; ftactic =>
                                refine wp_join_group (ts := [i64, i32]) _
                                  (fun _ _ _ h => by dsimp only [Blocks.get]; exact hJc2 _ _ h)
                                  fun Jc3 hJc3 => ?_
                                sym => fsteps_nogrp; ftactic =>
                                  refine wp_join_group (ts := [i64, i32]) _
                                    (fun _ _ _ h => by dsimp only [Blocks.get]; exact hJc3 _ _ h)
                                    fun Jc4 hJc4 => ?_
                                  sym => fstep; fstep; ftactic =>
                                    exact v2_has_occ_push1_wp hGet hstkLen hspPos hspLe hsp1ToNat
                                      hdlLen
                                      (k0 := 1) (fun Q' X' hq => hGetSp 1 (by rw [hobs]; simp) Q' X'
                                        (by rw [show objs[1]'(by rw [hobs]; simp) = bP by
                                          simp [hobs]]; exact hq))
                                      ⟨mPopR, hmPop, hSetPop⟩ hRestElems hbL (TwoZoneReach.step
                                        hcurR hbEd)
                                      fun stk' es' m' hl hsp' hes' hsz' hEl' hm' =>
                                        hJc4 _ _ ⟨stk', es', by omega, hl, hsp', hes', hEl', hm'⟩
                        · by_cases ht11 : tag = 11
                          · subst ht11; obtain ⟨sP, iP, bP, bE, hobs, hbL, hbEd, hszLt⟩ := hC11 rfl
                            clear hC4 hC5 hC67 hC8 hC10 hC11
                            sym => fsteps_nogrp; ftactic =>
                              refine wp_join_group (ts := [i64, i32]) _
                                (fun _ _ _ h => by dsimp only [Blocks.get]; exact hJcont _ _ h)
                                fun Jc1 hJc1 => ?_
                              sym => fsteps_nogrp; ftactic =>
                                refine wp_join_group (ts := [i64, i32]) _
                                  (fun _ _ _ h => by dsimp only [Blocks.get]; exact hJc1 _ _ h)
                                  fun Jc2 hJc2 => ?_
                                refine wp_join_group (ts := []) (fun _ _ => False)
                                  (fun _ _ _ h => False.elim h) fun _ _ => ?_
                                sym => fsteps_nogrp; ftactic =>
                                  refine wp_join_group (ts := [i64, i32]) _
                                    (fun _ _ _ h => by dsimp only [Blocks.get]; exact hJc2 _ _ h)
                                    fun Jc3 hJc3 => ?_
                                  sym => fsteps_nogrp; ftactic =>
                                    refine wp_join_group (ts := [i64, i32]) _
                                      (fun _ _ _ h => by dsimp only [Blocks.get]; exact hJc3 _ _ h)
                                      fun Jc4 hJc4 => ?_
                                    sym => fsteps_nogrp; ftactic =>
                                      refine wp_join_group (ts := [i64, i32]) _
                                        (fun _ _ _ h => by
                                          dsimp only [Blocks.get]; exact hJc4 _ _ h)
                                        fun Jc5 hJc5 => ?_
                                      sym => fstep; fstep; ftactic =>
                                        exact v2_has_occ_push1_wp hGet hstkLen hspPos hspLe
                                          hsp1ToNat hdlLen
                                          (k0 := 2) (fun Q' X' hq => hGetSp 2 (by
                                            rw [hobs]; simp) Q' X'
                                            (by rw [show objs[2]'(by rw [hobs]; simp) = bP by
                                              simp [hobs]]; exact hq))
                                          ⟨mPopR, hmPop, hSetPop⟩ hRestElems hbL (TwoZoneReach.step
                                            hcurR hbEd)
                                          fun stk' es' m' hl hsp' hes' hsz' hEl' hm' =>
                                            hJc5 _ _ ⟨stk', es', by
                                              omega, hl, hsp', hes', hEl', hm'⟩
                          · clear hC4 hC5 hC67 hC8 hC10 hC11
                            have hneAll :
                                BitVec.ofNat 32 tag ≠ 4#32 ∧ BitVec.ofNat 32 tag ≠ 5#32 ∧
                                BitVec.ofNat 32 tag ≠ 6#32 ∧ BitVec.ofNat 32 tag ≠ 7#32 ∧
                                BitVec.ofNat 32 tag ≠ 8#32 ∧ BitVec.ofNat 32 tag ≠ 10#32 ∧
                                BitVec.ofNat 32 tag ≠ 11#32 := by
                              have h6 : tag ≠ 6 := fun h => ht67 (Or.inl h)
                              have h7 : tag ≠ 7 := fun h => ht67 (Or.inr h)
                              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                                (intro heq; have := congrArg BitVec.toNat heq;
                                 simp [BitVec.toNat_ofNat] at this; omega)
                            sym => fsteps; ftactic =>
                              exact ⟨stk, esRest, by omega, hstkLen, by rw [hsp1ToNat]; omega,
                                by rw [hsp1ToNat]; omega, hRestElemsBv, hmI⟩
          · have hgt0 : (0#64 : BitVec 64).ult sp = false :=
              Bool.eq_false_iff.mpr (by simpa [BitVec.ult] using hspPos)
            sym => fsteps; ftactic =>
              exact ⟨Or.inl rfl, stk, hstkLen, hmI⟩

/-- Reachability-closure witness for `HeapReach H S`. -/
theorem v2Step {H : LkHeapMap} {S : BitVec 64 → Prop} :
    ∀ p q, TwoZoneReach H LkPersistMap.empty S p →
      TwoZoneEdge H LkPersistMap.empty p q → TwoZoneReach H LkPersistMap.empty S q :=
  fun _ _ hx he => TwoZoneReach.step hx he

/-- Monotonicity of `HeapReach` along `LkHeapLeOn (HeapReach H S) H H'`. -/
theorem v2RMono {H H' : LkHeapMap} {S : BitVec 64 → Prop} {p : BitVec 64}
    (hle : LkHeapLeOn (HeapReach H S) H H') (hp : HeapReach H S p) : HeapReach H' S p :=
  UnivMpzBoundLeBase.heapReach_mono_leOn_sub v2Step hle (fun _ h => TwoZoneReach.root h) _ hp

#assert_std3 v2Step
#assert_std3 v2RMono
#assert_std3 lk_sf_v2_tc_err_to_ad_err_wp
#assert_std3 lk_sf_v2_sync_ctx_env_wp
#assert_std3 lkSfV2AllocTcSpec
#assert_std3 lk_sf_v2_alloc_tc_wp
#assert_std3 lk_sf_v2_free_tc_wp
#assert_std3 lkV2IndNameInListSpec
#assert_std3 lkV2IndNameInListSpec_mono
#assert_std3 lk_v2_ind_name_in_list_wp
#assert_std3 lkV2IndCheckDupLparamsSpec
#assert_std3 lkV2IndCheckDupLparamsSpec_mono
#assert_std3 lk_v2_ind_check_dup_lparams_wp
#assert_std3 lkV2IndCheckNoMvarFvarSpec
#assert_std3 lkV2IndCheckNoMvarFvarSpec_mono
#assert_std3 lk_v2_ind_check_no_mvar_fvar_wp
#assert_std3 array64_split_idx
#assert_std3 v2_extFramed_array64_len
#assert_std3 lkV2IndDecArrSpec
#assert_std3 lkV2IndDecArrSpec_mono
#assert_std3 lk_v2_ind_dec_arr_wp
#assert_std3 lkV2IndMkShortStrSpec
#assert_std3 lkV2IndMkShortStrSpec_mono
#assert_std3 lk_v2_ind_mk_short_str_wp
#assert_std3 lkV2IndMkShortNameSpec
#assert_std3 lkV2IndMkShortNameSpec_mono
#assert_std3 lk_v2_ind_mk_short_name_wp
#assert_std3 lkV2IndMkAppNSpec
#assert_std3 lkV2IndMkAppNSpec_mono
#assert_std3 lk_v2_ind_mk_app_n_wp
#assert_std3 lkV2IndHasOccSpec
#assert_std3 lkV2IndHasOccSpec_mono
#assert_std3 lk_v2_ind_has_occ_wp

end

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeBase
