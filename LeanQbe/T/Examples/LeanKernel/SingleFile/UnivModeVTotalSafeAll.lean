/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeCoreVm
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolicyEnforceWpArena
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Mode-V Total Safety Capstone: `lk_sf_mode_v_cb`, `lk_tc_accel_dispatch`, & Arena Bridge
(`SingleFile/UnivModeVTotalSafeAll`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` custom axioms,
`0` `unsafe`, `0` `maxHeartbeats`) Wave-E5 (`hSafe-B`) Mode-V total-safety capstone:

1. **Complete Zero-Mock `sfCanonΓplain` Lifter for `lk_sf_mode_v_cb`:**
   - Lifts `lk_sf_mode_v_run_jit`, `lk_sf_mode_v_exec`, `lk_sf_mode_v_cb_gates`, and
     **`lk_sf_mode_v_cb`** directly into `sfCanonΓplain`, wired to REAL compiled
     `lk_ro_recognize_wp_trigger`, REAL compiled `lk_sf_check_expr_std3`
     (`lkSfCheckExprStd3RoSpec`),
     REAL compiled `lk_sf_verify_env_pinned`, REAL `lk_cpp0_mk_{res_ok_pair,prod_nat_nat}_expr`, and
     REAL `lk_sf_corevm_exec_cb` (`UnivModeVTotalSafeCoreVm`) via `sfCoreVmCodeSpec` (`0` mocks!).
2. **Disjoint-Hooks Total No-UB Safety of `lk_sf_mode_v_run_jit` & `lk_sf_mode_v_cb`:**
   - `lkSfModeVRunJit_decode_total_safe`, `lkSfModeVCb_total_safe`, and
     `lkSfModeVCb_satisfies_accelCbTotalSafe` operate over split **`lkDecodeModeVBlkBodyInv`**
     (`blk + 0..400` + `univPinArrayMem pins pes`, strictly disjoint from `lkAccelHooksMem
     (blk + 400#64)` held with `inHook = 1#32`), directly discharging Gates 1/2/3 over
     `lkDecodeModel.inv` and isolating ONLY `SfModeVCheckProofSafe` (`lk_sf_mode_v_check_proof`)!
3. **Live-Path `lk_tc_accel_dispatch` & Split-Body `SfDeclStepTotalSafe` + Arena Capstones:**
   - `lkTcAccelDispatch_modeV_total_safe`: discharges `LiveAccelWp.lkTcAccelDispatchSpec Ψ`
     end-to-end
     (Plain `hooks = 0#64`, disabled/re-entrant, scalar/non-App/non-ground rejection, AND live
     `c0_mheap_malloc(96)` → `lk_cpp0_try_reduce_accel_gated` consuming `SfModeVAccelCbTotalSafe` →
     `c0_mheap_free(96)` → `lk_tc_set_err`, restoring `inHook = 0#32`).
   - `sfDeclStepTotalSafe_modeV_of_plain_and_hook` & concrete inhabitation
     **`sfDeclStepTotalSafe_nvPosModeV_safeInv`** on `nvPosModeVDeclStepSpec rcOut` over
     `sfSafeEnvInv` + `sfSafeMvTcInv` (actively syncing `mvEnv := envRaw` via
     `lkDecodeModeVBlkBodyInv_sync_mvEnv`!).
   - Concrete-invariant Mode-V arena total-safety capstones (`domChecked`, `sfCanonΓWithNb`, and
     `#[bs_kissat, mv_kissat]` zero-hyp!).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeAll

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native LeanQbe.T.NatBytesCore
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.MpzBridge Runtime.Spec Runtime.ProofsLeanObj
open Core.Spec Core.Expr Core.ExprMap
open Env.Spec Env.ProofsEnv Env.DeclCicBridge
open LeanKernel.Spec Spec.Model Spec.TcEnvMetaCastCore
open TypeChecker.AccelHook TypeChecker.LocalCtx TypeChecker.LocalCtxProofs
open TypeChecker.State TypeChecker.Spec TypeChecker.Proofs TypeChecker.EngineProofs
open TypeChecker.EngineWpState TypeChecker.LiveAccelWp
open Accel Accel.CoreVM Accel.Hook.Codec Accel.Hook.EnvPinned Accel.Hook.Dispatch
open Accel.Hook.Spec Accel.Hook.Cert Accel.Hook.ProofGateSpec
open Accel.Hook.DispatchWp Accel.Hook.DispatchWpCert Accel.Qbe3WpKernelSound
open Decode Kernel Wp Wp2 ByteSemBridge KissatWitness
open FullWpEmbed FullWpCanon FullWpBadHdr FullWpL1Check FullWpPlain FullWpL2Api
open NativeBinCb NativeBinWpCore NativeBinWp NativeBinMulti
open UnivHeapDen UnivCanonAxiomsWpBase UnivAddDeclIndWpBase UnivAddDeclIndWp
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp6 UnivDecodeHelpersWp7
open UnivDecodeHelpersWp8 UnivDecodeHelpersWp9
open UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps UnivDecodeBridgeWpSpecs UnivDecodeBridgeWp
open UnivSingleFileDeclLoop UnivSingleFileTopWp UnivSingleFileModeVWp
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaDriverWpPlain UnivArenaDriverWpModeV
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop UnivArenaTotalSafetyWpAll
open UnivPolicyEnforceWpBase UnivPolicyEnforceWpAll UnivPolicyEnforceWpArena
open UnivModeVTotalSafeBase UnivModeVTotalSafeRo UnivModeVTotalSafeGates UnivModeVTotalSafeCb
open UnivModeVTotalSafeCoreVm
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivModeVTotalSafeAll leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1b sfCanonΓ2 sfCanonΓ3aPre sfCanonΓ3a
  sfCanonΓ3bPre sfCanonΓ sfCanonΓplain sfNativeBinPlainΓ sfCanonΓ1bWithNb sfCanonΓ2WithNb
  sfCanonΓ3aPreWithNb sfCanonΓ3aWithNb sfCanonΓ3bPreWithNb sfCanonΓWithNb
  sfCanonΓ1bPlain sfCanonΓ2Plain sfCanonΓSyncPlain


/-! ## 2. Complete Zero-Mock `sfCanonΓplain` Lifter for `lk_sf_mode_v_cb` -/

private theorem mvAll_roRecognizeWpTriggerSpec_mono : SpecMono lkRoRecognizeWpTriggerSpec :=
  fun _ _ _ _ _ _ ⟨mr, ex, rO, eO, tK, tP, tPr, tIn, tSc, tFu, tPf, R, h1, h2, h3, h4, hm, hk⟩ hi =>
    ⟨mr, ex, rO, eO, tK, tP, tPr, tIn, tSc, tFu, tPf, R, h1, h2, h3, h4, hm,
      fun rc a b c d e f m' htr hm' => hi _ _ (hk rc a b c d e f m' htr hm')⟩

private theorem mvAll_decObjSpec_mono : SpecMono (lkDecObjSpec lkDecodeModel) :=
  fun _ _ _ _ _ _ ⟨st, rest, R, hm, hk⟩ hi =>
    ⟨st, rest, R, hm, fun r st' ex m' hp hm' => hi _ _ (hk r st' ex m' hp hm')⟩

private theorem mvAll_propOom_mono {wctx : BitVec 64} {err : BitVec 32} {m : Mem 64}
    {k1 k2 : Mem 64 → Prop} (h : sfPropOomToWctx wctx err m k1) (hi : ∀ m', k1 m' → k2 m') :
    sfPropOomToWctx wctx err m k2 := by
  dsimp only [sfPropOomToWctx] at h ⊢
  by_cases h15 : err = 15#32
  · rw [ite_eq_left h15] at h ⊢; rcases h with ⟨old, R, hm, hk⟩
    exact ⟨old, R, hm, fun m' hm' => hi m' (hk m' hm')⟩
  · rw [ite_eq_right h15] at h ⊢; exact hi m h

public section

theorem lkSfModeVRunJitSpec_mono {Ψ : CodeSpecEnv} {S_dec : Spec [i64, i64] [i32]}
    {S_mkRes : Spec [i64, i64, i64, i64, i64] [i64]} {S_mkProd : Spec [i64, i64, i64, i64] [i64]}
    (hPsiM : ∀ p a b xs m P1 P2 E1 E2, (∀ r m', P1 r m' → P2 r m') →
      (∀ g c y m', E1 g c y m' → E2 g c y m') → Ψ p a b xs m P1 E1 → Ψ p a b xs m P2 E2)
    (hDeM : SpecMono S_dec) (hMrM : SpecMono S_mkRes)
    (hMpM : SpecMono S_mkProd) : SpecMono (lkSfModeVRunJitSpec Ψ S_dec S_mkRes S_mkProd) := by
  rintro ⟨rt, wctx, cbCtx, kind, ⟨⟩⟩ m Q1 Q2 _ _ ⟨trBuf, pN, iN, sL, jf, a1, a2, Rj, hmj, hPsi⟩ hi
  refine ⟨trBuf, pN, iN, sL, jf, a1, a2, Rj, hmj, fun m1 hm1 =>
    hPsiM jf _ _ _ m1 _ _ _ _ (fun ⟨ok, ⟨⟩⟩ m2 ⟨rcN, bufN, Rk, hmk, hk3⟩ =>
      ⟨rcN, bufN, Rk, hmk, fun m3 hm3 => ?_⟩) (fun _ _ _ _ h => h) (hPsi m1 hm1)⟩
  have h3 := hk3 m3 hm3
  by_cases hjf : ok = 0#32 ∨ rcN = 0#64 ∨ bufN = 0#64
  · rw [ite_eq_left hjf] at h3 ⊢
    by_cases hrc : rcN ≠ 0#64
    · rw [ite_eq_left hrc] at h3 ⊢
      refine hDeM _ _ _ _ _ _ h3 fun _ mA hA => ?_
      dsimp only at hA ⊢
      by_cases hbf : bufN ≠ 0#64
      · rw [ite_eq_left hbf] at hA ⊢; exact hDeM _ _ _ _ _ _ hA fun _ mF => hi _ mF
      · rw [ite_eq_right hbf] at hA ⊢; exact hi _ _ hA
    · rw [ite_eq_right hrc] at h3 ⊢
      by_cases hbf : bufN ≠ 0#64
      · rw [ite_eq_left hbf] at h3 ⊢; exact hDeM _ _ _ _ _ _ h3 fun _ mF => hi _ mF
      · rw [ite_eq_right hbf] at h3 ⊢; exact hi _ _ h3
  · rw [ite_eq_right hjf] at h3 ⊢
    have hkOut : ∀ (r : Tup Val [i64]) (m4 : Mem 64),
        (if r.1 = 0#64 then sfPropOomToWctx wctx 15#32 m4 fun m5 => Q1 (0#64, ()) m5
         else Q1 (r.1, ()) m4) →
        (if r.1 = 0#64 then sfPropOomToWctx wctx 15#32 m4 fun m5 => Q2 (0#64, ()) m5
         else Q2 (r.1, ()) m4) := by
      rintro ⟨oE, ⟨⟩⟩ m4 h4; dsimp only at h4 ⊢
      by_cases ho : oE = 0#64
      · rw [ite_eq_left ho] at h4 ⊢; exact mvAll_propOom_mono h4 fun m5 => hi _ m5
      · rw [ite_eq_right ho] at h4 ⊢; exact hi _ _ h4
    by_cases hk2 : kind = 2#32
    · rw [ite_eq_left hk2] at h3 ⊢; rcases h3 with ⟨rH, pH, Rh, hmh, hMr⟩
      exact ⟨rH, pH, Rh, hmh, hMrM _ _ _ _ _ _ hMr hkOut⟩
    · rw [ite_eq_right hk2] at h3 ⊢; rcases h3 with ⟨pH, Rh, hmh, hMp⟩
      exact ⟨pH, Rh, hmh, hMpM _ _ _ _ _ _ hMp hkOut⟩

theorem lkSfModeVExecSpec_mono {S_chkPrf : Spec [i64, i64, i64] [i32]}
    {S_runJit : Spec [i64, i64, i64, i32] [i64]}
    (hCpM : SpecMono S_chkPrf) (hRjM : SpecMono S_runJit) :
    SpecMono (lkSfModeVExecSpec S_chkPrf S_runJit) := by
  rintro ⟨rt, wctx, cbCtx, kind, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  refine hCpM _ _ _ _ _ _ h fun ⟨ok, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases hok : ok = 0#32; · rw [ite_eq_left hok] at h1 ⊢; exact hi _ _ h1
  · rw [ite_eq_right hok] at h1 ⊢; exact hRjM _ _ _ _ _ _ h1 hi

theorem lkSfModeVCbGatesSpec_mono {S_std3 : Spec [i64, i64, i64] [i32]}
    {S_pin : Spec [i64, i64, i64, i64] [i32]} {S_exec : Spec [i64, i64, i64, i32] [i64]}
    (hStM : SpecMono S_std3) (hPnM : SpecMono S_pin) (hExM : SpecMono S_exec) :
    SpecMono (lkSfModeVCbGatesSpec S_std3 S_pin S_exec) := by
  rintro ⟨rt, wctx, cbCtx, kind, ⟨⟩⟩ m Q1 Q2 _ _ ⟨env, hCfg, trBuf, proofE, R0, hm0, hStd⟩ hi
  refine ⟨env, hCfg, trBuf, proofE, R0, hm0, hStM _ _ _ _ _ _ hStd fun ⟨sOk, ⟨⟩⟩ m1 h1 => ?_⟩
  dsimp only at h1 ⊢
  by_cases hso : sOk = 0#32; · rw [ite_eq_left hso] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right hso] at h1 ⊢; rcases h1 with ⟨pins, np, R1, hm1, hPin⟩
  refine ⟨pins, np, R1, hm1, hPnM _ _ _ _ _ _ hPin fun ⟨pOk, ⟨⟩⟩ m2 h2 => ?_⟩
  dsimp only at h2 ⊢
  by_cases hpo : pOk = 0#32; · rw [ite_eq_left hpo] at h2 ⊢; exact hi _ _ h2
  · rw [ite_eq_right hpo] at h2 ⊢; exact hExM _ _ _ _ _ _ h2 hi

/-- **Zero-Mock `sfCanonΓplain` Lifter for `lk_sf_mode_v_cb` (`0` Mocks on Gates/JIT/Ctors):**
lifts `lk_sf_mode_v_run_jit`, `lk_sf_mode_v_exec`, `lk_sf_mode_v_cb_gates`, and `lk_sf_mode_v_cb`
directly into `sfCanonΓplain`, wired to REAL `lk_ro_recognize_wp_trigger`, REAL `SF-E2c`
`lk_sf_check_expr_std3`, REAL `lk_sf_verify_env_pinned`, REAL `lk_sf_corevm_exec_cb` via
`sfCoreVmCodeSpec`, and REAL `lk_cpp0_mk_{res_ok_pair,prod_nat_nat}_expr`! -/
theorem sfCanonΓplain_has_mode_v_cb_full {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {S_chkPrf : Spec [i64, i64, i64] [i32]} (hCpM : SpecMono S_chkPrf)
    (hChkPrf : (foldFnEnv ro (sfCoreVmCodeSpec (sfCanonΓL1 L1Mod) ro)
      (sfCanonΓSyncPlain L1Mod L2PlainMod semL2Plain ro)
      [lk_sf_mk_cs_app3, lk_sf_mk_expected_cs_type, lk_sf_mode_v_check_proof]).Has
      "lk_sf_mode_v_check_proof" S_chkPrf) :
    (sfCanonΓplain L1Mod L2PlainMod semL2Plain ro).Has "lk_sf_mode_v_cb"
      (lkSfModeVCbSpec lkRoRecognizeWpTriggerSpec
        (lkSfModeVCbGatesSpec lkSfCheckExprStd3RoSpec lkSfVerifyEnvPinnedRealSpec
          (lkSfModeVExecSpec S_chkPrf
            (lkSfModeVRunJitSpec (sfCoreVmCodeSpec (sfCanonΓL1 L1Mod) ro)
              (lkDecObjSpec lkDecodeModel) lkDecMkResOkSpec lkDecMkProdSpec)))) := by
  let Γs := sfCanonΓSyncPlain L1Mod L2PlainMod semL2Plain ro
  let Ψ := sfCoreVmCodeSpec (sfCanonΓL1 L1Mod) ro
  have hxb : EnvXFree Γs := by
    dsimp only [Γs]; unfold sfCanonΓSyncPlain; exact foldFnEnv_xFree _ _ _ _
  have hL1ToS : ∀ {g a b} {S : Spec a b}, (sfCanonΓL1 lkSfRtLiveMod ro).Has g S →
      g ∉ lkSfModeVSrc_fns.map Fn.name → Γs.Has g S := by
    intro g a b S h hnin xs m Q X hs
    have h1 := sfCanonΓplain_of_L1 deps ro hL1Le h xs m Q X hs
    unfold sfCanonΓplain at h1; rw [foldFnEnv_eq_of_not_mem hnin] at h1
    exact hxb g a b xs m Q _ X h1
  have hRecogS : Γs.Has "lk_ro_recognize_wp_trigger" lkRoRecognizeWpTriggerSpec :=
    hL1ToS (fun xs m Q X hs => sfCanonΓL1_embeds_wpHook ro hndRt lk_ro_recognize_wp_trigger
      (by simp [lkWpHookMod, lkHookDispatchWp_fns]) (by t_kernel_rfl) xs m Q X X
      (Env.Sat.has_of_noExit_false lkWpHookFullEnv_sat
        (by
          show (⟨"lk_ro_recognize_wp_trigger", [i64, i64, i64, i64], [i32],
            lkRoRecognizeWpTriggerSpec, false⟩ : SpecEntry) ∈ lkWpHookFullSpecs
          simp [lkWpHookFullSpecs, lkHookDispatchWpSpecs]) rfl xs m Q X hs))
      (by decide)
  have hStd3S : Γs.Has "lk_sf_check_expr_std3" lkSfCheckExprStd3RoSpec :=
    hL1ToS (sfCanonΓL1_has_check_expr_std3_ro ro hndRt) (by decide)
  have hPinS : Γs.Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec :=
    hL1ToS (sfCanonΓL1_has_verify_env_pinned ro hndRt) (by decide)
  have hDecS : Γs.Has "lk_dec" (lkDecObjSpec lkDecodeModel) :=
    hL1ToS (sfCanonΓL1_has_dec_obj ro hndRt) (by decide)
  have hMkResS : Γs.Has "lk_cpp0_mk_res_ok_pair_expr" lkDecMkResOkSpec :=
    sfCanonΓSyncPlain_of_1bPlain deps ro (by decide)
      (sfCanonΓ1b_has_mk_res_ok false ro hL1Le hndRt) (by decide)
  have hMkProdS : Γs.Has "lk_cpp0_mk_prod_nat_nat_expr" lkDecMkProdSpec :=
    sfCanonΓSyncPlain_of_1bPlain deps ro (by decide)
      (sfCanonΓ1b_has_mk_prod false ro hL1Le hndRt) (by decide)
  have hPsiM : ∀ p a b xs m P1 P2 E1 E2, (∀ r m', P1 r m' → P2 r m') →
      (∀ g c y m', E1 g c y m' → E2 g c y m') → Ψ p a b xs m P1 E1 → Ψ p a b xs m P2 E2 := by
    intro p a b xs m P1 P2 E1 E2 hP hE h
    rcases h with ⟨has, hbs, ha, hΓ⟩
    refine ⟨has, hbs, ha, ?_⟩
    cases has; cases hbs
    have hL1Mono : ∀ xs m P1 P2 E1 E2, (∀ r m', P1 r m' → P2 r m') →
        (∀ g c y m', E1 g c y m' → E2 g c y m') →
        sfCanonΓL1 L1Mod ro "lk_sf_corevm_exec_cb" [i64, i64, i64, i64, i64, i64] [i32] xs m P1 E1 →
        sfCanonΓL1 L1Mod ro "lk_sf_corevm_exec_cb" [i64, i64, i64, i64, i64, i64] [i32]
          xs m P2 E2 := by
      intro x m0 P1' P2' E1' E2' hp' he' h'
      unfold sfCanonΓL1 at h' ⊢
      exact lkSfFoldFnEnv_mono ro sfBotCodeSpec L1Mod.fns (fun _ _ _ _ _ _ _ => False)
        (fun _ _ _ _ _ _ _ _ _ _ _ h => False.elim h) _ _ _ _ _ _ _ _ _ hp' he' h'
    exact hL1Mono _ _ _ _ _ _ hP hE hΓ
  let pre3 := [lk_sf_mk_cs_app3, lk_sf_mk_expected_cs_type, lk_sf_mode_v_check_proof]
  have hLiftPre : ∀ (fs : List Fn) {g a b} {S : Spec a b}, Γs.Has g S →
      g ∉ fs.map Fn.name → (foldFnEnv ro Ψ Γs fs).Has g S :=
    fun fs g a b S hg hnin xs m Q X hs => by
    rw [foldFnEnv_eq_of_not_mem hnin]; exact hxb g a b xs m Q X _ (hg xs m Q X hs)
  have hRunJit : (foldFnEnv ro Ψ Γs (pre3 ++ [lk_sf_mode_v_run_jit])).Has "lk_sf_mode_v_run_jit"
      (lkSfModeVRunJitSpec Ψ (lkDecObjSpec lkDecodeModel) lkDecMkResOkSpec lkDecMkProdSpec) :=
    foldFnEnv_has_of_wpRoInd_split (pre := pre3) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_mode_v_run_jit_wp ro _ Ψ mvAll_decObjSpec_mono lkDecMkResOkSpec_mono
        lkDecMkProdSpec_mono (hLiftPre pre3 hDecS (by decide))
        (hLiftPre pre3 hMkResS (by decide)) (hLiftPre pre3 hMkProdS (by decide)) xs m Q _ hs)
      (fun _ _ _ _ _ h => h)
  have hExec : (foldFnEnv ro Ψ Γs (pre3 ++ [lk_sf_mode_v_run_jit, lk_sf_mode_v_exec])).Has
      "lk_sf_mode_v_exec"
      (lkSfModeVExecSpec S_chkPrf
        (lkSfModeVRunJitSpec Ψ (lkDecObjSpec lkDecodeModel) lkDecMkResOkSpec lkDecMkProdSpec)) := by
    have hEq : pre3 ++ [lk_sf_mode_v_run_jit, lk_sf_mode_v_exec] =
        (pre3 ++ [lk_sf_mode_v_run_jit]) ++ lk_sf_mode_v_exec :: [] := rfl
    rw [hEq]
    exact foldFnEnv_has_of_wpRoInd_split hxb (by decide)
      (fun xs m Q hs => lk_sf_mode_v_exec_wp ro _ Ψ hCpM
        (lkSfModeVRunJitSpec_mono hPsiM mvAll_decObjSpec_mono lkDecMkResOkSpec_mono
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
        (lkSfModeVExecSpec S_chkPrf (lkSfModeVRunJitSpec Ψ (lkDecObjSpec lkDecodeModel)
          lkDecMkResOkSpec lkDecMkProdSpec))) := by
    have hEq : pre3 ++ [lk_sf_mode_v_run_jit, lk_sf_mode_v_exec, lk_sf_mode_v_cb_gates] =
        (pre3 ++ [lk_sf_mode_v_run_jit, lk_sf_mode_v_exec]) ++ lk_sf_mode_v_cb_gates :: [] := rfl
    rw [hEq]
    exact foldFnEnv_has_of_wpRoInd_split hxb (by decide)
      (fun xs m Q hs => lk_sf_mode_v_cb_gates_wp ro _ Ψ lkSfCheckExprStd3RoSpec_mono
        lkSfVerifyEnvPinnedRealSpec_mono
        (lkSfModeVExecSpec_mono hCpM (lkSfModeVRunJitSpec_mono hPsiM mvAll_decObjSpec_mono
          lkDecMkResOkSpec_mono lkDecMkProdSpec_mono))
        (hLiftPre _ hStd3S (by decide)) (hLiftPre _ hPinS (by decide)) hExec xs m Q _ hs)
      (fun _ _ _ _ _ h => h)
  have hMvEq : lkSfModeVSrc_fns =
      (pre3 ++ [lk_sf_mode_v_run_jit, lk_sf_mode_v_exec, lk_sf_mode_v_cb_gates]) ++
        lk_sf_mode_v_cb :: [] := rfl
  unfold sfCanonΓplain; rw [hMvEq]
  exact foldFnEnv_has_of_wpRoInd_split hxb (by decide)
    (fun xs m Q hs => lk_sf_mode_v_cb_wp ro _ Ψ mvAll_roRecognizeWpTriggerSpec_mono
      (lkSfModeVCbGatesSpec_mono lkSfCheckExprStd3RoSpec_mono lkSfVerifyEnvPinnedRealSpec_mono
        (lkSfModeVExecSpec_mono hCpM (lkSfModeVRunJitSpec_mono hPsiM mvAll_decObjSpec_mono
          lkDecMkResOkSpec_mono lkDecMkProdSpec_mono)))
      (hLiftPre _ hRecogS (by decide)) hGates xs m Q _ hs)
    (fun _ _ _ _ _ h => h)

/-! ## 3. Total No-UB Safety of `lk_sf_mode_v_run_jit` & `lk_sf_mode_v_cb` -/

/-- `lkDecMkProdSpec` total safety over `lkDecodeModel.inv` (`0` leaks on OOM!). -/
theorem lkDecMkProd_decode_total_safe {rt pH rcN bufN : BitVec 64} {pE : LkExpr} {nR nB : Nat}
    {st : DecodeSt} {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64} {K : Post [i64]}
    (hpDen : lkDecodeModel.den st pH (.expr pE)) (hpR : 0 < roots pH)
    (hrDen : lkDecodeModel.den st rcN (.nat nR)) (hbDen : lkDecodeModel.den st bufN (.nat nB))
    (hm : (lkDecodeModel.inv rt st (bagAdd (bagSingle rcN) (bagAdd (bagSingle bufN) roots)) ⋆ F) m)
    (hOom : ∀ st' ex' m', LkDecodePreservesOn st st' roots (fun _ => True) →
      (lkDecodeModel.inv rt st' (bagAdd ex' roots) ⋆ F) m' → K (0#64, ()) m')
    (hOk : ∀ outE st' m', outE ≠ 0#64 → LkDecodePreservesOn st st' roots (fun _ => True) →
      lkDecodeModel.den st' outE (.expr (.app (.app pE (.lit (.natVal nR))) (.lit (.natVal nB)))) →
      (lkDecodeModel.inv rt st' (bagAdd (bagSingle outE) roots) ⋆ F) m' → K (outE, ()) m') :
    lkCps lkDecMkProdSpec (rt, pH, rcN, bufN, ()) K m := by
  dsimp only [lkDecMkProdSpec, lkCpp0MkProdNatNatGenSpec, lkDecMkNatLitSpec,
    lkCpp0MkNatLitExprSpec, lkDecLitMkNatSpec, lkCtor1ObjSpec, lkCps]
  refine ⟨st, bagAdd (bagSingle bufN) roots, .nat nR, .lit (.natVal nR), F, ⟨nR, rfl, rfl⟩,
    hrDen, hm,
    fun st1 ex1 m1 hp1 hm1 => by
      rw [ite_eq_left rfl]
      refine Or.inr ⟨st1, bagAdd ex1 roots, F,
        by have hba : bagAdd ex1 (bagAdd (bagSingle bufN) roots) =
            bagAdd (bagSingle bufN) (bagAdd ex1 roots) := by funext q; simp only [bagAdd]; omega
           rwa [hba] at hm1,
        fun _ st2 ex2 m2 hp2 hm2 => by
          have hba : bagAdd ex2 (bagAdd ex1 roots) = bagAdd (bagAdd ex2 ex1) roots := by
            funext q; simp only [bagAdd]; omega
          rw [hba] at hm2
          exact hOom st2 (bagAdd ex2 ex1) m2
            ⟨fun q v hr hd => hp2.1 q v (bagAdd_pos_right hr) (hp1.1 q v (bagAdd_pos_right hr) hd),
             fun q sz tk _ hl => hp2.2 q sz tk (hp1.2 q sz tk hl)⟩ hm2⟩,
    fun lit1 st1 m1 hlit1 hp1 hLit1Den hm1 => ?_⟩
  rw [ite_eq_right hlit1]
  have hPr1 : LkDecodePreservesOn st st1 (bagAdd (bagSingle bufN) roots) (fun _ => True) :=
    ⟨hp1.1, fun q sz tk _ hl => hp1.2 q sz tk hl⟩
  refine ⟨st1, bagAdd (bagSingle bufN) roots, .lit (.natVal nR), .expr (.lit (.natVal nR)), F,
    ⟨.natVal nR, rfl, rfl⟩, hLit1Den, hm1,
    fun st2 ex2 m2 hp2 hm2 => by
      dsimp only; rw [ite_eq_left rfl]
      refine Or.inr ⟨st2, bagAdd ex2 roots, F,
        by have hba : bagAdd ex2 (bagAdd (bagSingle bufN) roots) =
            bagAdd (bagSingle bufN) (bagAdd ex2 roots) := by funext q; simp only [bagAdd]; omega
           rwa [hba] at hm2,
        fun _ st3 ex3 m3 hp3 hm3 => by
          have hba : bagAdd ex3 (bagAdd ex2 roots) = bagAdd (bagAdd ex3 ex2) roots := by
            funext q; simp only [bagAdd]; omega
          rw [hba] at hm3
          exact hOom st3 (bagAdd ex3 ex2) m3
            ⟨fun q v hr hd => hp3.1 q v (bagAdd_pos_right hr)
                (hp2.1 q v (bagAdd_pos_right hr) (hPr1.1 q v (bagAdd_pos_right hr) hd)),
             fun q sz tk _ hl => hp3.2 q sz tk (hp2.2 q sz tk (hPr1.2 q sz tk trivial hl))⟩ hm3⟩,
    fun rcE st2 m2 hrcE0 hp2 hrcEDen hm2 => ?_⟩
  dsimp only; rw [ite_eq_right hrcE0]
  have hPr2 : LkDecodePreservesOn st st2 (bagAdd (bagSingle bufN) roots) (fun _ => True) :=
    hPr1.trans ⟨hp2.1, fun q sz tk _ hl => hp2.2 q sz tk hl⟩
  have hbDen2 : lkDecodeModel.den st2 bufN (.nat nB) :=
    hPr2.1 _ _ (bagAdd_pos_left (bagSingle_pos _)) hbDen
  have hba2 : bagAdd (bagSingle rcE) (bagAdd (bagSingle bufN) roots) =
      bagAdd (bagSingle bufN) (bagAdd (bagSingle rcE) roots) := by
    funext q; simp only [bagAdd]; omega
  rw [hba2] at hm2
  refine ⟨st2, bagAdd (bagSingle rcE) roots, .nat nB, .lit (.natVal nB), F, ⟨nB, rfl, rfl⟩,
    hbDen2, hm2,
    fun st3 ex3 m3 hp3 hm3 => by
      rw [ite_eq_left rfl]
      refine Or.inr ⟨st3, bagAdd ex3 roots, F,
        by have hba : bagAdd ex3 (bagAdd (bagSingle rcE) roots) =
            bagAdd (bagSingle rcE) (bagAdd ex3 roots) := by funext q; simp only [bagAdd]; omega
           rwa [hba] at hm3,
        fun _ st4 ex4 m4 hp4 hm4 => by
          have hba : bagAdd ex4 (bagAdd ex3 roots) = bagAdd (bagAdd ex4 ex3) roots := by
            funext q; simp only [bagAdd]; omega
          rw [hba] at hm4
          exact hOom st4 (bagAdd ex4 ex3) m4
            ⟨fun q v hr hd => hp4.1 q v (bagAdd_pos_right hr)
                (hp3.1 q v (bagAdd_pos_right hr) (hPr2.1 q v (bagAdd_pos_right hr) hd)),
             fun q sz tk _ hl => hp4.2 q sz tk (hp3.2 q sz tk (hPr2.2 q sz tk trivial hl))⟩ hm4⟩,
    fun lit2 st3 m3 hlit2 hp3 hLit2Den hm3 => ?_⟩
  rw [ite_eq_right hlit2]
  have hPr3 : LkDecodePreservesOn st2 st3 (bagAdd (bagSingle rcE) roots) (fun _ => True) :=
    ⟨hp3.1, fun q sz tk _ hl => hp3.2 q sz tk hl⟩
  refine ⟨st3, bagAdd (bagSingle rcE) roots, .lit (.natVal nB), .expr (.lit (.natVal nB)), F,
    ⟨.natVal nB, rfl, rfl⟩, hLit2Den, hm3,
    fun st4 ex4 m4 hp4 hm4 => by
      dsimp only; rw [ite_eq_left rfl]
      refine Or.inr ⟨st4, bagAdd ex4 roots, F,
        by have hba : bagAdd ex4 (bagAdd (bagSingle rcE) roots) =
            bagAdd (bagSingle rcE) (bagAdd ex4 roots) := by funext q; simp only [bagAdd]; omega
           rwa [hba] at hm4,
        fun _ st5 ex5 m5 hp5 hm5 => by
          have hba : bagAdd ex5 (bagAdd ex4 roots) = bagAdd (bagAdd ex5 ex4) roots := by
            funext q; simp only [bagAdd]; omega
          rw [hba] at hm5
          exact hOom st5 (bagAdd ex5 ex4) m5
            ⟨fun q v hr hd => hp5.1 q v (bagAdd_pos_right hr) (hp4.1 q v (bagAdd_pos_right hr)
                (hPr3.1 q v (bagAdd_pos_right hr) (hPr2.1 q v (bagAdd_pos_right hr) hd))),
             fun q sz tk _ hl => hp5.2 q sz tk (hp4.2 q sz tk
                (hPr3.2 q sz tk trivial (hPr2.2 q sz tk trivial hl)))⟩ hm5⟩,
    fun outE st4 m4 houtE0 hp4 houtEDen hm4 => ?_⟩
  dsimp only; rw [ite_eq_right houtE0]
  have hPr4 : LkDecodePreservesOn st2 st4 (bagAdd (bagSingle rcE) roots) (fun _ => True) :=
    hPr3.trans ⟨hp4.1, fun q sz tk _ hl => hp4.2 q sz tk hl⟩
  have hba4 : bagAdd (bagSingle outE) (bagAdd (bagSingle rcE) roots) =
      bagAdd (bagSingle rcE) (bagAdd (bagSingle outE) roots) := by
    funext q; simp only [bagAdd]; omega
  refine lkDecodeInv_inc ⟨rt, st4, bagAdd (bagSingle outE) (bagAdd (bagSingle rcE) roots), F,
    bagAdd_pos_right (bagAdd_pos_right hpR), hm4, fun st5 m5 hp5 hm5 => ?_⟩
  have hPr5 : LkDecodePreservesOn st st5 roots (fun _ => True) :=
    ⟨fun q v hr hd => hp5.1 q v (bagAdd_pos_right (bagAdd_pos_right hr))
        (hPr4.1 q v (bagAdd_pos_right hr) (hPr2.1 q v (bagAdd_pos_right hr) hd)),
     fun q sz tk _ hl => hp5.2 q sz tk (hPr4.2 q sz tk trivial (hPr2.2 q sz tk trivial hl))⟩
  have hrcE5 : lkDecodeModel.den st5 rcE (.expr (.lit (.natVal nR))) :=
    hp5.1 _ _ (bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _)))
      (hPr4.1 _ _ (bagAdd_pos_left (bagSingle_pos _)) hrcEDen)
  have houtE5 : lkDecodeModel.den st5 outE (.expr (.lit (.natVal nB))) :=
    hp5.1 _ _ (bagAdd_pos_left (bagSingle_pos _)) houtEDen
  rw [hba4] at hm5
  refine ⟨st5, bagAdd (bagSingle outE) roots, .expr pE, .expr (.lit (.natVal nR)),
    .expr (.app pE (.lit (.natVal nR))), F, ⟨pE, .lit (.natVal nR), rfl, rfl, rfl⟩,
    hPr5.1 _ _ hpR hpDen, hrcE5, hm5,
    fun st6 ex6 m6 hp6 hm6 => by
      dsimp only; rw [ite_eq_left rfl]
      refine Or.inr ⟨st6, bagAdd ex6 roots, F,
        by have hba : bagAdd ex6 (bagAdd (bagSingle outE) roots) =
            bagAdd (bagSingle outE) (bagAdd ex6 roots) := by funext q; simp only [bagAdd]; omega
           rwa [hba] at hm6,
        fun _ st7 ex7 m7 hp7 hm7 => by
          have hba : bagAdd ex7 (bagAdd ex6 roots) = bagAdd (bagAdd ex7 ex6) roots := by
            funext q; simp only [bagAdd]; omega
          rw [hba] at hm7
          exact hOom st7 (bagAdd ex7 ex6) m7
            (hPr5.trans ⟨fun q v hr hd => hp7.1 q v (bagAdd_pos_right hr)
                (hp6.1 q v (bagAdd_pos_right hr) hd),
              fun q sz tk _ hl => hp7.2 q sz tk (hp6.2 q sz tk hl)⟩) hm7⟩,
    fun a1 st6 m6 ha10 hp6 ha1Den hm6 => ?_⟩
  dsimp only; rw [ite_eq_right ha10]
  have houtE6 : lkDecodeModel.den st6 outE (.expr (.lit (.natVal nB))) :=
    hp6.1 _ _ (bagAdd_pos_left (bagSingle_pos _)) houtE5
  refine ⟨st6, roots, .expr (.app pE (.lit (.natVal nR))), .expr (.lit (.natVal nB)),
    .expr (.app (.app pE (.lit (.natVal nR))) (.lit (.natVal nB))), F,
    ⟨.app pE (.lit (.natVal nR)), .lit (.natVal nB), rfl, rfl, rfl⟩, ha1Den, houtE6, hm6,
    fun st7 ex7 m7 hp7 hm7 =>
      hOom st7 ex7 m7 (hPr5.trans ⟨fun q v hr hd =>
        hp7.1 q v hr (hp6.1 q v (bagAdd_pos_right hr) hd),
        fun q sz tk _ hl => hp7.2 q sz tk (hp6.2 q sz tk hl)⟩) hm7,
    fun a2 st7 m7 ha20 hp7 ha2Den hm7 =>
      hOk a2 st7 m7 ha20
        (hPr5.trans ⟨fun q v hr hd => hp7.1 q v hr (hp6.1 q v (bagAdd_pos_right hr) hd),
          fun q sz tk _ hl => hp7.2 q sz tk (hp6.2 q sz tk hl)⟩) ha2Den hm7⟩

/-- `lkDecMkResOkSpec` total safety over `lkDecodeModel.inv` (`0` leaks on OOM!). -/
theorem lkDecMkResOk_decode_total_safe {rt rH pH rcN bufN : BitVec 64} {rE pE : LkExpr}
    {nR nB : Nat} {st : DecodeSt} {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64} {K : Post [i64]}
    (hrHDen : lkDecodeModel.den st rH (.expr rE)) (hrHR : 0 < roots rH)
    (hpDen : lkDecodeModel.den st pH (.expr pE)) (hpR : 0 < roots pH)
    (hrDen : lkDecodeModel.den st rcN (.nat nR)) (hbDen : lkDecodeModel.den st bufN (.nat nB))
    (hm : (lkDecodeModel.inv rt st (bagAdd (bagSingle rcN) (bagAdd (bagSingle bufN) roots)) ⋆ F) m)
    (hOom : ∀ st' ex' m', LkDecodePreservesOn st st' roots (fun _ => True) →
      (lkDecodeModel.inv rt st' (bagAdd ex' roots) ⋆ F) m' → K (0#64, ()) m')
    (hOk : ∀ outE st' m', outE ≠ 0#64 → LkDecodePreservesOn st st' roots (fun _ => True) →
      lkDecodeModel.den st' outE
        (.expr (.app rE (.app (.app pE (.lit (.natVal nR))) (.lit (.natVal nB))))) →
      (lkDecodeModel.inv rt st' (bagAdd (bagSingle outE) roots) ⋆ F) m' → K (outE, ()) m') :
    lkCps lkDecMkResOkSpec (rt, rH, pH, rcN, bufN, ()) K m := by
  let Kmid : Post [i64] := fun (pairE, ()) m1 =>
    if pairE = 0#64 then K (0#64, ()) m1
    else lkCps lkIncSpec (rH, ()) (fun () m2 =>
      lkCps lkDecExprMkAppSpec (rt, rH, pairE, ()) K m2) m1
  have hProd : lkCps lkDecMkProdSpec (rt, pH, rcN, bufN, ()) Kmid m := by
    refine lkDecMkProd_decode_total_safe hpDen hpR hrDen hbDen hm
      (fun st1 ex1 m1 hp1 hm1 => by
        dsimp only [Kmid]; rw [ite_eq_left rfl]; exact hOom st1 ex1 m1 hp1 hm1)
      fun pairE st1 m1 hpr0 hp1 hpairDen hm1 => ?_
    dsimp only [Kmid]; rw [ite_eq_right hpr0]
    refine lkDecodeInv_inc ⟨rt, st1, bagAdd (bagSingle pairE) roots, F,
      bagAdd_pos_right hrHR, hm1, fun st2 m2 hp2 hm2 => ?_⟩
    have hPr2 : LkDecodePreservesOn st st2 roots (fun _ => True) :=
      hp1.trans ⟨fun q v hr hd => hp2.1 q v (bagAdd_pos_right hr) hd,
        fun q sz tk _ hl => hp2.2 q sz tk hl⟩
    have hpair2 := hp2.1 _ _ (bagAdd_pos_left (bagSingle_pos _)) hpairDen
    refine ⟨st2, roots, .expr rE, .expr (.app (.app pE (.lit (.natVal nR))) (.lit (.natVal nB))),
      .expr (.app rE (.app (.app pE (.lit (.natVal nR))) (.lit (.natVal nB)))), F,
      ⟨rE, .app (.app pE (.lit (.natVal nR))) (.lit (.natVal nB)), rfl, rfl, rfl⟩,
      hPr2.1 _ _ hrHR hrHDen, hpair2, hm2,
      fun st3 ex3 m3 hp3 hm3 => hOom st3 ex3 m3
        (hPr2.trans ⟨hp3.1, fun q sz tk _ hl => hp3.2 q sz tk hl⟩) hm3,
      fun outE st3 m3 hout0 hp3 houtDen hm3 => hOk outE st3 m3 hout0
        (hPr2.trans ⟨hp3.1, fun q sz tk _ hl => hp3.2 q sz tk hl⟩) houtDen hm3⟩
  exact hProd

private theorem mvAll_den_app_not_scalar {rt p : BitVec 64} {f a : LkExpr}
    {st : DecodeSt} {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkDecodeModel.inv rt st roots ⋆ F) m)
    (hden : lkDecodeModel.den st p (.expr (.app f a))) :
    isTaggedScalar p = false := by
  obtain ⟨_, mObj, hRo, _, _, _, _, _⟩ := lkDecodeInv_split_mObj hm
  rcases lkDecodeObjsRo_roExpr hRo hden.2 with ⟨_, _, ⟨_, _, hEv, _⟩, _⟩
  unfold isTaggedScalar; simp [hEv]

private theorem mvAll_sfPropOom_wctx
    {wctx envP wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64}
    {werr0 uc pi cpi : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64} {k : Mem 64 → Prop}
    (hm : (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
      fuel0 werr0 uc pi cpi cenv cver ⋆ R) m)
    (hk : ∀ m', (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
      fuel0 1#32 uc pi cpi cenv cver ⋆ R) m' → k m') :
    sfPropOomToWctx wctx 15#32 m k := by
  dsimp only [sfPropOomToWctx]; rw [ite_eq_left rfl]
  refine ⟨werr0, cell64 wctx envP ⋆ cell64 (wctx + 8#64) wcE ⋆ cell64 (wctx + 16#64) wcC ⋆
    cell64 (wctx + 24#64) wcL ⋆ cell64 (wctx + 32#64) dcE ⋆ cell64 (wctx + 40#64) dcC ⋆
    cell64 (wctx + 48#64) dcL ⋆ cell64 (wctx + 56#64) fuel0 ⋆
    cell (t := i32) (wctx + 68#64) uc ⋆ cell (t := i32) (wctx + 72#64) pi ⋆
    cell (t := i32) (wctx + 76#64) cpi ⋆ cell64 (wctx + 80#64) cenv ⋆
    cell64 (wctx + 88#64) cver ⋆ R,
    by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hm; framecalc using hm, fun m' hm' =>
    hk m' (by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem; framecalc using hm')⟩

private theorem mvAll_envInv_preserve_es {d : LkDecodeEnvData} {st1 st2 : DecodeSt}
    {envP : BitVec 64} (hES : sfSafeEnvInv st1 envP d)
    (hDen : ∀ q v, 0 < d.bag q → lkDecodeModel.den st1 q v → lkDecodeModel.den st2 q v)
    (hRawEs : d.es ≠ 0#64 → ∀ sz tk, lkDecodeModel.rawLive st1 d.es sz tk →
      lkDecodeModel.rawLive st2 d.es sz tk) :
    sfSafeEnvInv st2 envP d := by
  have hPosN : ∀ {s : LkEnvSlot} {ss : List LkEnvSlot},
      s ∈ ss → (s.state &&& 3#64) = 1#64 → 0 < bagOfEnvSlots ss s.name := by
    intro s ss hm hst
    induction ss with
    | nil => cases hm
    | cons x xs ih =>
      dsimp only [bagOfEnvSlots]
      rcases List.mem_cons.mp hm with rfl | htl
      · rw [ite_eq_left hst]; exact bagAdd_pos_left (bagSingle_pos _)
      · by_cases hx : (x.state &&& 3#64) = 1#64
        · rw [ite_eq_left hx]; exact bagAdd_pos_right (bagAdd_pos_right (ih htl))
        · rw [ite_eq_right hx]; exact ih htl
  have hPosC : ∀ {s : LkEnvSlot} {ss : List LkEnvSlot},
      s ∈ ss → (s.state &&& 3#64) = 1#64 → 0 < bagOfEnvSlots ss s.cinfo := by
    intro s ss hm hst
    induction ss with
    | nil => cases hm
    | cons x xs ih =>
      dsimp only [bagOfEnvSlots]
      rcases List.mem_cons.mp hm with rfl | htl
      · rw [ite_eq_left hst]; exact bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _))
      · by_cases hx : (x.state &&& 3#64) = 1#64
        · rw [ite_eq_left hx]; exact bagAdd_pos_right (bagAdd_pos_right (ih htl))
        · rw [ite_eq_right hx]; exact ih htl
  refine ⟨hES.1, hES.2.1, fun hne => ?_⟩
  obtain ⟨hcPos, hpow, hcapLt, hlen, ⟨allocSz, htok, hlive⟩, hslots⟩ := hES.2.2 hne
  refine ⟨hcPos, hpow, hcapLt, hlen,
    ⟨allocSz, htok, hRawEs hne (d.cap.toNat * 32) allocSz hlive⟩, fun s hs hst => ?_⟩
  obtain ⟨⟨nm, hn⟩, ⟨ci, hc, hdep⟩⟩ := hslots s hs hst
  exact ⟨⟨nm, hDen s.name (.name nm) (hPosN hs hst) hn⟩,
         ⟨ci, hDen s.cinfo (.cinfo ci) (hPosC hs hst) hc, hdep⟩⟩

private theorem mvAll_envData_preserve_all {d : LkDecodeEnvData} {st1 st2 : DecodeSt}
    {envP : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hES : sfSafeEnvInv st1 envP d)
    (hDen : ∀ q v, 0 < d.bag q → lkDecodeModel.den st1 q v → lkDecodeModel.den st2 q v)
    (hRaw : ∀ q sz tk, lkDecodeModel.rawLive st1 q sz tk → lkDecodeModel.rawLive st2 q sz tk)
    (hm : (d.mem st1 envP ⋆ R) m) :
    sfSafeEnvInv st2 envP d ∧ (d.mem st2 envP ⋆ R) m := by
  refine ⟨sfSafeEnvInv_preserve_roots hES ⟨hDen, hRaw⟩, ?_⟩
  exact sep_mono (P := d.mem st1 envP) (fun _ h => by
    unfold LkDecodeEnvData.mem at h ⊢
    by_cases hes : d.es = 0#64
    · rw [ite_eq_left hes] at h ⊢; exact h
    · rw [ite_eq_right hes] at h ⊢
      cases htk : d.tokEs with
      | none => rw [htk] at h; exact False.elim h
      | some allocSz => rw [htk] at h; exact ⟨h.1, hRaw _ _ _ h.2.1, h.2.2⟩) hm

private theorem mvAll_envData_split_ver {d : LkDecodeEnvData} {st : DecodeSt} {envP : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (d.mem st envP ⋆ R) m) :
    ∃ Rem : Mem 64 → Prop,
      (cell64 (envP + 40#64) d.ver ⋆ Rem) m ∧
      ∀ m', (cell64 (envP + 40#64) d.ver ⋆ Rem) m' → (d.mem st envP ⋆ R) m' := by
  obtain ⟨mE, mR, huE, hdE, hE, hR⟩ := sep_iff.mp hm
  unfold LkDecodeEnvData.mem at hE
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at hE; rcases hE with ⟨h1, h2, hfull⟩
    unfold lkEnvFullMem lkEnvStructMem at hfull
    have hm1 := sep_iff.mpr ⟨mE, mR, huE, hdE, hfull, hR⟩
    refine ⟨cell64 envP 0#64 ⋆ cell64 (envP + 8#64) d.cap ⋆ cell64 (envP + 16#64) d.len ⋆
      cell64 (envP + 24#64) d.tombs ⋆ cell (t := i32) (envP + 32#64) d.qi ⋆
      cell (t := i32) (envP + 36#64) d.tl ⋆ cell64 (envP + 48#64) 0#64 ⋆
      cell64 (envP + 56#64) d.upGen ⋆ R, by framecalc using hm1, fun m' hm' => ?_⟩
    have hm2 : (lkEnvFullMem envP 0#64 d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆ R)
        m' := by
      unfold lkEnvFullMem lkEnvStructMem; framecalc using hm'
    exact sep_mono (fun _ h => by
      unfold LkDecodeEnvData.mem; rw [ite_eq_left hes]; exact ⟨h1, h2, h⟩) hm2
  · rw [ite_eq_right hes] at hE
    cases htk : d.tokEs with
    | none => rw [htk] at hE; exact False.elim hE
    | some allocSz =>
      rw [htk] at hE; rcases hE with ⟨h1, h2, hfull⟩
      unfold lkEnvFullMem lkEnvStructMem at hfull
      have hm1 := sep_iff.mpr ⟨mE, mR, huE, hdE, hfull, hR⟩
      refine ⟨cell64 envP d.es ⋆ cell64 (envP + 8#64) d.cap ⋆ cell64 (envP + 16#64) d.len ⋆
        cell64 (envP + 24#64) d.tombs ⋆ cell (t := i32) (envP + 32#64) d.qi ⋆
        cell (t := i32) (envP + 36#64) d.tl ⋆ cell64 (envP + 48#64) 0#64 ⋆
        cell64 (envP + 56#64) d.upGen ⋆ lkEnvSlots d.es d.slots ⋆
        lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) allocSz ⋆ R,
        by framecalc using hm1, fun m' hm' => ?_⟩
      have hm2 : ((lkEnvFullMem envP d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
          lkEnvSlots d.es d.slots ⋆ lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) allocSz) ⋆
          R) m' := by unfold lkEnvFullMem lkEnvStructMem; framecalc using hm'
      exact sep_mono (fun _ h => by
        unfold LkDecodeEnvData.mem; rw [ite_eq_right hes]
        simpa [htk] using And.intro h1 (And.intro h2 h)) hm2

private theorem mvAll_envData_es_mem {d : LkDecodeEnvData} {st : DecodeSt} {envP : BitVec 64}
    {mE : Mem 64} (hes : d.es ≠ 0#64) (hm : d.mem st envP mE) : d.es ∈ mE := by
  unfold LkDecodeEnvData.mem at hm; rw [ite_eq_right hes] at hm
  cases htk : d.tokEs with
  | none => rw [htk] at hm; exact False.elim hm
  | some allocSz =>
    rw [htk] at hm; rcases hm with ⟨hsl, hrl, hfull⟩
    dsimp only [lkDecodeModel, lkDecodeRawLive] at hrl
    cases hslots : d.slots with
    | nil =>
      have hcap0 : d.cap.toNat = 0 := by rw [hslots] at hsl; simpa using hsl.symm
      have hsub : (lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) allocSz ⋆
          (lkEnvFullMem envP d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
           lkEnvSlots d.es [])) mE := by rw [hslots] at hfull; fperm hfull
      exact sep_mem_of_left hsub fun mS hmS => by
        dsimp only [lkDecodeModel, lkDecodeRawSlack] at hmS
        rw [hcap0, Nat.zero_mul, Nat.sub_zero] at hmS
        rw [show d.es + BitVec.ofNat 64 0 = d.es from BitVec.add_zero d.es] at hmS
        exact region_mem_base (n := allocSz) (by omega) hmS
    | cons s0 rest =>
      have hsub : (s0.atPtr d.es ⋆
          (lkEnvFullMem envP d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
           lkEnvSlots (d.es + 32#64) rest ⋆
           lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) allocSz)) mE := by
        rw [hslots] at hfull; unfold lkEnvSlots at hfull; fperm hfull
      exact sep_mem_of_left hsub fun mS hmS => by
        unfold LkEnvSlot.atPtr at hmS
        exact sep_mem_of_left (by fperm hmS : (cell64 d.es s0.name ⋆ _) mS) fun _ hC =>
          region_mem_base (n := 8) (by decide)
            ⟨Int.toBytes 8 s0.name.toInt, by rw [Int.toBytes_length], hC.symm⟩

private theorem mvAll_tcSetErr_zero {tc curE1 curE2 curNm : BitVec 64}
    {ec curErr curPad : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hm : (lkKernelDiagMem (tc + 72#64) curErr curPad curE1 curE2 curNm ⋆ R) m)
    (hK : ∀ (curErr' : BitVec 32) (m' : Mem 64),
      (lkKernelDiagMem (tc + 72#64) curErr' curPad curE1 curE2 curNm ⋆ R) m' → Q () m') :
    lkTcSetErrSpec (tc, ec, 0#64, 0#64, 0#64, ()) m Q (fun _ _ _ _ => False) := by
  refine ⟨curErr, curPad, curE1, curE2, curNm, R, hm, ?_⟩
  by_cases hne : curErr ≠ 0#32
  · rw [ite_eq_left hne]; exact hK curErr m hm
  · rw [ite_eq_right hne]; intro m1 hm1
    rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64),
      ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64),
      ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
    exact hK ec m1 hm1

/-- **Total No-UB Safety of `lk_sf_mode_v_run_jit` (`0` Mocks, Wired to Real
`lk_sf_corevm_exec_cb` via `sfCoreVmCodeSpec`!):**
executes compiled `lk_sf_corevm_exec_cb`, constructs ground `Res.ok (Prod.mk ...)` (`kind = 2`) or
`Prod.mk ...` (`kind = 3`), releases partial outputs on OOM with zero leaks, and preserves
`lkDecodeModel.inv` and all outer Mode-V roots! -/
theorem lkSfModeVRunJit_decode_total_safe {L1Mod : Module} {ro : RoState}
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt wctx cbCtx trBuf pN iN sL jf a1 a2 rH pH : BitVec 64} {kind : BitVec 32}
    {rE pE : LkExpr} {nProg nIn : Nat}
    {st : DecodeSt} {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hJfAddr : ro.codeAddr "lk_sf_corevm_exec_cb" = some jf)
    (hProg : lkDecodeModel.den st pN (.nat nProg)) (hIn : lkDecodeModel.den st iN (.nat nIn))
    (hrHDen : kind = 2#32 →
      lkDecodeModel.den st rH (.expr rE) ∧ 0 < roots rH ∧ lkDataIsGround rE.data = true)
    (hpDen : lkDecodeModel.den st pH (.expr pE)) (hpR : 0 < roots pH)
    (hpGnd : lkDataIsGround pE.data = true)
    (hm : (lkDecodeModel.inv rt st roots ⋆
           cell64 (cbCtx + 16#64) trBuf ⋆ cell64 (cbCtx + 24#64) rH ⋆
           cell64 (cbCtx + 32#64) pH ⋆ cell64 (cbCtx + 56#64) jf ⋆
           cell64 (cbCtx + 64#64) a1 ⋆ cell64 (cbCtx + 72#64) a2 ⋆
           cell64 (trBuf + 8#64) pN ⋆ cell64 (trBuf + 16#64) iN ⋆
           cell64 (trBuf + 24#64) sL ⋆ F) m)
    (hOut : ∀ (res : BitVec 64) (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
      LkDecodePreservesOn st st' roots (fun _ => True) →
      (res = 0#64 ∨ ∃ outE : LkExpr, lkDecodeModel.den st' res (.expr outE) ∧
        isTaggedScalar res = false ∧ lkDataIsGround outE.data = true) →
      (lkDecodeModel.inv rt st'
          (bagAdd ex' (bagAdd (if res = 0#64 then bagEmpty else bagSingle res) roots)) ⋆
       cell64 (cbCtx + 16#64) trBuf ⋆ cell64 (cbCtx + 24#64) rH ⋆
       cell64 (cbCtx + 32#64) pH ⋆ cell64 (cbCtx + 56#64) jf ⋆
       cell64 (cbCtx + 64#64) 0#64 ⋆ cell64 (cbCtx + 72#64) 0#64 ⋆
       cell64 (trBuf + 8#64) pN ⋆ cell64 (trBuf + 16#64) iN ⋆
       cell64 (trBuf + 24#64) sL ⋆ F) m' →
      if res = 0#64 then
        Q (0#64, ()) m' ∧ (sfPropOomToWctx wctx 15#32 m' fun m'' => Q (0#64, ()) m'')
      else Q (res, ()) m') :
    lkCps (lkSfModeVRunJitSpec (sfCoreVmCodeSpec (sfCanonΓL1 L1Mod) ro)
      (lkDecObjSpec lkDecodeModel) lkDecMkResOkSpec lkDecMkProdSpec)
      (rt, wctx, cbCtx, kind, ()) Q m := by
  refine ⟨trBuf, pN, iN, sL, jf, a1, a2, _, by framecalc using hm, fun m1 hm1 => ?_⟩
  refine ⟨rfl, rfl, hJfAddr, hL1Le _ _ _ _ _ _ _
    (sfCanonΓL1_has_corevm_exec_cb ro hndRt _ m1 _ _ ?_)⟩
  have hm1C : (lkDecodeModel.inv rt st roots ⋆
      (if rt = 0#64 ∨ cbCtx + 64#64 = 0#64 ∨ cbCtx + 72#64 = 0#64 ∨
          (16384#64 : BitVec 64).ult sL = true
       then emp else cell64 (cbCtx + 64#64) 0#64 ⋆ cell64 (cbCtx + 72#64) 0#64) ⋆
      (if rt = 0#64 ∨ cbCtx + 64#64 = 0#64 ∨ cbCtx + 72#64 = 0#64 ∨
          (16384#64 : BitVec 64).ult sL = true
       then cell64 (cbCtx + 64#64) 0#64 ⋆ cell64 (cbCtx + 72#64) 0#64 else emp) ⋆
      cell64 (cbCtx + 16#64) trBuf ⋆ cell64 (cbCtx + 24#64) rH ⋆ cell64 (cbCtx + 32#64) pH ⋆
      cell64 (cbCtx + 56#64) jf ⋆ cell64 (trBuf + 8#64) pN ⋆ cell64 (trBuf + 16#64) iN ⋆
      cell64 (trBuf + 24#64) sL ⋆ F) m1 := by
    by_cases hc : rt = 0#64 ∨ cbCtx + 64#64 = 0#64 ∨ cbCtx + 72#64 = 0#64 ∨
        (16384#64 : BitVec 64).ult sL = true
    · rw [ite_eq_left hc, ite_eq_left hc]; framecalc using hm1
    · rw [ite_eq_right hc, ite_eq_right hc]; framecalc using hm1
  refine lkSfCoreVmExecCb_total_safe (fun _ _ _ _ => ⟨hProg, hIn⟩) (by framecalc using hm1C)
    fun ret rcN bufN st1 ex1 m2 hp1 hZ hNz => ?_
  by_cases hret : ret = 0#32
  · have hm2Z : (lkDecodeModel.inv rt st1 (bagAdd ex1 roots) ⋆
        cell64 (cbCtx + 16#64) trBuf ⋆ cell64 (cbCtx + 24#64) rH ⋆ cell64 (cbCtx + 32#64) pH ⋆
        cell64 (cbCtx + 56#64) jf ⋆ cell64 (cbCtx + 64#64) 0#64 ⋆ cell64 (cbCtx + 72#64) 0#64 ⋆
        cell64 (trBuf + 8#64) pN ⋆ cell64 (trBuf + 16#64) iN ⋆
        cell64 (trBuf + 24#64) sL ⋆ F) m2 := by
      have h0 := hZ hret
      by_cases hc : rt = 0#64 ∨ cbCtx + 64#64 = 0#64 ∨ cbCtx + 72#64 = 0#64 ∨
          (16384#64 : BitVec 64).ult sL = true
      · rw [ite_eq_left hc, ite_eq_left hc] at h0; framecalc using h0
      · rw [ite_eq_right hc, ite_eq_right hc] at h0; framecalc using h0
    refine ⟨0#64, 0#64, _, by framecalc using hm2Z, fun m3 hm3 => ?_⟩
    rw [ite_eq_left (Or.inl hret), ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
    dsimp only; rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
    exact (hOut 0#64 st1 ex1 m3 hp1 (Or.inl rfl)
      (by rw [ite_eq_left rfl, bagAdd_empty_left]; framecalc using hm3)).1
  · obtain ⟨nR, nB, hrc0, hbuf0, hrcDen1, hbufDen1, hm2N⟩ := hNz hret
    have hm2N' : (lkDecodeModel.inv rt st1
          (bagAdd (bagSingle rcN) (bagAdd (bagSingle bufN) (bagAdd ex1 roots))) ⋆
        cell64 (cbCtx + 16#64) trBuf ⋆ cell64 (cbCtx + 24#64) rH ⋆ cell64 (cbCtx + 32#64) pH ⋆
        cell64 (cbCtx + 56#64) jf ⋆ cell64 (cbCtx + 64#64) rcN ⋆ cell64 (cbCtx + 72#64) bufN ⋆
        cell64 (trBuf + 8#64) pN ⋆ cell64 (trBuf + 16#64) iN ⋆
        cell64 (trBuf + 24#64) sL ⋆ F) m2 := by
      have hba : bagAdd ex1 (bagAdd (bagSingle rcN) (bagAdd (bagSingle bufN) roots)) =
          bagAdd (bagSingle rcN) (bagAdd (bagSingle bufN) (bagAdd ex1 roots)) := by
        funext q; simp only [bagAdd]; omega
      rw [hba] at hm2N
      by_cases hc : rt = 0#64 ∨ cbCtx + 64#64 = 0#64 ∨ cbCtx + 72#64 = 0#64 ∨
          (16384#64 : BitVec 64).ult sL = true
      · exfalso
        rw [ite_eq_left hc] at hm2N
        have hd : (cell64 (cbCtx + 64#64) rcN ⋆ (cell64 (cbCtx + 64#64) 0#64 ⋆
            (lkDecodeModel.inv rt st1
                (bagAdd (bagSingle rcN) (bagAdd (bagSingle bufN) (bagAdd ex1 roots))) ⋆
             cell64 (cbCtx + 72#64) bufN ⋆ cell64 (cbCtx + 72#64) 0#64 ⋆
             cell64 (cbCtx + 16#64) trBuf ⋆ cell64 (cbCtx + 24#64) rH ⋆
             cell64 (cbCtx + 32#64) pH ⋆ cell64 (cbCtx + 56#64) jf ⋆
             cell64 (trBuf + 8#64) pN ⋆ cell64 (trBuf + 16#64) iN ⋆
             cell64 (trBuf + 24#64) sL ⋆ F))) m2 := by framecalc using hm2N
        obtain ⟨mA, mB, _, hdj, hA, hB⟩ := sep_iff.mp hd
        have hmA : cbCtx + 64#64 ∈ mA := region_mem_base (n := 8) (by decide)
          ⟨Int.toBytes 8 rcN.toInt, by rw [Int.toBytes_length], hA.symm⟩
        have hmB : cbCtx + 64#64 ∈ mB := by
          obtain ⟨mB1', _, huB, _, hB1', _⟩ := sep_iff.mp hB
          rw [← huB, union_eq, mem_union_iff]
          exact Or.inl (region_mem_base (n := 8) (by decide)
            ⟨Int.toBytes 8 (0#64 : BitVec 64).toInt, by decide, hB1'.symm⟩)
        have hmt := ExtHashMap.eq_empty_iff_forall_not_mem.mp hdj (cbCtx + 64#64)
        exact hmt (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hmA, hmB⟩)
      · rw [ite_eq_right hc] at hm2N; framecalc using hm2N
    refine ⟨rcN, bufN, _, by framecalc using hm2N', fun m3 hm3 => ?_⟩
    rw [ite_eq_right (by
      intro h; rcases h with h | h | h; exact hret h; exact hrc0 h; exact hbuf0 h)]
    have hpDen1 := hp1.1 _ _ hpR hpDen
    by_cases hk2 : kind = 2#32
    · rw [ite_eq_left hk2]
      obtain ⟨hrHDen0, hrHR0, hrEGnd⟩ := hrHDen hk2
      refine ⟨rH, pH, _, by framecalc using hm3,
        lkDecMkResOk_decode_total_safe (hp1.1 _ _ hrHR0 hrHDen0) (bagAdd_pos_right hrHR0)
          hpDen1 (bagAdd_pos_right hpR) hrcDen1 hbufDen1 (by framecalc using hm3)
          (fun st2 ex2 m4 hp2 hm4 => by
            dsimp only; rw [ite_eq_left rfl]
            have hba : bagAdd ex2 (bagAdd ex1 roots) = bagAdd (bagAdd ex2 ex1) roots := by
              funext q; simp only [bagAdd]; omega
            rw [hba] at hm4
            exact (hOut 0#64 st2 (bagAdd ex2 ex1) m4
              (hp1.trans (hp2.mono (fun _ h => bagAdd_pos_right h) (fun _ h => h))) (Or.inl rfl)
              (by rw [ite_eq_left rfl, bagAdd_empty_left]; framecalc using hm4)).2)
          (fun outE st2 m4 hout0 hp2 houtDen hm4 => by
            dsimp only; rw [ite_eq_right hout0]
            have hns := mvAll_den_app_not_scalar (m := m4) (by framecalc using hm4) houtDen
            have hgnd : lkDataIsGround (LkExpr.app rE (.app (.app pE (.lit (.natVal nR)))
                (.lit (.natVal nB)))).data = true :=
              lkDataIsGround_app hrEGnd
                (lkDataIsGround_app (lkDataIsGround_app hpGnd (lkDataIsGround_lit _))
                  (lkDataIsGround_lit _))
            have hba : bagAdd (bagSingle outE) (bagAdd ex1 roots) =
                bagAdd ex1 (bagAdd (bagSingle outE) roots) := by funext q; simp only [bagAdd]; omega
            rw [hba] at hm4
            have h0 := hOut outE st2 ex1 m4
              (hp1.trans (hp2.mono (fun _ h => bagAdd_pos_right h) (fun _ h => h)))
              (Or.inr ⟨_, houtDen, hns, hgnd⟩)
              (by rw [ite_eq_right hout0]; framecalc using hm4)
            rwa [ite_eq_right hout0] at h0)⟩
    · rw [ite_eq_right hk2]
      refine ⟨pH, _, by framecalc using hm3,
        lkDecMkProd_decode_total_safe hpDen1 (bagAdd_pos_right hpR) hrcDen1 hbufDen1
          (by framecalc using hm3)
          (fun st2 ex2 m4 hp2 hm4 => by
            dsimp only; rw [ite_eq_left rfl]
            have hba : bagAdd ex2 (bagAdd ex1 roots) = bagAdd (bagAdd ex2 ex1) roots := by
              funext q; simp only [bagAdd]; omega
            rw [hba] at hm4
            exact (hOut 0#64 st2 (bagAdd ex2 ex1) m4
              (hp1.trans (hp2.mono (fun _ h => bagAdd_pos_right h) (fun _ h => h))) (Or.inl rfl)
              (by rw [ite_eq_left rfl, bagAdd_empty_left]; framecalc using hm4)).2)
          (fun outE st2 m4 hout0 hp2 houtDen hm4 => by
            dsimp only; rw [ite_eq_right hout0]
            have hns := mvAll_den_app_not_scalar (m := m4) (by framecalc using hm4) houtDen
            have hgnd : lkDataIsGround (LkExpr.app (.app pE (.lit (.natVal nR)))
                (.lit (.natVal nB))).data = true :=
              lkDataIsGround_app (lkDataIsGround_app hpGnd (lkDataIsGround_lit _))
                (lkDataIsGround_lit _)
            have hba : bagAdd (bagSingle outE) (bagAdd ex1 roots) =
                bagAdd ex1 (bagAdd (bagSingle outE) roots) := by funext q; simp only [bagAdd]; omega
            rw [hba] at hm4
            have h0 := hOut outE st2 ex1 m4
              (hp1.trans (hp2.mono (fun _ h => bagAdd_pos_right h) (fun _ h => h)))
              (Or.inr ⟨_, houtDen, hns, hgnd⟩)
              (by rw [ite_eq_right hout0]; framecalc using hm4)
            rwa [ite_eq_right hout0] at h0)⟩

/-- Static metadata well-formedness on `mvM : UnivModeVBlob`: bounded trigger name depths (`≤ 64`)
and ground `resOkHead`/`prodMkHead` constructor heads! -/
@[expose] def SfModeVBlobSafeMeta (mvM : UnivModeVBlob) : Prop :=
  (∀ nm, mvM.rslWpName = some nm → (lkNameToRo nm).depth ≤ 64) ∧
  (∀ nm, mvM.evalWpName = some nm → (lkNameToRo nm).depth ≤ 64) ∧
  (∀ e, mvM.resOkHead = some e → lkDataIsGround e.data = true) ∧
  (∀ e, mvM.prodMkHead = some e → lkDataIsGround e.data = true)

/-- Isolated proof-checker boundary for `lk_sf_mode_v_cb` over split **`lkDecodeModeVBlkBodyInv`**
(strictly disjoint from `lkAccelHooksMem (blk + 400#64)`!): wraps ONLY `lk_sf_mode_v_check_proof`
(`lk_tc_check`/`lk_tc_is_def_eq`). All 3 upstream gates (`lk_ro_recognize_wp_trigger`,
`lk_sf_check_expr_std3`, `lk_sf_verify_env_pinned`) and downstream `lk_sf_mode_v_run_jit` are
discharged unconditionally inside `lkSfModeVCb_total_safe`! -/
@[expose] def SfModeVCheckProofSafe
    (S_chkPrf : Spec [i64, i64, i64] [i32])
    (rt blk rsl ev roH pm cw cs pins np pExec : BitVec 64)
    (pes : List PinEntryTuple) (mvM : UnivModeVBlob) : Prop :=
  ∀ (wctx envP wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64)
    (werr0 uc pi cpi : BitVec 32)
    (kind t1 : BitVec 32) (pN iN sL fu pf u8 u9 u10 u11 u12 : BitVec 64)
    (tr : RoWpTrigVal) (mObj : Mem 64)
    (envData : LkDecodeEnvData) (st : DecodeSt) (roots hBag : Bag)
    (mvTc : LkDecodeTcStateData) (mvEnv : BitVec 64)
    (F : Mem 64 → Prop) (m : Mem 64) (Q : Post [i32]),
    rt ≠ 0#64 → wctx ≠ 0#64 → envP ≠ 0#64 → blk ≠ 0#64 → pExec ≠ 0#64 → pm ≠ 0#64 →
    (kind = 2#32 ∨ kind = 3#32) → (kind = 2#32 → roH ≠ 0#64) →
    LkDecodeObjsRo st.1 mObj →
    RoNat mObj pN tr.progNat → RoNat mObj iN tr.inBufNat →
    RoExpr mObj pf tr.proofExpr → roExprNamesDepthOk tr.proofExpr →
    sfSafeEnvInv st envP envData →
    ModeVBlobDen lkDecodeModel st rsl ev roH pm cw cs pes mvM →
    hBag = mvTc.bag → sfSafeMvTcInv st blk mvEnv mvTc →
    (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd hBag roots)) ⋆
     TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
       fuel0 werr0 uc pi cpi cenv cver ⋆
     envData.mem st envP ⋆
     mvTc.mem st blk rt 0#64 mvEnv ⋆
     lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
     lkSfWpTriggerMem (blk + 248#64) kind t1 pN iN sL fu pf ⋆
     lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
       roH pm cw cs pExec u8 u9 u10 u11 u12 ⋆
     univPinArrayMem pins pes ⋆ F) m →
    (∀ (prfOk : BitVec 32) (werr' : BitVec 32) (envData' : LkDecodeEnvData)
       (st' : DecodeSt) (ex' hBag' : Bag) (mvTc' : LkDecodeTcStateData) (mvEnv' : BitVec 64)
       (u8' u9' u10' u11' u12' : BitVec 64) (m' : Mem 64),
      LkDecodePreservesOn st st' roots (fun _ => True) →
      sfSafeEnvInv st' envP envData' → envData'.bag = envData.bag →
      ModeVBlobDen lkDecodeModel st' rsl ev roH pm cw cs pes mvM →
      hBag' = mvTc'.bag → sfSafeMvTcInv st' blk mvEnv' mvTc' →
      (prfOk ≠ 0#32 →
        werr' = 0#32 ∧
        lkDecodeModel.den st' pN (.nat tr.progNat) ∧
        lkDecodeModel.den st' iN (.nat tr.inBufNat)) →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd envData'.bag (bagAdd hBag' roots))) ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
         fuel0 werr' uc pi cpi cenv cver ⋆
       envData'.mem st' envP ⋆
       mvTc'.mem st' blk rt 0#64 mvEnv' ⋆
       lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
       lkSfWpTriggerMem (blk + 248#64) kind t1 pN iN sL fu pf ⋆
       lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
         roH pm cw cs pExec u8' u9' u10' u11' u12' ⋆
       univPinArrayMem pins pes ⋆ F) m' →
      Q (prfOk, ()) m') →
    lkCps S_chkPrf (rt, wctx, blk + 296#64, ()) Q m

/-- **Master Total No-UB Safety of Real Compiled `lk_sf_mode_v_cb` (`[P0-1, P1-1]`):**
stated over split **`lkDecodeModeVBlkBodyInv sfSafeMvTcInv`** (disjoint from `lkAccelHooksMem
(blk + 400#64)` held with `inHook = 1#32`!), unconditionally discharging
`lk_ro_recognize_wp_trigger`, REAL `lk_sf_check_expr_std3` (`lkSfCheckExprStd3RoSpec`),
REAL `lk_sf_verify_env_pinned`, and REAL `lk_sf_mode_v_run_jit` over `lkDecodeModel.inv`! -/
theorem lkSfModeVCb_total_safe {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {S_chkPrf : Spec [i64, i64, i64] [i32]} (hCpM : SpecMono S_chkPrf)
    (hChkPrf : (foldFnEnv ro (sfCoreVmCodeSpec (sfCanonΓL1 L1Mod) ro)
      (sfCanonΓSyncPlain L1Mod L2PlainMod semL2Plain ro)
      [lk_sf_mk_cs_app3, lk_sf_mk_expected_cs_type, lk_sf_mode_v_check_proof]).Has
      "lk_sf_mode_v_check_proof" S_chkPrf)
    {rt wctx e envP wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64}
    {werr0 uc pi cpi : BitVec 32}
    {blk rsl ev roH pm cw cs pins np pExec : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {envData : LkDecodeEnvData} {st : DecodeSt} {roots hBag : Bag} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hExecAddr : ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec)
    (hMvMeta : SfModeVBlobSafeMeta mvM)
    (hMvRoots : SfModeVRootsIn rsl ev roH pm cw cs pes roots)
    (hE : rt ≠ 0#64 → wctx ≠ 0#64 → blk + 296#64 ≠ 0#64 → e ≠ 0#64 → envP ≠ 0#64 →
      ∃ eE : LkExpr, lkDecodeModel.den st e (.expr eE) ∧ roExprNamesDepthOk (lkExprToRo eE))
    (hEnvSafe : envP ≠ 0#64 → sfSafeEnvInv st envP envData)
    (hm : (lkDecodeModel.inv rt st
             (bagAdd (if envP = 0#64 then bagEmpty else envData.bag) (bagAdd hBag roots)) ⋆
           TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
             fuel0 werr0 uc pi cpi cenv cver ⋆
           (if envP = 0#64 then emp else envData.mem st envP) ⋆
           lkDecodeModeVBlkBodyInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np pExec pes mvM
             st hBag ⋆ F) m)
    (hPrfSafe : SfModeVCheckProofSafe S_chkPrf rt blk rsl ev roH pm cw cs pins np pExec pes mvM)
    (hOut : ∀ (rawR : BitVec 64) (werr' : BitVec 32) (envData' : LkDecodeEnvData)
       (st' : DecodeSt) (ex' hBag' : Bag) (m' : Mem 64),
      LkDecodePreservesOn st st' roots (fun _ => True) →
      (envP ≠ 0#64 → sfSafeEnvInv st' envP envData' ∧ envData'.bag = envData.bag) →
      (rawR = 0#64 ∨ ∃ outE : LkExpr, lkDecodeModel.den st' rawR (.expr outE) ∧
        isTaggedScalar rawR = false ∧ lkDataIsGround outE.data = true) →
      (werr' ≠ 0#32 → rawR = 0#64) →
      (lkDecodeModel.inv rt st'
          (bagAdd ex' (bagAdd (if rawR = 0#64 then bagEmpty else bagSingle rawR)
            (bagAdd (if envP = 0#64 then bagEmpty else envData'.bag) (bagAdd hBag' roots)))) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
          fuel0 werr' uc pi cpi cenv cver ⋆
        (if envP = 0#64 then emp else envData'.mem st' envP) ⋆
        lkDecodeModeVBlkBodyInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np pExec pes mvM
          st' hBag' ⋆ F) m' →
      Q (rawR, ()) m') :
    sfCanonΓplain L1Mod L2PlainMod semL2Plain ro "lk_sf_mode_v_cb"
      [i64, i64, i64, i64] [i64] (rt, wctx, e, blk + 296#64, ()) m Q X := by
  apply sfCanonΓplain_has_mode_v_cb_full deps ro hL1Le hndRt hCpM hChkPrf
  dsimp only [lkSfModeVCbSpec]
  have hRetZero : ∀ (werr' : BitVec 32) (envData' : LkDecodeEnvData)
      (st' : DecodeSt) (ex' hBag' : Bag) (m' : Mem 64),
      LkDecodePreservesOn st st' roots (fun _ => True) →
      (envP ≠ 0#64 → sfSafeEnvInv st' envP envData' ∧ envData'.bag = envData.bag) →
      (lkDecodeModel.inv rt st'
          (bagAdd ex' (bagAdd (if envP = 0#64 then bagEmpty else envData'.bag)
            (bagAdd hBag' roots))) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
          fuel0 werr' uc pi cpi cenv cver ⋆
        (if envP = 0#64 then emp else envData'.mem st' envP) ⋆
        lkDecodeModeVBlkBodyInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np pExec pes mvM
          st' hBag' ⋆ F) m' →
      Q (0#64, ()) m' := fun werr' envData' st' ex' hBag' m' hpr hev hm' =>
    hOut 0#64 werr' envData' st' ex' hBag' m' hpr hev (Or.inl rfl) (fun _ => rfl)
      (by simpa [bagAdd_empty_left] using hm')
  by_cases h0 : rt = 0#64 ∨ wctx = 0#64 ∨ blk + 296#64 = 0#64 ∨ e = 0#64
  · rw [ite_eq_left h0]
    exact hRetZero werr0 envData st bagEmpty hBag m (LkDecodePreservesOn.refl _ _ _)
      (fun h => ⟨hEnvSafe h, rfl⟩) (by rwa [bagAdd_empty_left])
  rw [ite_eq_right h0]
  have ⟨hrt0, h01⟩ := not_or.mp h0; have ⟨hw0, h02⟩ := not_or.mp h01
  have ⟨hc0, he0⟩ := not_or.mp h02
  by_cases henv0 : envP = 0#64
  · have hEnv0M : ∃ R0, (cell64 wctx 0#64 ⋆
        (if (0#64 : BitVec 64) = 0#64 then emp else cell64 (0#64 + 48#64) 0#64) ⋆ R0) m := by
      rw [ite_eq_left rfl, sep_emp]; unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hm
      rw [henv0] at hm; exact ⟨_, by framecalc using hm⟩
    obtain ⟨R0, hm0E⟩ := hEnv0M
    refine ⟨0#64, 0#64, R0, hm0E, ?_⟩
    rw [ite_eq_left (Or.inl rfl)]
    exact hRetZero werr0 envData st bagEmpty hBag m (LkDecodePreservesOn.refl _ _ _)
      (fun h => absurd henv0 h) (by rwa [bagAdd_empty_left])
  have hEnvS0 := hEnvSafe henv0
  rw [ite_eq_right henv0, ite_eq_right henv0] at hm
  have hEnvNZM : ∃ R0, (cell64 wctx envP ⋆
      (if envP = 0#64 then emp else cell64 (envP + 48#64) 0#64) ⋆ R0) m := by
    rw [ite_eq_right henv0]
    obtain ⟨mE0, mO0, huE0, hdE0, hE0, hO0⟩ := sep_iff.mp (by fperm hm :
      (envData.mem st envP ⋆
        (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
          fuel0 werr0 uc pi cpi cenv cver ⋆
         lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd hBag roots)) ⋆
         lkDecodeModeVBlkBodyInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np pExec pes mvM
           st hBag ⋆ F)) m)
    obtain ⟨Renv, hmUp0⟩ := envData.upEnv_zero (R := emp) (by rwa [sep_emp])
    have hComb0 := sep_iff.mpr ⟨mE0, mO0, huE0, hdE0, hmUp0, hO0⟩
    unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hComb0
    exact ⟨_, by framecalc using hComb0⟩
  obtain ⟨R0, hmEnv0⟩ := hEnvNZM
  refine ⟨envP, 0#64, R0, hmEnv0, ?_⟩
  rw [ite_eq_right (by intro h; rcases h with h | h; exact henv0 h; exact h rfl)]
  obtain ⟨mInv, mRest, hu, hd, hInv, hRest⟩ := sep_iff.mp (by fperm hm :
    (lkDecodeModeVBlkBodyInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np pExec pes mvM
      st hBag ⋆
      (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd hBag roots)) ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
         fuel0 werr0 uc pi cpi cenv cver ⋆ envData.mem st envP ⋆ F)) m)
  rcases hInv with ⟨hnp1, hnpLe, hpins0, hpesL, hDen0, mvTc, mvEnv, hBagEq0, hMvSafe0, hmBlk⟩
  obtain ⟨mTc0, mMid0, huM, hdM, hTcM0, hMidRest0⟩ := sep_iff.mp (by fperm hmBlk :
    (mvTc.mem st blk rt 0#64 mvEnv ⋆
      (lkDecodeModeVBlkBodyMidMem blk rsl ev roH pm cw cs pins np pExec ⋆
       univPinArrayMem pins pes)) mInv)
  obtain ⟨mMd, mPn, huP, hdP, ⟨t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12, hMid0⟩, hPn0⟩ :=
    sep_iff.mp hMidRest0
  have hmUnp : (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd hBag roots)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
        fuel0 werr0 uc pi cpi cenv cver ⋆ envData.mem st envP ⋆
      mvTc.mem st blk rt 0#64 mvEnv ⋆ lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
      lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
      lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
        roH pm cw cs pExec u8 u9 u10 u11 u12 ⋆
      univPinArrayMem pins pes ⋆ F) m := by
    have h1 := sep_iff.mpr ⟨mInv, mRest, hu, hd,
      sep_iff.mpr ⟨mTc0, mMid0, huM, hdM, hTcM0, sep_iff.mpr ⟨mMd, mPn, huP, hdP, hMid0, hPn0⟩⟩,
      hRest⟩
    framecalc using h1
  refine ⟨blk, blk + 216#64, blk + 248#64, roH, pm, cw, cs, pExec, u8, u9, u10, u11, u12, _,
    by framecalc using hmUnp, ?_⟩
  by_cases hmBad : blk = 0#64 ∨ blk + 216#64 = 0#64 ∨ blk + 248#64 = 0#64 ∨ pExec = 0#64 ∨ pm = 0#64
  · rw [ite_eq_left hmBad]
    exact hRetZero werr0 envData st bagEmpty hBag m (LkDecodePreservesOn.refl _ _ _)
      (fun _ => ⟨hEnvS0, rfl⟩)
      (by rw [ite_eq_right henv0, ite_eq_right henv0, bagAdd_empty_left]; exact hm)
  rw [ite_eq_right hmBad]
  have ⟨hblk0, hb1⟩ := not_or.mp hmBad; have ⟨h216, hb2⟩ := not_or.mp hb1
  have ⟨h248, hb3⟩ := not_or.mp hb2; have ⟨hpEx0, hpm0⟩ := not_or.mp hb3
  refine ⟨rsl, ev, _, by unfold lkSfHookCfgMem at hmUnp; framecalc using hmUnp, ?_⟩
  have hPackCur : ∀ (t0' : BitVec 32) (t2' t3' t4' t5' t6' : BitVec 64)
      (envD' : LkDecodeEnvData) (mX : Mem 64),
      envD'.bag = envData.bag → sfSafeEnvInv st envP envD' →
      (lkDecodeModel.inv rt st (bagAdd envD'.bag (bagAdd hBag roots)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
          fuel0 werr0 uc pi cpi cenv cver ⋆ envD'.mem st envP ⋆
        mvTc.mem st blk rt 0#64 mvEnv ⋆ lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
        lkSfWpTriggerMem (blk + 248#64) t0' t1 t2' t3' t4' t5' t6' ⋆
        lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
          roH pm cw cs pExec u8 u9 u10 u11 u12 ⋆
        univPinArrayMem pins pes ⋆ F) mX →
      Q (0#64, ()) mX := fun t0' t2' t3' t4' t5' t6' envD' mX hbg' hES' hmX => by
    have hMidX : (lkDecodeModeVBlkBodyMidMem blk rsl ev roH pm cw cs pins np pExec ⋆
        (mvTc.mem st blk rt 0#64 mvEnv ⋆ univPinArrayMem pins pes ⋆
         lkDecodeModel.inv rt st (bagAdd envD'.bag (bagAdd hBag roots)) ⋆
         TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
           fuel0 werr0 uc pi cpi cenv cver ⋆ envD'.mem st envP ⋆ F)) mX :=
      sep_mono (P := lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
        lkSfWpTriggerMem (blk + 248#64) t0' t1 t2' t3' t4' t5' t6' ⋆
        lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
          roH pm cw cs pExec u8 u9 u10 u11 u12)
        (fun _ h => ⟨t0', t1, t2', t3', t4', t5', t6', u8, u9, u10, u11, u12, h⟩)
        (by framecalc using hmX)
    have hBodyX : (lkDecodeModeVBlkBodyInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np pExec
        pes mvM st hBag ⋆
        (lkDecodeModel.inv rt st (bagAdd envD'.bag (bagAdd hBag roots)) ⋆
         TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
           fuel0 werr0 uc pi cpi cenv cver ⋆ envD'.mem st envP ⋆ F)) mX :=
      sep_mono (P := mvTc.mem st blk rt 0#64 mvEnv ⋆
        lkDecodeModeVBlkBodyMidMem blk rsl ev roH pm cw cs pins np pExec ⋆
        univPinArrayMem pins pes)
        (fun _ h => ⟨hnp1, hnpLe, hpins0, hpesL, hDen0, mvTc, mvEnv, hBagEq0, hMvSafe0, h⟩)
        (by framecalc using hMidX)
    exact hRetZero werr0 envD' st bagEmpty hBag mX (LkDecodePreservesOn.refl _ _ _)
      (fun _ => ⟨hES', hbg'⟩)
      (by rw [ite_eq_right henv0, ite_eq_right henv0, bagAdd_empty_left]; framecalc using hBodyX)
  -- Split `lkDecodeModel.inv` ONCE so Gates 1 & 3 share the exact `mObj`!
  obtain ⟨w, mObj, hRo, _, _, _, hmSp, hRepack⟩ := lkDecodeInv_split_mObj (by fperm hmUnp :
    (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd hBag roots)) ⋆
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
        fuel0 werr0 uc pi cpi cenv cver ⋆ envData.mem st envP ⋆
       mvTc.mem st blk rt 0#64 mvEnv ⋆ lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
       lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
       lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
         roH pm cw cs pExec u8 u9 u10 u11 u12 ⋆
       univPinArrayMem pins pes ⋆ F)) m)
  obtain ⟨eE, heDen, heDep⟩ := hE hrt0 hw0 hc0 he0 henv0
  have hRslOpt : ∃ rslNm : LkName,
      rsl = 0#64 ∨ (lkDecodeModel.denName st rsl rslNm ∧ (lkNameToRo rslNm).depth ≤ 64) := by
    cases hr : mvM.rslWpName with
    | none =>
      have h0 := hDen0.1; rw [hr] at h0; exact ⟨.anonymous, Or.inl h0⟩
    | some nm =>
      have h1 := hDen0.1; rw [hr] at h1
      exact ⟨nm, Or.inr ⟨h1.2, hMvMeta.1 nm hr⟩⟩
  have hEvOpt : ∃ evNm : LkName,
      ev = 0#64 ∨ (lkDecodeModel.denName st ev evNm ∧ (lkNameToRo evNm).depth ≤ 64) := by
    cases hv : mvM.evalWpName with
    | none =>
      have h0 := hDen0.2.1; rw [hv] at h0; exact ⟨.anonymous, Or.inl h0⟩
    | some nm =>
      have h1 := hDen0.2.1; rw [hv] at h1
      exact ⟨nm, Or.inr ⟨h1.2, hMvMeta.2.1 nm hv⟩⟩
  obtain ⟨rslNm, hRslN⟩ := hRslOpt; obtain ⟨evNm, hEvN⟩ := hEvOpt
  -- Gate 1: discharge REAL `lk_ro_recognize_wp_trigger` on `mObj`!
  refine lkRoRecognizeWpTrigger_mObj_total_safe h248 hRo heDen heDep hRslN hEvN
    (by framecalc using hmSp) fun trRc kind' pN iN sL fu pf m1 htrOk hm1 => ?_
  dsimp only
  have hRep1 : ∀ (regs' : List RegionEntry) (mX : Mem 64),
      (MultiHeapInv rt regs' w.live ⋆ lkRtMetaMem rt w.rm ⋆
       lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
       Eq mObj ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
         fuel0 werr0 uc pi cpi cenv cver ⋆ envData.mem st envP ⋆
       mvTc.mem st blk rt 0#64 mvEnv ⋆ lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
       lkSfWpTriggerMem (blk + 248#64) kind' t1 pN iN sL fu pf ⋆
       lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
         roH pm cw cs pExec u8 u9 u10 u11 u12 ⋆
       univPinArrayMem pins pes ⋆ F) mX →
      (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd hBag roots)) ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
         fuel0 werr0 uc pi cpi cenv cver ⋆ envData.mem st envP ⋆
       mvTc.mem st blk rt 0#64 mvEnv ⋆ lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
       lkSfWpTriggerMem (blk + 248#64) kind' t1 pN iN sL fu pf ⋆
       lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
         roH pm cw cs pExec u8 u9 u10 u11 u12 ⋆
       univPinArrayMem pins pes ⋆ F) mX := fun regs' mX hmX => by
    have h := hRepack regs' (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
        fuel0 werr0 uc pi cpi cenv cver ⋆ envData.mem st envP ⋆
      mvTc.mem st blk rt 0#64 mvEnv ⋆ lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
      lkSfWpTriggerMem (blk + 248#64) kind' t1 pN iN sL fu pf ⋆
      lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
        roH pm cw cs pExec u8 u9 u10 u11 u12 ⋆
      univPinArrayMem pins pes ⋆ F) mX (by framecalc using hmX)
    framecalc using h
  by_cases hrc : trRc ≠ 0#32
  · rw [ite_eq_left hrc]
    exact hPackCur kind' pN iN sL fu pf envData m1 rfl hEnvS0
      (hRep1 w.regs m1 (by framecalc using hm1))
  rw [ite_eq_right hrc]
  obtain ⟨tr, hkEq, hpRo, hiRo, _, _, hpfRo, hpfDep⟩ := htrOk (Classical.not_not.mp hrc)
  refine ⟨kind', _, by unfold lkSfWpTriggerMem at hm1; framecalc using hm1, ?_⟩
  by_cases hkBad : kind' ≠ 2#32 ∧ kind' ≠ 3#32
  · rw [ite_eq_left hkBad]
    exact hPackCur kind' pN iN sL fu pf envData m1 rfl hEnvS0
      (hRep1 w.regs m1 (by framecalc using hm1))
  rw [ite_eq_right hkBad]
  have hk23 : kind' = 2#32 ∨ kind' = 3#32 := by
    by_cases h2 : kind' = 2#32; · exact Or.inl h2
    exact Or.inr (Classical.byContradiction fun h3 => hkBad ⟨h2, h3⟩)
  have hRoCell : ∃ Rr1,
      (if kind' = 2#32 then cell64 (blk + 296#64 + 24#64) roH ⋆ Rr1 else Rr1) m1 := by
    by_cases h2 : kind' = 2#32
    · unfold lkSfModeVCtxMem at hm1; exact ⟨_, by rw [ite_eq_left h2]; framecalc using hm1⟩
    · exact ⟨fun _ => True, by rw [ite_eq_right h2]; trivial⟩
  obtain ⟨Rr1, hmRr1⟩ := hRoCell
  refine ⟨roH, Rr1, hmRr1, ?_⟩
  by_cases hroBad : kind' = 2#32 ∧ roH = 0#64
  · rw [ite_eq_left hroBad]
    exact hPackCur kind' pN iN sL fu pf envData m1 rfl hEnvS0
      (hRep1 w.regs m1 (by framecalc using hm1))
  rw [ite_eq_right hroBad]
  have hroNz : kind' = 2#32 → roH ≠ 0#64 := fun h2 h0 => hroBad ⟨h2, h0⟩
  -- Enter `lkSfModeVCbGatesSpec`: Gate 3 (`lk_sf_check_expr_std3`) on the SAME `mObj`!
  dsimp only [lkCps, lkSfModeVCbGatesSpec]
  refine ⟨envP, blk + 216#64, blk + 248#64, pf, _, by
    unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem lkSfModeVCtxMem lkSfWpTriggerMem at hm1
    framecalc using hm1, ?_⟩
  refine lkSfCheckExprStd3_mObj_total_safe hEnvS0 hRo hpfRo hpfDep (by framecalc using hm1)
    fun stdOk regs1 m2 hm2 => ?_
  have hm2Inv := hRep1 regs1 m2 (by framecalc using hm2)
  dsimp only
  by_cases hso : stdOk = 0#32
  · rw [ite_eq_left hso]
    exact hPackCur kind' pN iN sL fu pf envData m2 rfl hEnvS0 hm2Inv
  rw [ite_eq_right hso]
  refine ⟨pins, np, _, by unfold lkSfHookCfgMem at hm2Inv; framecalc using hm2Inv, ?_⟩
  -- Gate 2: discharge REAL `lk_sf_verify_env_pinned`!
  refine lkSfVerifyEnvPinned_decode_total_safe hnpLe hpesL hDen0.2.2.2.2.2.2 hEnvS0
    (by framecalc using hm2Inv) fun pinOk envData1 m3 hbg1 hEnvS1 hm3 => ?_
  dsimp only
  by_cases hpo : pinOk = 0#32
  · rw [ite_eq_left hpo]
    exact hPackCur kind' pN iN sL fu pf envData1 m3 hbg1 hEnvS1 (by rw [hbg1]; framecalc using hm3)
  rw [ite_eq_right hpo]
  -- Isolated proof-check boundary: `lk_sf_mode_v_check_proof` (`SfModeVCheckProofSafe`)!
  dsimp only [lkCps, lkSfModeVExecSpec]
  refine hPrfSafe wctx envP wcE wcC wcL dcE dcC dcL fuel0 cenv cver werr0 uc pi cpi
    kind' t1 pN iN sL fu pf u8 u9 u10 u11 u12 tr mObj envData1 st roots hBag mvTc mvEnv F m3 _
    hrt0 hw0 henv0 hblk0 hpEx0 hpm0 hk23 hroNz hRo hpRo hiRo hpfRo hpfDep hEnvS1 hDen0 hBagEq0
    hMvSafe0 (by rw [hbg1]; framecalc using hm3)
    fun prfOk werr' envData' st' ex' hBag' mvTc' mvEnv' u8' u9' u10' u11' u12' m4
        hpr' hEnvS' hbg' hDen' hBagEq' hMvSafe' hPrfOk hm4 => ?_
  dsimp only
  have hRepackBody : ∀ (st'' : DecodeSt) (u8'' u9'' : BitVec 64) (mX : Mem 64)
      (R_out : Mem 64 → Prop),
      LkDecodePreservesOn st' st'' (bagAdd ex' (bagAdd envData'.bag (bagAdd hBag' roots)))
        (fun _ => True) →
      (mvTc'.mem st' blk rt 0#64 mvEnv' ⋆ lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
       lkSfWpTriggerMem (blk + 248#64) kind' t1 pN iN sL fu pf ⋆
       lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
         roH pm cw cs pExec u8'' u9'' u10' u11' u12' ⋆
       univPinArrayMem pins pes ⋆ R_out) mX →
      (lkDecodeModeVBlkBodyInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np pExec pes mvM
        st'' hBag' ⋆ R_out) mX := by
    intro st'' u8'' u9'' mX R_out hp'' hmX
    have hMidX : (lkDecodeModeVBlkBodyMidMem blk rsl ev roH pm cw cs pins np pExec ⋆
        (mvTc'.mem st' blk rt 0#64 mvEnv' ⋆ univPinArrayMem pins pes ⋆ R_out)) mX :=
      sep_mono (P := lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
        lkSfWpTriggerMem (blk + 248#64) kind' t1 pN iN sL fu pf ⋆
        lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
          roH pm cw cs pExec u8'' u9'' u10' u11' u12')
        (fun _ h => ⟨kind', t1, pN, iN, sL, fu, pf, u8'', u9'', u10', u11', u12', h⟩)
        (by framecalc using hmX)
    have hBody' : (lkDecodeModeVBlkBodyInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np pExec
        pes mvM st' hBag' ⋆ R_out) mX :=
      sep_mono (P := mvTc'.mem st' blk rt 0#64 mvEnv' ⋆
        lkDecodeModeVBlkBodyMidMem blk rsl ev roH pm cw cs pins np pExec ⋆
        univPinArrayMem pins pes)
        (fun _ h => ⟨hnp1, hnpLe, hpins0, hpesL, hDen', mvTc', mvEnv', hBagEq', hMvSafe', h⟩)
        (by framecalc using hMidX)
    exact sep_mono (fun mH hH => lkDecodeModeVBlkBodyInv_safe_local hblk0 hMvRoots hH
      (hp''.mono (fun _ h => bagAdd_pos_right (bagAdd_pos_right h)) (fun _ _ => trivial))) hBody'
  by_cases hco : prfOk = 0#32
  · rw [ite_eq_left hco]
    have hmPack := hRepackBody st' u8' u9' m4 _ (LkDecodePreservesOn.refl _ _ _)
      (by framecalc using hm4)
    exact hRetZero werr' envData' st' ex' hBag' m4 hpr' (fun _ => ⟨hEnvS', hbg'.trans hbg1⟩)
      (by rw [ite_eq_right henv0, ite_eq_right henv0]; framecalc using hmPack)
  rw [ite_eq_right hco]
  obtain ⟨hwerr0', hpDen', hiDen'⟩ := hPrfOk hco
  -- Extract `roH` and `pm` denotations & groundness from `hDen'` + `hMvMeta`!
  have hPmOpt : ∃ pE : LkExpr, lkDecodeModel.den st' pm (.expr pE) ∧ 0 < roots pm ∧
      lkDataIsGround pE.data = true := by
    cases hpm : mvM.prodMkHead with
    | none =>
      have h0 := hDen'.2.2.2.1; rw [hpm] at h0; exact absurd h0 hpm0
    | some pE =>
      have h1 := hDen'.2.2.2.1; rw [hpm] at h1
      have hrtP : 0 < roots pm := hMvRoots pm (by
        unfold sfModeVRootsBag; rw [bagOfOpt_ne_zero hpm0]
        exact bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
          (bagAdd_pos_left (bagSingle_pos _)))))
      exact ⟨pE, h1.2, hrtP, hMvMeta.2.2.2 pE hpm⟩
  obtain ⟨pE, hpEDen, hpERoot, hpEGnd⟩ := hPmOpt
  have hRoOpt : ∃ rE : LkExpr, kind' = 2#32 →
      lkDecodeModel.den st' roH (.expr rE) ∧ 0 < roots roH ∧ lkDataIsGround rE.data = true := by
    cases hro : mvM.resOkHead with
    | none =>
      exact ⟨.sort .zero, fun hk2 => by
        have h0 := hDen'.2.2.1; rw [hro] at h0; exact absurd h0 (hroNz hk2)⟩
    | some rE =>
      refine ⟨rE, fun hk2 => ?_⟩
      have h1 := hDen'.2.2.1; rw [hro] at h1
      have hrtR : 0 < roots roH := hMvRoots roH (by
        unfold sfModeVRootsBag; rw [bagOfOpt_ne_zero (hroNz hk2)]
        exact bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _))))
      exact ⟨h1.2, hrtR, hMvMeta.2.2.1 rE hro⟩
  obtain ⟨rE, hrEInfo⟩ := hRoOpt
  have hmJit : (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd envData'.bag (bagAdd hBag' roots))) ⋆
      cell64 (blk + 296#64 + 16#64) (blk + 248#64) ⋆ cell64 (blk + 296#64 + 24#64) roH ⋆
      cell64 (blk + 296#64 + 32#64) pm ⋆ cell64 (blk + 296#64 + 56#64) pExec ⋆
      cell64 (blk + 296#64 + 64#64) u8' ⋆ cell64 (blk + 296#64 + 72#64) u9' ⋆
      cell64 (blk + 248#64 + 8#64) pN ⋆ cell64 (blk + 248#64 + 16#64) iN ⋆
      cell64 (blk + 248#64 + 24#64) sL ⋆
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
         fuel0 werr' uc pi cpi cenv cver ⋆ envData'.mem st' envP ⋆
       mvTc'.mem st' blk rt 0#64 mvEnv' ⋆ lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
       cell (t := i32) (blk + 248#64) kind' ⋆ cell (t := i32) (blk + 248#64 + 4#64) t1 ⋆
       cell64 (blk + 248#64 + 32#64) fu ⋆ cell64 (blk + 248#64 + 40#64) pf ⋆
       cell64 (blk + 296#64) blk ⋆ cell64 (blk + 296#64 + 8#64) (blk + 216#64) ⋆
       cell64 (blk + 296#64 + 40#64) cw ⋆ cell64 (blk + 296#64 + 48#64) cs ⋆
       cell64 (blk + 296#64 + 80#64) u10' ⋆ cell64 (blk + 296#64 + 88#64) u11' ⋆
       cell64 (blk + 296#64 + 96#64) u12' ⋆ univPinArrayMem pins pes ⋆ F)) m4 := by
    unfold lkSfModeVCtxMem lkSfWpTriggerMem at hm4; framecalc using hm4
  refine lkSfModeVRunJit_decode_total_safe hL1Le hndRt hExecAddr hpDen' hiDen'
    (fun hk2 => let ⟨h1, h2, h3⟩ := hrEInfo hk2
      ⟨h1, bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right h2)), h3⟩)
    hpEDen (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hpERoot))) hpEGnd hmJit
    fun res st'' ex'' m5 hp'' hRes hm5 => ?_
  have hmBody5 : (lkDecodeModeVBlkBodyInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np pExec
      pes mvM st'' hBag' ⋆
      (lkDecodeModel.inv rt st''
         (bagAdd ex'' (bagAdd (if res = 0#64 then bagEmpty else bagSingle res)
           (bagAdd ex' (bagAdd envData'.bag (bagAdd hBag' roots))))) ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
         fuel0 werr' uc pi cpi cenv cver ⋆ envData'.mem st' envP ⋆ F)) m5 := by
    refine hRepackBody st'' 0#64 0#64 m5 _ hp'' ?_
    unfold lkSfModeVCtxMem lkSfWpTriggerMem; framecalc using hm5
  obtain ⟨hEnvS'', hmE5⟩ := mvAll_envData_preserve_all (m := m5) hEnvS'
    (fun q v hq hd => hp''.1 q v (bagAdd_pos_right (bagAdd_pos_left hq)) hd)
    (fun q sz tk hl => hp''.2 q sz tk trivial hl)
    (by framecalc using hmBody5 : (envData'.mem st' envP ⋆
      (lkDecodeModeVBlkBodyInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np pExec
        pes mvM st'' hBag' ⋆
       lkDecodeModel.inv rt st''
         (bagAdd ex'' (bagAdd (if res = 0#64 then bagEmpty else bagSingle res)
           (bagAdd ex' (bagAdd envData'.bag (bagAdd hBag' roots))))) ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
         fuel0 werr' uc pi cpi cenv cver ⋆ F)) m5)
  have hba : bagAdd ex'' (bagAdd (if res = 0#64 then bagEmpty else bagSingle res)
        (bagAdd ex' (bagAdd envData'.bag (bagAdd hBag' roots)))) =
      bagAdd (bagAdd ex'' ex') (bagAdd (if res = 0#64 then bagEmpty else bagSingle res)
        (bagAdd envData'.bag (bagAdd hBag' roots))) := by funext q; simp only [bagAdd]; omega
  rw [hba] at hmE5
  have hpTot : LkDecodePreservesOn st st'' roots (fun _ => True) :=
    hpr'.trans (hp''.mono (fun _ h => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right h)))
      (fun _ _ => trivial))
  by_cases hres0 : res = 0#64
  · rw [ite_eq_left hres0]; subst hres0; rw [ite_eq_left rfl, bagAdd_empty_left] at hmE5
    refine ⟨hRetZero werr' envData' st'' (bagAdd ex'' ex') hBag' m5 hpTot
        (fun _ => ⟨hEnvS'', hbg'.trans hbg1⟩)
        (by rw [ite_eq_right henv0, ite_eq_right henv0]; framecalc using hmE5),
      mvAll_sfPropOom_wctx (by framecalc using hmE5) fun m6 hm6 =>
        hRetZero 1#32 envData' st'' (bagAdd ex'' ex') hBag' m6 hpTot
          (fun _ => ⟨hEnvS'', hbg'.trans hbg1⟩)
          (by rw [ite_eq_right henv0, ite_eq_right henv0]; framecalc using hm6)⟩
  · rw [ite_eq_right hres0]
    exact hOut res werr' envData' st'' (bagAdd ex'' ex') hBag' m5 hpTot
      (fun _ => ⟨hEnvS'', hbg'.trans hbg1⟩) hRes (fun hne => absurd hwerr0' hne)
      (by rw [ite_eq_right henv0, ite_eq_right henv0]; framecalc using hmE5)

/-- **`[P0-1]` `lk_sf_mode_v_cb` Directly Inhabits `SfModeVAccelCbTotalSafe`:**
for ANY callback dispatch environment `Ψ` binding `pCb` to compiled `lk_sf_mode_v_cb` in
`sfCanonΓplain`, `pCb` satisfies the exact disjoint-hooks `SfModeVAccelCbTotalSafe` contract
over `lkDecodeModeVBlkBodyInv sfSafeMvTcInv` consumed by `lkTcAccelDispatch_modeV_total_safe`! -/
theorem lkSfModeVCb_satisfies_accelCbTotalSafe {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {Ψ : CodeSpecEnv}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {S_chkPrf : Spec [i64, i64, i64] [i32]} (hCpM : SpecMono S_chkPrf)
    (hChkPrf : (foldFnEnv ro (sfCoreVmCodeSpec (sfCanonΓL1 L1Mod) ro)
      (sfCanonΓSyncPlain L1Mod L2PlainMod semL2Plain ro)
      [lk_sf_mk_cs_app3, lk_sf_mk_expected_cs_type, lk_sf_mode_v_check_proof]).Has
      "lk_sf_mode_v_check_proof" S_chkPrf)
    {rt blk rsl ev roH pm cw cs pins np pCb pExec : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    (hExecAddr : ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec)
    (hMvMeta : SfModeVBlobSafeMeta mvM)
    (hΨ : ∀ xs m Q X,
      sfCanonΓplain L1Mod L2PlainMod semL2Plain ro "lk_sf_mode_v_cb"
        [i64, i64, i64, i64] [i64] xs m Q X →
      Ψ pCb [i64, i64, i64, i64] [i64] xs m Q X)
    (hPrfSafe : SfModeVCheckProofSafe S_chkPrf rt blk rsl ev roH pm cw cs pins np pExec pes mvM) :
    SfModeVAccelCbTotalSafe Ψ rt pCb (blk + 296#64)
      (lkDecodeModeVBlkBodyInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np pExec pes mvM)
      (SfModeVRootsIn rsl ev roH pm cw cs pes) := by
  intro wctx e envP wcE wcC wcL dcE dcC dcL fuel0 cenv cver werr0 uc pi cpi envData
    st roots hBag F_cb m Q _ _ _ _ hMvRoots hE _ hEnvSafe hm hOut
  exact hΨ _ m Q _ (lkSfModeVCb_total_safe deps ro hL1Le hndRt hCpM hChkPrf hExecAddr hMvMeta
    hMvRoots (fun _ _ _ _ _ => hE) hEnvSafe hm hPrfSafe hOut)

/-! ## 4. Live-Path `lk_tc_accel_dispatch` & Split-Body `SfDeclStepTotalSafe` + Arena Capstones -/

private theorem mvAll_accelDispatch_free_finish
    {tc stPtr rt envP fuel0 hooks cb cbCtx raw cenv cver curE1 curE2 curNm : BitVec 64}
    {inHook wpMode curErr curPad : BitVec 32} {cap : Nat}
    {HookBodyInv : DecodeSt → Bag → Mem 64 → Prop}
    {H : LkHeapMap} {rawMap : RawMap} {envData : LkDecodeEnvData} {roots : Bag}
    {F : Mem 64 → Prop} {Q : Post [i64]}
    (hh0 : hooks ≠ 0#64) (hrawNone : rawMap raw = none) (h96Cap : 96 ≤ cap)
    (hfitRaw : raw.toNat + cap < 2 ^ 64)
    (hRawPres01 : ∀ q sz tk, lkDecodeModel.rawLive (H, rawMap) q sz tk →
      lkDecodeModel.rawLive (H, rawMap.insert raw cap) q sz tk)
    (hBodyLocal : SfHookInvLocal roots HookBodyInv)
    (hOut : ∀ (res : BitVec 64) (hits' misses' rej' : BitVec 64) (curErr' : BitVec 32)
       (envData' : LkDecodeEnvData) (st' : DecodeSt) (ex' hBag' : Bag) (m' : Mem 64),
      LkDecodePreservesOn (H, rawMap) st' roots (fun _ => True) →
      (envP ≠ 0#64 → sfSafeEnvInv st' envP envData' ∧ envData'.bag = envData.bag) →
      (res = 0#64 ∨ ∃ outE : LkExpr, lkDecodeModel.den st' res (.expr outE) ∧
        isTaggedScalar res = false ∧ lkDataIsGround outE.data = true) →
      (lkDecodeModel.inv rt st'
          (bagAdd ex' (bagAdd (if res = 0#64 then bagEmpty else bagSingle res)
            (bagAdd (if envP = 0#64 then bagEmpty else envData'.bag) (bagAdd hBag' roots)))) ⋆
        cell64 tc stPtr ⋆ cell64 stPtr rt ⋆ cell64 (stPtr + 16#64) envP ⋆
        cell64 (tc + 64#64) fuel0 ⋆
        lkKernelDiagMem (tc + 72#64) curErr' curPad curE1 curE2 curNm ⋆
        cell64 (tc + 104#64) hooks ⋆
        (if envP = 0#64 then emp else envData'.mem st' envP) ⋆
        (if hooks = 0#64 then emp
         else lkAccelHooksMem hooks cb cbCtx inHook wpMode hits' misses' rej' ⋆
              HookBodyInv st' hBag') ⋆ F) m' →
      Q (res, ()) m')
    (r : BitVec 64) (werr' : BitVec 32) (hits' misses' rej' : BitVec 64)
    (envData' : LkDecodeEnvData) (st' : DecodeSt) (ex' hBag' : Bag) (m3 : Mem 64)
    (hp1' : LkDecodePreservesOn (H, rawMap.insert raw cap) st' roots (fun _ => True))
    (hrawL' : lkDecodeModel.rawLive st' raw cap cap)
    (hEnv' : envP ≠ 0#64 → sfSafeEnvInv st' envP envData' ∧ envData'.bag = envData.bag)
    (hRes' : r = 0#64 ∨ ∃ outE : LkExpr, lkDecodeModel.den st' r (.expr outE) ∧
      isTaggedScalar r = false ∧ lkDataIsGround outE.data = true)
    (hWerr' : werr' ≠ 0#32 → r = 0#64)
    (hm3 : (lkDecodeModel.inv rt st'
        (bagAdd ex' (bagAdd (if r = 0#64 then bagEmpty else bagSingle r)
          (bagAdd (if envP = 0#64 then bagEmpty else envData'.bag) (bagAdd hBag' roots)))) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem raw envP 0#64 0#64 0#64 0#64 0#64 0#64
        fuel0 werr' 0#32 1#32 1#32 cenv cver ⋆
      region (raw + 96#64) (cap - 96) ⋆
      cell64 tc stPtr ⋆ cell64 stPtr rt ⋆ cell64 (stPtr + 16#64) envP ⋆
      cell64 (tc + 64#64) fuel0 ⋆
      lkKernelDiagMem (tc + 72#64) curErr curPad curE1 curE2 curNm ⋆
      cell64 (tc + 104#64) hooks ⋆
      (if envP = 0#64 then emp else envData'.mem st' envP) ⋆
      lkAccelHooksMem hooks cb cbCtx inHook wpMode hits' misses' rej' ⋆
      HookBodyInv st' hBag' ⋆ F) m3) :
    ∃ (fuelOld fuelNew : BitVec 64) (werr : BitVec 32)
      (e' wcE wcC wcL dcE dcC dcL cenv' cver' : BitVec 64)
      (uc' pi' cpi' : BitVec 32) (R3 : Mem 64 → Prop),
      (cell64 (tc + 64#64) fuelOld ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem raw e' wcE wcC wcL dcE dcC dcL
          fuelNew werr uc' pi' cpi' cenv' cver' ⋆ R3) m3 ∧
      ∀ m4, (cell64 (tc + 64#64) fuelNew ⋆ region raw 96 ⋆ R3) m4 →
        c0MheapFreeSpec (rt, raw, ()) m4 (fun () m5 =>
          if werr ≠ 0#32 then
            let ec := lkWhnfErrToTcErr werr
            if r ≠ 0#64 then
              lkDecCoreSpec (rt, r, ()) m5 (fun _ m6 =>
                lkTcSetErrSpec (tc, ec, 0#64, 0#64, 0#64, ()) m6
                  (fun () m7 => Q (0#64, ()) m7) (fun _ _ _ _ => False))
                (fun _ _ _ _ => False)
            else
              lkTcSetErrSpec (tc, ec, 0#64, 0#64, 0#64, ()) m5
                (fun () m6 => Q (0#64, ()) m6) (fun _ _ _ _ => False)
          else Q (r, ()) m5) (fun _ _ _ _ => False) := by
  refine ⟨fuel0, fuel0, werr', envP, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, cenv, cver,
    0#32, 1#32, 1#32, _, by framecalc using hm3, fun m4 hm4 => ?_⟩
  obtain ⟨mR96, mRest4, huR96, hdjR96, hR96, hRest4⟩ := sep_iff.mp (by framecalc using hm4 :
    (region raw 96 ⋆ (HookBodyInv st' hBag' ⋆
      ((if envP = 0#64 then emp else envData'.mem st' envP) ⋆
       (lkDecodeModel.inv rt st'
          (bagAdd ex' (bagAdd (if r = 0#64 then bagEmpty else bagSingle r)
            (bagAdd (if envP = 0#64 then bagEmpty else envData'.bag) (bagAdd hBag' roots)))) ⋆
        region (raw + 96#64) (cap - 96) ⋆ cell64 tc stPtr ⋆ cell64 stPtr rt ⋆
        cell64 (stPtr + 16#64) envP ⋆ cell64 (tc + 64#64) fuel0 ⋆
        lkKernelDiagMem (tc + 72#64) curErr curPad curE1 curE2 curNm ⋆
        cell64 (tc + 104#64) hooks ⋆
        lkAccelHooksMem hooks cb cbCtx inHook wpMode hits' misses' rej' ⋆ F)))) m4)
  obtain ⟨mH4, mRest4b, huH4, hdH4, hH4, hRest4b⟩ := sep_iff.mp hRest4
  obtain ⟨mE4, mRest4c, huE4, hdE4, hE4, hRest4c⟩ := sep_iff.mp hRest4b
  have hrawInR96 : raw ∈ mR96 := region_mem_base (n := 96) (by decide) hR96
  have hNotInH4 : raw ∉ mH4 := fun hin => by
    have hinR : raw ∈ mRest4 := by rw [← huH4, union_eq, mem_union_iff]; exact Or.inl hin
    exact ExtHashMap.eq_empty_iff_forall_not_mem.mp hdjR96 raw
      (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hrawInR96, hinR⟩)
  have hesNe4 : envP ≠ 0#64 → envData'.es ≠ 0#64 → envData'.es ≠ raw := fun hp hnz heq => by
    have hE4' := hE4; rw [ite_eq_right hp] at hE4'
    have hinE : raw ∈ mE4 := heq ▸ mvAll_envData_es_mem hnz hE4'
    have hinR : raw ∈ mRest4 := by
      rw [← huH4, union_eq, mem_union_iff]; right
      rw [← huE4, union_eq, mem_union_iff]; exact Or.inl hinE
    exact ExtHashMap.eq_empty_iff_forall_not_mem.mp hdjR96 raw
      (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hrawInR96, hinR⟩)
  have hm4Eq : (region raw 96 ⋆ Eq mH4 ⋆ Eq mE4 ⋆
      (lkDecodeModel.inv rt st'
          (bagAdd ex' (bagAdd (if r = 0#64 then bagEmpty else bagSingle r)
            (bagAdd (if envP = 0#64 then bagEmpty else envData'.bag) (bagAdd hBag' roots)))) ⋆
       region (raw + 96#64) (cap - 96) ⋆ cell64 tc stPtr ⋆ cell64 stPtr rt ⋆
       cell64 (stPtr + 16#64) envP ⋆ cell64 (tc + 64#64) fuel0 ⋆
       lkKernelDiagMem (tc + 72#64) curErr curPad curE1 curE2 curNm ⋆
       cell64 (tc + 104#64) hooks ⋆
       lkAccelHooksMem hooks cb cbCtx inHook wpMode hits' misses' rej' ⋆ F)) m4 := by
    have h0 := sep_iff.mpr ⟨mR96, mRest4, huR96, hdjR96, hR96,
      sep_iff.mpr ⟨mH4, mRest4b, huH4, hdH4, rfl,
        sep_iff.mpr ⟨mE4, mRest4c, huE4, hdE4, rfl, hRest4c⟩⟩⟩
    framecalc using h0
  have hm4Cap : (lkDecodeModel.inv rt st'
      (bagAdd ex' (bagAdd (if r = 0#64 then bagEmpty else bagSingle r)
        (bagAdd (if envP = 0#64 then bagEmpty else envData'.bag) (bagAdd hBag' roots)))) ⋆
      region raw cap ⋆
      (Eq mH4 ⋆ Eq mE4 ⋆ cell64 tc stPtr ⋆ cell64 stPtr rt ⋆ cell64 (stPtr + 16#64) envP ⋆
       cell64 (tc + 64#64) fuel0 ⋆
       lkKernelDiagMem (tc + 72#64) curErr curPad curE1 curE2 curNm ⋆
       cell64 (tc + 104#64) hooks ⋆
       lkAccelHooksMem hooks cb cbCtx inHook wpMode hits' misses' rej' ⋆ F)) m4 := by
    rw [← Nat.add_sub_of_le h96Cap, region_split (by omega : 96 + (cap - 96) ≤ 2 ^ 64)]
    framecalc using hm4Eq
  refine lkDecodeMheapFree_raw hrawL' hm4Cap fun st'' m5 hpF hm5 => ?_
  have hpAll : LkDecodePreservesOn (H, rawMap) st'' roots (fun _ => True) := by
    refine ⟨fun q v hq hd => hpF.1 q v
        (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))))
        (hp1'.1 q v hq hd),
      fun q sz tk _ hl => ?_⟩
    have hqNe : q ≠ raw := fun heq => by
      dsimp only [lkDecodeModel, lkDecodeRawLive] at hl
      subst heq; rw [hrawNone] at hl; cases hl.1
    exact hpF.2 q sz tk hqNe (hp1'.2 q sz tk trivial (hRawPres01 q sz tk hl))
  have hRes'' : r = 0#64 ∨ ∃ outE : LkExpr, lkDecodeModel.den st'' r (.expr outE) ∧
      isTaggedScalar r = false ∧ lkDataIsGround outE.data = true := by
    rcases hRes' with rfl | ⟨outE, hd, hns, hgd⟩
    · exact Or.inl rfl
    · by_cases hr0 : r = 0#64; · exact Or.inl hr0
      refine Or.inr ⟨outE, hpF.1 r (.expr outE) ?_ hd, hns, hgd⟩
      rw [ite_eq_right hr0]; exact bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _))
  have hH5 : HookBodyInv st'' hBag' mH4 :=
    hBodyLocal hH4 (hpF.mono
      (fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq)))
      (fun q hq heq => hNotInH4 (heq ▸ hq)))
  have hEnv5 : envP ≠ 0#64 → sfSafeEnvInv st'' envP envData' ∧ envData'.bag = envData.bag :=
    fun hp => by
      obtain ⟨hES', hbg'⟩ := hEnv' hp
      refine ⟨mvAll_envInv_preserve_es hES'
        (fun q v hq hd => hpF.1 q v (by
          rw [ite_eq_right hp]
          exact bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left hq))) hd)
        (fun hes sz tk hl => hpF.2 _ sz tk (hesNe4 hp hes) hl), hbg'⟩
  have hE5 : (if envP = 0#64 then emp else envData'.mem st'' envP) mE4 := by
    by_cases hp : envP = 0#64
    · rw [ite_eq_left hp] at hE4 ⊢; exact hE4
    · rw [ite_eq_right hp] at hE4 ⊢
      unfold LkDecodeEnvData.mem at hE4 ⊢
      by_cases hes : envData'.es = 0#64
      · rw [ite_eq_left hes] at hE4 ⊢; exact hE4
      · rw [ite_eq_right hes] at hE4 ⊢
        cases htk : envData'.tokEs with
        | none => rw [htk] at hE4; exact False.elim hE4
        | some allocSz =>
          rw [htk] at hE4
          exact ⟨hE4.1, hpF.2 _ _ _ (hesNe4 hp hes) hE4.2.1, hE4.2.2⟩
  have hm5Rest : (lkDecodeModel.inv rt st''
      (bagAdd ex' (bagAdd (if r = 0#64 then bagEmpty else bagSingle r)
        (bagAdd (if envP = 0#64 then bagEmpty else envData'.bag) (bagAdd hBag' roots)))) ⋆
      cell64 tc stPtr ⋆ cell64 stPtr rt ⋆ cell64 (stPtr + 16#64) envP ⋆
      cell64 (tc + 64#64) fuel0 ⋆
      lkKernelDiagMem (tc + 72#64) curErr curPad curE1 curE2 curNm ⋆
      cell64 (tc + 104#64) hooks ⋆
      (if envP = 0#64 then emp else envData'.mem st'' envP) ⋆
      lkAccelHooksMem hooks cb cbCtx inHook wpMode hits' misses' rej' ⋆
      HookBodyInv st'' hBag' ⋆ F) m5 := by
    have h1 := sep_mono (P := Eq mH4) (fun _ heq => heq ▸ hH5)
      (by framecalc using hm5 : (Eq mH4 ⋆
        (lkDecodeModel.inv rt st''
          (bagAdd ex' (bagAdd (if r = 0#64 then bagEmpty else bagSingle r)
            (bagAdd (if envP = 0#64 then bagEmpty else envData'.bag) (bagAdd hBag' roots)))) ⋆
         Eq mE4 ⋆ cell64 tc stPtr ⋆ cell64 stPtr rt ⋆ cell64 (stPtr + 16#64) envP ⋆
         cell64 (tc + 64#64) fuel0 ⋆
         lkKernelDiagMem (tc + 72#64) curErr curPad curE1 curE2 curNm ⋆
         cell64 (tc + 104#64) hooks ⋆
         lkAccelHooksMem hooks cb cbCtx inHook wpMode hits' misses' rej' ⋆ F)) m5)
    have h2 := sep_mono (P := Eq mE4) (fun _ heq => heq ▸ hE5)
      (by framecalc using h1 : (Eq mE4 ⋆
        (HookBodyInv st'' hBag' ⋆ lkDecodeModel.inv rt st''
          (bagAdd ex' (bagAdd (if r = 0#64 then bagEmpty else bagSingle r)
            (bagAdd (if envP = 0#64 then bagEmpty else envData'.bag) (bagAdd hBag' roots)))) ⋆
         cell64 tc stPtr ⋆ cell64 stPtr rt ⋆ cell64 (stPtr + 16#64) envP ⋆
         cell64 (tc + 64#64) fuel0 ⋆
         lkKernelDiagMem (tc + 72#64) curErr curPad curE1 curE2 curNm ⋆
         cell64 (tc + 104#64) hooks ⋆
         lkAccelHooksMem hooks cb cbCtx inHook wpMode hits' misses' rej' ⋆ F)) m5)
    framecalc using h2
  by_cases hwne : werr' ≠ 0#32
  · rw [ite_eq_left hwne]
    have hrZ : r = 0#64 := hWerr' hwne
    rw [ite_eq_right (by rw [hrZ]; decide : ¬ r ≠ 0#64)]
    refine mvAll_tcSetErr_zero (by framecalc using hm5Rest) fun curErr' m6 hm6 => ?_
    exact hOut 0#64 hits' misses' rej' curErr' envData' st'' ex' hBag' m6 hpAll hEnv5 (Or.inl rfl)
      (by rw [ite_eq_right hh0]; rw [hrZ] at hm6; framecalc using hm6)
  · rw [ite_eq_right hwne]
    exact hOut r hits' misses' rej' curErr envData' st'' ex' hBag' m5 hpAll hEnv5 hRes''
      (by rw [ite_eq_right hh0]; framecalc using hm5Rest)

/-- **`[P1-2]` Live-Path Total-Safety Proof for `lk_tc_accel_dispatch` (ZERO `hLive` Copy-Paste!):**
discharges `TypeChecker.LiveAccelWp.lkTcAccelDispatchSpec Ψ` end-to-end across EVERY path:
Plain (`hooks = 0#64`), disabled/re-entrant fast-path, scalar/non-App/non-ground rejection, AND
live `c0_mheap_malloc(96)` → `lk_cpp0_try_reduce_accel_gated` (consuming `SfModeVAccelCbTotalSafe`
with `inHook = 1#32` framed cleanly!) → `c0_mheap_free(96)` → `lk_tc_set_err`, restoring
`inHook = 0#32`, `lkDecodeModel.inv`, `sfSafeEnvInv`, and `HookBodyInv`! -/
theorem lkTcAccelDispatch_modeV_total_safe {Ψ : CodeSpecEnv}
    {tc e stPtr rt envP fuel0 hooks cb cbCtx hits misses rej curE1 curE2 curNm : BitVec 64}
    {inHook wpMode curErr curPad : BitVec 32}
    {HookBodyInv : DecodeSt → Bag → Mem 64 → Prop} {RootsOk : Bag → Prop}
    {envData : LkDecodeEnvData} {st : DecodeSt} {roots hBag : Bag}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hrt0 : rt ≠ 0#64)
    (hRootsOk : RootsOk roots)
    (hEnvSafe : envP ≠ 0#64 → sfSafeEnvInv st envP envData)
    (hE : e ≠ 0#64 → isTaggedScalar e = false →
      ∃ eE : LkExpr, lkDecodeModel.den st e (.expr eE) ∧ roExprNamesDepthOk (lkExprToRo eE) ∧
        0 < roots e)
    (hBodyLocal : SfHookInvLocal roots HookBodyInv)
    (hCbSafe : hooks ≠ 0#64 → cb ≠ 0#64 → wpMode ≠ 0#32 → inHook = 0#32 → cbCtx ≠ 0#64 →
      SfModeVAccelCbTotalSafe Ψ rt cb cbCtx HookBodyInv RootsOk)
    (hCbCtxNz : hooks ≠ 0#64 → cb ≠ 0#64 → wpMode ≠ 0#32 → inHook = 0#32 → cbCtx ≠ 0#64)
    (hm : (lkDecodeModel.inv rt st
             (bagAdd (if envP = 0#64 then bagEmpty else envData.bag) (bagAdd hBag roots)) ⋆
           cell64 tc stPtr ⋆ cell64 stPtr rt ⋆ cell64 (stPtr + 16#64) envP ⋆
           cell64 (tc + 64#64) fuel0 ⋆
           lkKernelDiagMem (tc + 72#64) curErr curPad curE1 curE2 curNm ⋆
           cell64 (tc + 104#64) hooks ⋆
           (if envP = 0#64 then emp else envData.mem st envP) ⋆
           (if hooks = 0#64 then emp
            else lkAccelHooksMem hooks cb cbCtx inHook wpMode hits misses rej ⋆
                 HookBodyInv st hBag) ⋆ F) m)
    (hOut : ∀ (res : BitVec 64) (hits' misses' rej' : BitVec 64) (curErr' : BitVec 32)
       (envData' : LkDecodeEnvData) (st' : DecodeSt) (ex' hBag' : Bag) (m' : Mem 64),
      LkDecodePreservesOn st st' roots (fun _ => True) →
      (envP ≠ 0#64 → sfSafeEnvInv st' envP envData' ∧ envData'.bag = envData.bag) →
      (res = 0#64 ∨ ∃ outE : LkExpr, lkDecodeModel.den st' res (.expr outE) ∧
        isTaggedScalar res = false ∧ lkDataIsGround outE.data = true) →
      (lkDecodeModel.inv rt st'
          (bagAdd ex' (bagAdd (if res = 0#64 then bagEmpty else bagSingle res)
            (bagAdd (if envP = 0#64 then bagEmpty else envData'.bag) (bagAdd hBag' roots)))) ⋆
        cell64 tc stPtr ⋆ cell64 stPtr rt ⋆ cell64 (stPtr + 16#64) envP ⋆
        cell64 (tc + 64#64) fuel0 ⋆
        lkKernelDiagMem (tc + 72#64) curErr' curPad curE1 curE2 curNm ⋆
        cell64 (tc + 104#64) hooks ⋆
        (if envP = 0#64 then emp else envData'.mem st' envP) ⋆
        (if hooks = 0#64 then emp
         else lkAccelHooksMem hooks cb cbCtx inHook wpMode hits' misses' rej' ⋆
              HookBodyInv st' hBag') ⋆ F) m' →
      Q (res, ()) m') :
    lkCps (lkTcAccelDispatchSpec Ψ) (tc, e, ()) Q m := by
  have hRetZero0 : ∀ (hits' misses' rej' : BitVec 64) (curErr' : BitVec 32) (m' : Mem 64),
      (lkDecodeModel.inv rt st
          (bagAdd (if envP = 0#64 then bagEmpty else envData.bag) (bagAdd hBag roots)) ⋆
        cell64 tc stPtr ⋆ cell64 stPtr rt ⋆ cell64 (stPtr + 16#64) envP ⋆
        cell64 (tc + 64#64) fuel0 ⋆
        lkKernelDiagMem (tc + 72#64) curErr' curPad curE1 curE2 curNm ⋆
        cell64 (tc + 104#64) hooks ⋆
        (if envP = 0#64 then emp else envData.mem st envP) ⋆
        (if hooks = 0#64 then emp
         else lkAccelHooksMem hooks cb cbCtx inHook wpMode hits' misses' rej' ⋆
              HookBodyInv st hBag) ⋆ F) m' →
      Q (0#64, ()) m' := fun hits' misses' rej' curErr' m' hm' =>
    hOut 0#64 hits' misses' rej' curErr' envData st bagEmpty hBag m'
      (LkDecodePreservesOn.refl _ _ _) (fun h => ⟨hEnvSafe h, rfl⟩) (Or.inl rfl)
      (by simpa [bagAdd_empty_left] using hm')
  refine ⟨hooks, _, by framecalc using hm, ?_⟩
  by_cases hh0 : hooks = 0#64
  · rw [ite_eq_left hh0]; exact hRetZero0 hits misses rej curErr m hm
  rw [ite_eq_right hh0]; rw [ite_eq_right hh0] at hm
  refine ⟨cb, cbCtx, inHook, wpMode, hits, misses, rej, _, by framecalc using hm, ?_⟩
  by_cases hdis : cb = 0#64 ∨ wpMode = 0#32 ∨ inHook ≠ 0#32
  · rw [ite_eq_left hdis]
    exact hRetZero0 hits misses rej curErr m (by rw [ite_eq_right hh0]; exact hm)
  rw [ite_eq_right hdis]
  by_cases hebad : e = 0#64 ∨ isTaggedScalar e = true
  · rw [ite_eq_left hebad]; intro m' hm'
    exact hRetZero0 hits misses (rej + 1#64) curErr m'
      (by rw [ite_eq_right hh0]; framecalc using hm')
  rw [ite_eq_right hebad]
  have ⟨hcb0, hd1⟩ := not_or.mp hdis; have ⟨hwp0, hih⟩ := not_or.mp hd1
  have hih0 : inHook = 0#32 := Classical.not_not.mp hih
  have ⟨he0, hsc⟩ := not_or.mp hebad
  have hscF : isTaggedScalar e = false := Bool.eq_false_iff.mpr hsc
  obtain ⟨eE, heDen, heDep, heRoot⟩ := hE he0 hscF
  obtain ⟨eHdr, heTag, heDataAt⟩ := lkDecodeInv_exprObjDataAt (m := m) (by framecalc using hm) heDen
  have heHdrAt : ∃ Re, (LeanObjHdr.bytesRep.atPtr e eHdr ⋆ Re) m := by
    obtain ⟨R1, h1⟩ := heDataAt; exact ⟨_, by framecalc using h1⟩
  obtain ⟨Re, hmEHdr⟩ := heHdrAt
  refine ⟨eHdr, Re, hmEHdr, ?_⟩
  by_cases htag : eHdr.tag ≠ 5#8
  · rw [ite_eq_left htag]; intro m' hm'
    exact hRetZero0 hits misses (rej + 1#64) curErr m'
      (by rw [ite_eq_right hh0]; framecalc using hm')
  rw [ite_eq_right htag]
  have htag5 : eHdr.tag = 5#8 := Classical.not_not.mp htag
  refine ⟨eE.data, heDataAt, ?_⟩
  by_cases hgnd : lkDataIsGround eE.data = false
  · rw [ite_eq_left hgnd]; intro m' hm'
    exact hRetZero0 hits misses (rej + 1#64) curErr m'
      (by rw [ite_eq_right hh0]; framecalc using hm')
  rw [ite_eq_right hgnd]
  -- Extract `eE = .app fnE argE` from `eHdr.tag = 5#8`!
  have hAppE : ∃ fnE argE, eE = .app fnE argE := by
    cases eE <;> first | exact ⟨_, _, rfl⟩ | (rw [htag5] at heTag; cases heTag)
  obtain ⟨fnE, argE, rfl⟩ := hAppE
  refine ⟨stPtr, rt, _, by framecalc using hm, ?_⟩
  -- Live path: `c0_mheap_malloc(rt, 96)` via `lkDecodeMheapMalloc_keepH`!
  rcases st with ⟨H, rawMap⟩
  refine lkDecodeMheapMalloc_keepH (by framecalc using hm)
    (fun m1 hm1 => by
      dsimp only; rw [ite_eq_left rfl]
      exact mvAll_tcSetErr_zero (by framecalc using hm1) fun curErr' m2 hm2 =>
        hRetZero0 hits misses rej curErr' m2 (by rw [ite_eq_right hh0]; framecalc using hm2))
    fun raw cap m1 hraw0 hrawNone h96Cap _ hfitRaw hrawLive hm1 => ?_
  dsimp only; rw [ite_eq_right hraw0]
  have hraw96 : (96#64 : BitVec 64).toNat = 96 := rfl
  rw [hraw96] at hm1 h96Cap
  let st1 : DecodeSt := (H, rawMap.insert raw cap)
  have hRawPres01 : ∀ q sz tk, lkDecodeModel.rawLive (H, rawMap) q sz tk →
      lkDecodeModel.rawLive st1 q sz tk := fun q sz tk hl => by
    dsimp only [lkDecodeModel, lkDecodeRawLive, st1] at hl ⊢
    have hne : q ≠ raw := fun heq => by subst heq; rw [hrawNone] at hl; cases hl.1
    exact ⟨by rw [AllocMap.insert_ne _ hne]; exact hl.1, hl.2⟩
  have hPres01 : LkDecodePreservesOn (H, rawMap) st1 (bagAdd hBag roots) (fun _ => True) :=
    ⟨fun _ _ _ hd => hd, fun q sz tk _ hl => hRawPres01 q sz tk hl⟩
  have hEnv1 : envP ≠ 0#64 → sfSafeEnvInv st1 envP envData := fun hp =>
    sfSafeEnvInv_preserve_roots (hEnvSafe hp) ⟨fun _ _ _ hd => hd, hRawPres01⟩
  have hm1St1 : (lkDecodeModel.inv rt st1
        (bagAdd (if envP = 0#64 then bagEmpty else envData.bag) (bagAdd hBag roots)) ⋆
      region raw 96 ⋆ region (raw + 96#64) (cap - 96) ⋆
      cell64 tc stPtr ⋆ cell64 stPtr rt ⋆ cell64 (stPtr + 16#64) envP ⋆
      cell64 (tc + 64#64) fuel0 ⋆
      lkKernelDiagMem (tc + 72#64) curErr curPad curE1 curE2 curNm ⋆
      cell64 (tc + 104#64) hooks ⋆
      (if envP = 0#64 then emp else envData.mem st1 envP) ⋆
      lkAccelHooksMem hooks cb cbCtx inHook wpMode hits misses rej ⋆
      HookBodyInv st1 hBag ⋆ F) m1 := by
    have hB : (HookBodyInv (H, rawMap) hBag ⋆
        (lkDecodeModel.inv rt st1
          (bagAdd (if envP = 0#64 then bagEmpty else envData.bag) (bagAdd hBag roots)) ⋆
         region raw 96 ⋆ region (raw + 96#64) (cap - 96) ⋆
         cell64 tc stPtr ⋆ cell64 stPtr rt ⋆ cell64 (stPtr + 16#64) envP ⋆
         cell64 (tc + 64#64) fuel0 ⋆
         lkKernelDiagMem (tc + 72#64) curErr curPad curE1 curE2 curNm ⋆
         cell64 (tc + 104#64) hooks ⋆
         (if envP = 0#64 then emp else envData.mem (H, rawMap) envP) ⋆
         lkAccelHooksMem hooks cb cbCtx inHook wpMode hits misses rej ⋆ F)) m1 := by
      framecalc using hm1
    have hB1 : (HookBodyInv st1 hBag ⋆
        (lkDecodeModel.inv rt st1
          (bagAdd (if envP = 0#64 then bagEmpty else envData.bag) (bagAdd hBag roots)) ⋆
         region raw 96 ⋆ region (raw + 96#64) (cap - 96) ⋆
         cell64 tc stPtr ⋆ cell64 stPtr rt ⋆ cell64 (stPtr + 16#64) envP ⋆
         cell64 (tc + 64#64) fuel0 ⋆
         lkKernelDiagMem (tc + 72#64) curErr curPad curE1 curE2 curNm ⋆
         cell64 (tc + 104#64) hooks ⋆
         (if envP = 0#64 then emp else envData.mem (H, rawMap) envP) ⋆
         lkAccelHooksMem hooks cb cbCtx inHook wpMode hits misses rej ⋆ F)) m1 :=
      sep_mono (fun mH hH => hBodyLocal hH (hPres01.mono (fun _ h => h)
        (fun _ _ => trivial))) hB
    by_cases hp : envP = 0#64
    · simp only [ite_eq_left hp] at hB1 ⊢; framecalc using hB1
    · simp only [ite_eq_right hp] at hB1 ⊢
      have hE1 := (mvAll_envData_preserve_all (st2 := st1) (m := m1) (hEnvSafe hp)
        (fun _ _ _ hd => hd) hRawPres01 (by framecalc using hB1 : (envData.mem (H, rawMap) envP ⋆
          (HookBodyInv st1 hBag ⋆ lkDecodeModel.inv rt st1
            (bagAdd envData.bag (bagAdd hBag roots)) ⋆
           region raw 96 ⋆ region (raw + 96#64) (cap - 96) ⋆
           cell64 tc stPtr ⋆ cell64 stPtr rt ⋆ cell64 (stPtr + 16#64) envP ⋆
           cell64 (tc + 64#64) fuel0 ⋆
           lkKernelDiagMem (tc + 72#64) curErr curPad curE1 curE2 curNm ⋆
           cell64 (tc + 104#64) hooks ⋆
           lkAccelHooksMem hooks cb cbCtx inHook wpMode hits misses rej ⋆ F)) m1)).2
      framecalc using hE1
  -- Unified post-`lkWhnfCtxMem`-init continuation for BOTH `envP = 0` and `envP ≠ 0`!
  have hAfterInit : ∀ (cenv cver : BitVec 64) (m2 : Mem 64),
      (lkDecodeModel.inv rt st1
          (bagAdd (if envP = 0#64 then bagEmpty else envData.bag) (bagAdd hBag roots)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem raw envP 0#64 0#64 0#64 0#64 0#64 0#64
          fuel0 0#32 0#32 1#32 1#32 cenv cver ⋆
        region (raw + 96#64) (cap - 96) ⋆
        cell64 tc stPtr ⋆ cell64 stPtr rt ⋆ cell64 (stPtr + 16#64) envP ⋆
        cell64 (tc + 64#64) fuel0 ⋆
        lkKernelDiagMem (tc + 72#64) curErr curPad curE1 curE2 curNm ⋆
        cell64 (tc + 104#64) hooks ⋆
        (if envP = 0#64 then emp else envData.mem st1 envP) ⋆
        lkAccelHooksMem hooks cb cbCtx inHook wpMode hits misses rej ⋆
        HookBodyInv st1 hBag ⋆ F) m2 →
      lkCpp0TryReduceAccelGatedSpec Ψ (rt, raw, hooks, e, 1#32, ()) m2
        (fun (r, ()) m3 =>
          ∃ (fuelOld fuelNew : BitVec 64) (werr : BitVec 32)
            (e' wcE wcC wcL dcE dcC dcL cenv' cver' : BitVec 64)
            (uc' pi' cpi' : BitVec 32) (R3 : Mem 64 → Prop),
            (cell64 (tc + 64#64) fuelOld ⋆
              TypeChecker.LiveAccelWp.lkWhnfCtxMem raw e' wcE wcC wcL dcE dcC dcL
                fuelNew werr uc' pi' cpi' cenv' cver' ⋆ R3) m3 ∧
            ∀ m4, (cell64 (tc + 64#64) fuelNew ⋆ region raw 96 ⋆ R3) m4 →
              c0MheapFreeSpec (rt, raw, ()) m4 (fun () m5 =>
                if werr ≠ 0#32 then
                  let ec := lkWhnfErrToTcErr werr
                  if r ≠ 0#64 then
                    lkDecCoreSpec (rt, r, ()) m5 (fun _ m6 =>
                      lkTcSetErrSpec (tc, ec, 0#64, 0#64, 0#64, ()) m6
                        (fun () m7 => Q (0#64, ()) m7) (fun _ _ _ _ => False))
                      (fun _ _ _ _ => False)
                  else
                    lkTcSetErrSpec (tc, ec, 0#64, 0#64, 0#64, ()) m5
                      (fun () m6 => Q (0#64, ()) m6) (fun _ _ _ _ => False)
                else Q (r, ()) m5) (fun _ _ _ _ => False)) (fun _ _ _ _ => False) := by
    intro cenv cver m2 hm2
    let hFreeAndFinish := mvAll_accelDispatch_free_finish (HookBodyInv := HookBodyInv)
      (cenv := cenv) (cver := cver) (curErr := curErr)
      hh0 hrawNone h96Cap hfitRaw hRawPres01 hBodyLocal hOut
    -- Discharge `lkCpp0TryReduceAccelGatedSpec Ψ (rt, raw, hooks, e, 1#32, ())`!
    dsimp only [lkCpp0TryReduceAccelGatedSpec, lkCpp0TryReduceAccelGatedSpecGen,
      lkCpp0TryReduceAccelSpecGen]
    rw [ite_eq_right (by decide : ¬ ((1#32 &&& 1#32) = 0#32 ∨ (1#32 &&& 6#32) ≠ 0#32))]
    rw [ite_eq_right hh0]
    refine ⟨cb, cbCtx, inHook, wpMode, hits, misses, rej, _, by framecalc using hm2, ?_⟩
    rw [ite_eq_right hdis, ite_eq_right hebad]
    have heDen1 : lkDecodeModel.den st1 e (.expr (.app fnE argE)) := heDen
    obtain ⟨eHdr2, heTag2, heDataAt2⟩ :=
      lkDecodeInv_exprObjDataAt (m := m2) (by framecalc using hm2) heDen1
    have heTag2Eq : eHdr2.tag = 5#8 := heTag2
    obtain ⟨Re2, hmEHdr2⟩ : ∃ Re2, (LeanObjHdr.bytesRep.atPtr e eHdr2 ⋆ Re2) m2 := by
      obtain ⟨R1, h1⟩ := heDataAt2; exact ⟨_, by framecalc using h1⟩
    refine ⟨eHdr2, Re2, hmEHdr2, ?_⟩
    rw [ite_eq_right (by rw [heTag2Eq]; decide)]
    refine ⟨(LkExpr.app fnE argE).data, heDataAt2, ?_⟩
    rw [ite_eq_right hgnd]
    -- Extract `argPtr` at `e + 16#64` from `heDen : LiveExprIn H e (.app fnE argE)`!
    rcases heDen.2 with ⟨fnP, argP, hctApp, _, hargL⟩
    obtain ⟨_, mObj2, hRo2, _, _, _, hmSp2, _⟩ := lkDecodeInv_split_mObj (by framecalc using hm2 :
      (lkDecodeModel.inv rt st1 _ ⋆ _) m2)
    obtain ⟨_, _, _, _, _, _, harrApp, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo2 hctApp
    have hcArg : RoCell64 mObj2 (e + 16#64) argP := by
      rcases harrApp with ⟨Ra, hma⟩; simp only [array64, BitVec.add_assoc] at hma
      exact ⟨_, by fperm hma⟩
    obtain ⟨Ra0, hmArg0⟩ := hcArg
    obtain ⟨Ra2, hmArg2⟩ : ∃ Ra2, (cell64 (e + 16#64) argP ⋆ Ra2) m2 := by
      obtain ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp (by fperm hmSp2 : (Eq mObj2 ⋆ _) m2)
      subst hA
      have h1 := sep_iff.mpr ⟨mObj2, mB, hu, hd, hmArg0, hB⟩
      exact ⟨_, by fperm h1⟩
    refine ⟨argP, Ra2, hmArg2, ?_⟩
    have hArgRo := lkDecodeObjsRo_roExpr hRo2 hargL
    have hArgPtr : argP ≠ 0#64 ∧ isTaggedScalar argP = false := by
      cases argE <;>
        first
        | (rcases hArgRo with ⟨_, ⟨_, h1, h2, _⟩, _⟩
           exact ⟨h1, by unfold isTaggedScalar; simp [h2]⟩)
        | (rcases hArgRo with ⟨_, _, ⟨_, h1, h2, _⟩, _⟩
           exact ⟨h1, by unfold isTaggedScalar; simp [h2]⟩)
        | (rcases hArgRo with ⟨_, _, _, ⟨_, h1, h2, _⟩, _⟩
           exact ⟨h1, by unfold isTaggedScalar; simp [h2]⟩)
        | (rcases hArgRo with ⟨_, _, _, _, ⟨_, h1, h2, _⟩, _⟩
           exact ⟨h1, by unfold isTaggedScalar; simp [h2]⟩)
    rw [ite_eq_right (by
      intro h; rcases h with h | h; exact hArgPtr.1 h; rw [hArgPtr.2] at h; cases h)]
    have hargDen1 : lkDecodeModel.den st1 argP (.expr argE) := ⟨hArgPtr.1, hargL⟩
    obtain ⟨aHdr, _, haDataAt⟩ :=
      lkDecodeInv_exprObjDataAt (m := m2) (by framecalc using hm2) hargDen1
    refine ⟨aHdr, argE.data, haDataAt, ?_⟩
    by_cases hagnd : lkDataIsGround argE.data = false
    · rw [ite_eq_left hagnd]; intro m3 hm3
      exact hFreeAndFinish 0#64 0#32 hits misses (rej + 1#64) envData st1 bagEmpty hBag m3
        (LkDecodePreservesOn.refl _ _ _) hrawLive (fun hp => ⟨hEnv1 hp, rfl⟩) (Or.inl rfl)
        (fun h => absurd rfl h)
        (by rw [ite_eq_left rfl, bagAdd_empty_left, bagAdd_empty_left]; framecalc using hm3)
    rw [ite_eq_right hagnd]
    intro m2b hm2b
    -- Call `hCbSafe` with `inHook = 1#32` held read-only inside `F_cb`!
    refine hCbSafe hh0 hcb0 hwp0 hih0 (hCbCtxNz hh0 hcb0 hwp0 hih0)
      raw e envP 0#64 0#64 0#64 0#64 0#64 0#64 fuel0 cenv cver 0#32 0#32 1#32 1#32
      envData st1 roots hBag
      (lkAccelHooksMem hooks cb cbCtx 1#32 wpMode hits misses rej ⋆
       region (raw + 96#64) (cap - 96) ⋆ cell64 tc stPtr ⋆ cell64 stPtr rt ⋆
       cell64 (stPtr + 16#64) envP ⋆ cell64 (tc + 64#64) fuel0 ⋆
       lkKernelDiagMem (tc + 72#64) curErr curPad curE1 curE2 curNm ⋆
       cell64 (tc + 104#64) hooks ⋆ F) m2b _
      hrt0 hraw0 (hCbCtxNz hh0 hcb0 hwp0 hih0) he0 hRootsOk ⟨.app fnE argE, heDen, heDep⟩ heRoot
      hEnv1 (by framecalc using hm2b)
      fun rawR werr' envData' st' ex' hBag' m2c hp' hEnv' hRes' hWerr' hm2c => ?_
    have hrawL' : lkDecodeModel.rawLive st' raw cap cap := hp'.2 raw cap cap trivial hrawLive
    refine ⟨cb, cbCtx, 1#32, wpMode, hits, misses, rej, _, by framecalc using hm2c, ?_⟩
    by_cases hr0 : rawR = 0#64
    · rw [ite_eq_left hr0]; subst hr0; rw [ite_eq_right hraw0]
      refine ⟨werr', _, by
        unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hm2c; framecalc using hm2c, ?_⟩
      by_cases hw0 : werr' = 0#32
      · rw [ite_eq_left hw0]; intro m3 hm3
        exact hFreeAndFinish 0#64 werr' hits (misses + 1#64) rej envData' st' ex' hBag' m3
          hp' hrawL' hEnv' (Or.inl rfl) hWerr'
          (by rw [ite_eq_left rfl, hih0]; rw [ite_eq_left rfl] at hm3; framecalc using hm3)
      · rw [ite_eq_right hw0]; intro m3 hm3
        exact hFreeAndFinish 0#64 werr' hits misses rej envData' st' ex' hBag' m3
          hp' hrawL' hEnv' (Or.inl rfl) hWerr'
          (by rw [ite_eq_left rfl, hih0]; rw [ite_eq_left rfl] at hm3; framecalc using hm3)
    · rw [ite_eq_right hr0]
      rcases hRes' with h0 | ⟨outE, houtDen, houtNs, houtGnd⟩; · exact absurd h0 hr0
      rw [ite_eq_right (by rw [houtNs]; decide)]
      obtain ⟨rHdr, _, hrDataAt⟩ :=
        lkDecodeInv_exprObjDataAt (m := m2c) (by framecalc using hm2c) houtDen
      refine ⟨rHdr, outE.data, hrDataAt, ?_⟩
      rw [ite_eq_right (by rw [houtGnd]; decide)]
      intro m3 hm3
      exact hFreeAndFinish rawR werr' (hits + 1#64) misses rej envData' st' ex' hBag' m3
        hp' hrawL' hEnv' (Or.inr ⟨outE, houtDen, houtNs, houtGnd⟩) hWerr'
        (by rw [hih0]; framecalc using hm3)
  -- Dispatch `envP = 0` vs `envP ≠ 0` cleanly into `hAfterInit`!
  refine ⟨envP, fuel0, ?_⟩
  by_cases hp : envP = 0#64
  · subst hp
    simp only [↓reduceIte] at hm1St1
    refine ⟨lkDecodeModel.inv rt st1 (bagAdd bagEmpty (bagAdd hBag roots)) ⋆
      region (raw + 96#64) (cap - 96) ⋆ cell64 stPtr rt ⋆
      lkKernelDiagMem (tc + 72#64) curErr curPad curE1 curE2 curNm ⋆
      cell64 (tc + 104#64) hooks ⋆
      lkAccelHooksMem hooks cb cbCtx inHook wpMode hits misses rej ⋆
      HookBodyInv st1 hBag ⋆ F, ?_⟩
    rw [ite_eq_left rfl]
    exact ⟨by framecalc using hm1St1,
      fun m2 hm2 => hAfterInit 0#64 0#64 m2 (by simp only [↓reduceIte]; framecalc using hm2)⟩
  · simp only [ite_eq_right hp] at hm1St1
    obtain ⟨mE1, mO1, hu1, hd1, hE1m, hO1m⟩ := sep_iff.mp (by fperm hm1St1 :
      (envData.mem st1 envP ⋆
        (lkDecodeModel.inv rt st1 (bagAdd envData.bag (bagAdd hBag roots)) ⋆
         region raw 96 ⋆ region (raw + 96#64) (cap - 96) ⋆
         cell64 tc stPtr ⋆ cell64 stPtr rt ⋆ cell64 (stPtr + 16#64) envP ⋆
         cell64 (tc + 64#64) fuel0 ⋆
         lkKernelDiagMem (tc + 72#64) curErr curPad curE1 curE2 curNm ⋆
         cell64 (tc + 104#64) hooks ⋆
         lkAccelHooksMem hooks cb cbCtx inHook wpMode hits misses rej ⋆
         HookBodyInv st1 hBag ⋆ F)) m1)
    obtain ⟨RemE, hmV, hBackV⟩ := mvAll_envData_split_ver (R := emp) (by rw [sep_emp]; exact hE1m)
    have hm1V := sep_iff.mpr ⟨mE1, mO1, hu1, hd1, hmV, hO1m⟩
    refine ⟨RemE ⋆ lkDecodeModel.inv rt st1 (bagAdd envData.bag (bagAdd hBag roots)) ⋆
      region (raw + 96#64) (cap - 96) ⋆ cell64 stPtr rt ⋆
      lkKernelDiagMem (tc + 72#64) curErr curPad curE1 curE2 curNm ⋆
      cell64 (tc + 104#64) hooks ⋆
      lkAccelHooksMem hooks cb cbCtx inHook wpMode hits misses rej ⋆
      HookBodyInv st1 hBag ⋆ F, ?_⟩
    rw [ite_eq_right hp]
    refine ⟨envData.ver, by framecalc using hm1V, fun m2 hm2 => ?_⟩
    have hm2b := sep_mono (P := cell64 (envP + 40#64) envData.ver ⋆ RemE)
      (fun _ h => by have hb := hBackV _ h; rwa [sep_emp] at hb)
      (by framecalc using hm2 : ((cell64 (envP + 40#64) envData.ver ⋆ RemE) ⋆
        (lkDecodeModel.inv rt st1 (bagAdd envData.bag (bagAdd hBag roots)) ⋆
         TypeChecker.LiveAccelWp.lkWhnfCtxMem raw envP 0#64 0#64 0#64 0#64 0#64 0#64
           fuel0 0#32 0#32 1#32 1#32 envP envData.ver ⋆
         region (raw + 96#64) (cap - 96) ⋆
         cell64 tc stPtr ⋆ cell64 stPtr rt ⋆ cell64 (stPtr + 16#64) envP ⋆
         cell64 (tc + 64#64) fuel0 ⋆
         lkKernelDiagMem (tc + 72#64) curErr curPad curE1 curE2 curNm ⋆
         cell64 (tc + 104#64) hooks ⋆
         lkAccelHooksMem hooks cb cbCtx inHook wpMode hits misses rej ⋆
         HookBodyInv st1 hBag ⋆ F)) m2)
    exact hAfterInit envP envData.ver m2 (by simp only [ite_eq_right hp]; framecalc using hm2b)

/-- **`[P0-2]` Split-Body Mode-V `SfDeclStepTotalSafe` Bridge
(`sfDeclStepTotalSafe_modeV_of_plain_and_hook`):**
replaces the uninhabitable `∀ K` transfer with a genuine split-body Mode-V-invariant-preserving
bridge (via `lkDecodeModeVBlkInv_iff_body_sep_hooks`)! Supplies a reusable Plain-step framing
oracle (`hPlainRun`) derived from `hPlain`, while permitting arbitrary Mode-V mutations to `mvEnv`,
`mvTc` (`hBag → hBag'`), `trBuf`, `hits`, `misses`, `rej`, `envData`, `tcData`, and `st`, as long
as quiescent `inHook = 0#32, wpMode = 1#32` and `lkDecodeModeVBlkBodyInv sfSafeMvTcInv` are
restored! Concretely inhabited on `nvPosModeVDeclStepSpec rcOut` below! -/
theorem sfDeclStepTotalSafe_modeV_of_plain_and_hook
    {S_declPlain S_declModeV : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {DeclPre : LkDecl → Prop}
    {rt blk rsl ev roH pm cw cs pins np pCb pExec : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    (hModeVM : SpecMono S_declModeV) (hPlainM : SpecMono S_declPlain)
    (hPlain : SfDeclStepTotalSafe S_declPlain DeclPre sfSafeEnvInv sfSafeMvTcInv bagEmpty
      rt 0#64 sfPlainHookInv (fun _ => False))
    (hStep : ∀ (envRaw stRaw declPtr : BitVec 64) (d : LkDecl) (st : DecodeSt)
      (restRoots hBag : Bag) (envData : LkDecodeEnvData) (tcData : LkDecodeTcStateData)
      (hits misses rej : BitVec 64) (F_frame : Mem 64 → Prop) (m : Mem 64),
      rt ≠ 0#64 → envRaw ≠ 0#64 → stRaw ≠ 0#64 → SfSupportedDecl d → DeclPre d →
      sfSafeEnvInv st envRaw envData → sfSafeMvTcInv st stRaw envRaw tcData →
      SfModeVRootsIn rsl ev roH pm cw cs pes restRoots →
      lkDecodeModel.denDecl st declPtr d → 0 < restRoots declPtr →
      (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd tcData.bag (bagAdd hBag restRoots))) ⋆
        envData.mem st envRaw ⋆ tcData.mem st stRaw rt 0#64 envRaw ⋆
        lkDecodeModeVBlkBodyInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np pExec pes mvM
          st hBag ⋆
        lkAccelHooksMem (blk + 400#64) pCb (blk + 296#64) 0#32 1#32 hits misses rej ⋆
        F_frame) m →
      (∀ (st1 : DecodeSt) (envData1 : LkDecodeEnvData) (tcData1 : LkDecodeTcStateData)
         (hBag1 : Bag) (F_hook : Mem 64 → Prop) (m1 : Mem 64),
        sfSafeEnvInv st1 envRaw envData1 → sfSafeMvTcInv st1 stRaw envRaw tcData1 →
        lkDecodeModel.denDecl st1 declPtr d →
        (lkDecodeModel.inv rt st1
            (bagAdd envData1.bag (bagAdd tcData1.bag (bagAdd hBag1 restRoots))) ⋆
          envData1.mem st1 envRaw ⋆ tcData1.mem st1 stRaw rt 0#64 envRaw ⋆ F_hook) m1 →
        lkCps S_declPlain (rt, 0#64, stRaw, declPtr, 1#32, 0#64, ())
          (fun (_, ()) m2 =>
            ∃ (st2 : DecodeSt) (ex2 : Bag) (envData2 : LkDecodeEnvData)
              (tcData2 : LkDecodeTcStateData),
              LkDecodePreservesOn st1 st2 (bagAdd hBag1 restRoots)
                (fun q => q = envRaw ∨ q = stRaw ∨ ∀ mF, F_hook mF → q ∈ mF) ∧
              sfSafeEnvInv st2 envRaw envData2 ∧ sfSafeMvTcInv st2 stRaw envRaw tcData2 ∧
              (lkDecodeModel.inv rt st2
                  (bagAdd ex2 (bagAdd envData2.bag (bagAdd tcData2.bag (bagAdd hBag1 restRoots)))) ⋆
                envData2.mem st2 envRaw ⋆ tcData2.mem st2 stRaw rt 0#64 envRaw ⋆ F_hook) m2) m1) →
      lkCps S_declModeV (rt, 0#64, stRaw, declPtr, 1#32, blk + 400#64, ())
        (fun (_, ()) m' =>
          ∃ (st' : DecodeSt) (ex' hBag' : Bag) (envData' : LkDecodeEnvData)
            (tcData' : LkDecodeTcStateData) (hits' misses' rej' : BitVec 64),
            LkDecodePreservesOn st st' restRoots
              (fun q => q = envRaw ∨ q = stRaw ∨ (q = blk ∨ q = pins) ∨
                ∀ mF, F_frame mF → q ∈ mF) ∧
            sfSafeEnvInv st' envRaw envData' ∧ sfSafeMvTcInv st' stRaw envRaw tcData' ∧
            (lkDecodeModel.inv rt st'
                (bagAdd ex' (bagAdd envData'.bag (bagAdd tcData'.bag (bagAdd hBag' restRoots)))) ⋆
              envData'.mem st' envRaw ⋆ tcData'.mem st' stRaw rt 0#64 envRaw ⋆
              lkDecodeModeVBlkBodyInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np pExec pes mvM
                st' hBag' ⋆
              lkAccelHooksMem (blk + 400#64) pCb (blk + 296#64) 0#32 1#32 hits' misses' rej' ⋆
              F_frame) m') m) :
    SfDeclStepTotalSafe S_declModeV DeclPre sfSafeEnvInv sfSafeMvTcInv
      (sfModeVRootsBag rsl ev roH pm cw cs pes) rt (blk + 400#64)
      (lkDecodeModeVBlkInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np pCb pExec pes mvM)
      (fun q => q = blk ∨ q = pins) := by
  intro envRaw stRaw declPtr d st restRoots hBag envData tcData F_frame m
    hrt0 henv0 hst0 hSup hPre hEnv0 hTc0 hNeed hDen hRoot hm
  obtain ⟨mH, mR, huH, hdH, hHk, hRest⟩ := sep_iff.mp (by fperm hm :
    (lkDecodeModeVBlkInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np pCb pExec pes mvM
        st hBag ⋆
      (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd tcData.bag (bagAdd hBag restRoots))) ⋆
       envData.mem st envRaw ⋆ tcData.mem st stRaw rt 0#64 envRaw ⋆ F_frame)) m)
  obtain ⟨hits, misses, rej, hSplit⟩ := lkDecodeModeVBlkInv_iff_body_sep_hooks.mp hHk
  have hmSplit : (lkDecodeModel.inv rt st
      (bagAdd envData.bag (bagAdd tcData.bag (bagAdd hBag restRoots))) ⋆
      envData.mem st envRaw ⋆ tcData.mem st stRaw rt 0#64 envRaw ⋆
      lkDecodeModeVBlkBodyInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np pExec pes mvM
        st hBag ⋆
      lkAccelHooksMem (blk + 400#64) pCb (blk + 296#64) 0#32 1#32 hits misses rej ⋆
      F_frame) m := by
    have h0 := sep_iff.mpr ⟨mH, mR, huH, hdH, hSplit, hRest⟩; framecalc using h0
  have hPlainRun : ∀ (st1 : DecodeSt) (envData1 : LkDecodeEnvData) (tcData1 : LkDecodeTcStateData)
      (hBag1 : Bag) (F_hook : Mem 64 → Prop) (m1 : Mem 64),
      sfSafeEnvInv st1 envRaw envData1 → sfSafeMvTcInv st1 stRaw envRaw tcData1 →
      lkDecodeModel.denDecl st1 declPtr d →
      (lkDecodeModel.inv rt st1
          (bagAdd envData1.bag (bagAdd tcData1.bag (bagAdd hBag1 restRoots))) ⋆
        envData1.mem st1 envRaw ⋆ tcData1.mem st1 stRaw rt 0#64 envRaw ⋆ F_hook) m1 →
      lkCps S_declPlain (rt, 0#64, stRaw, declPtr, 1#32, 0#64, ())
        (fun (_, ()) m2 =>
          ∃ (st2 : DecodeSt) (ex2 : Bag) (envData2 : LkDecodeEnvData)
            (tcData2 : LkDecodeTcStateData),
            LkDecodePreservesOn st1 st2 (bagAdd hBag1 restRoots)
              (fun q => q = envRaw ∨ q = stRaw ∨ ∀ mF, F_hook mF → q ∈ mF) ∧
            sfSafeEnvInv st2 envRaw envData2 ∧ sfSafeMvTcInv st2 stRaw envRaw tcData2 ∧
            (lkDecodeModel.inv rt st2
                (bagAdd ex2 (bagAdd envData2.bag (bagAdd tcData2.bag (bagAdd hBag1 restRoots)))) ⋆
              envData2.mem st2 envRaw ⋆ tcData2.mem st2 stRaw rt 0#64 envRaw ⋆ F_hook) m2) m1 := by
    intro st1 envData1 tcData1 hBag1 F_hook m1 hE1 hT1 hD1 hm1
    have he : sfPlainHookInv st1 bagEmpty = emp := by
      funext mx; apply propext; exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
    have hmPl : (lkDecodeModel.inv rt st1
        (bagAdd envData1.bag (bagAdd tcData1.bag (bagAdd bagEmpty (bagAdd hBag1 restRoots)))) ⋆
        envData1.mem st1 envRaw ⋆ tcData1.mem st1 stRaw rt 0#64 envRaw ⋆
        sfPlainHookInv st1 bagEmpty ⋆ F_hook) m1 := by
      rw [bagAdd_empty_left, he]; framecalc using hm1
    have hPl := hPlain envRaw stRaw declPtr d st1 (bagAdd hBag1 restRoots) bagEmpty envData1 tcData1
      F_hook m1 hrt0 henv0 hst0 hSup hPre hE1 hT1 (fun _ h => by simp [bagEmpty] at h) hD1
      (bagAdd_pos_right hRoot) hmPl
    refine lkCps_mono hPlainM hPl fun ⟨_, ⟨⟩⟩ m2 h2 => ?_
    rcases h2 with ⟨st2, ex2, hb2, envData2, tcData2, hp2, hE2, hT2, hm2⟩
    obtain ⟨mP, mO, hu2, hd2, ⟨rhb, hemp⟩, hRest2⟩ := sep_iff.mp (by fperm hm2 :
      (sfPlainHookInv st2 hb2 ⋆ _) m2)
    subst rhb
    have hm2' : (lkDecodeModel.inv rt st2
        (bagAdd ex2 (bagAdd envData2.bag (bagAdd tcData2.bag (bagAdd hBag1 restRoots)))) ⋆
        envData2.mem st2 envRaw ⋆ tcData2.mem st2 stRaw rt 0#64 envRaw ⋆ F_hook) m2 := by
      have hE := sep_iff.mpr ⟨mP, mO, hu2, hd2, hemp, hRest2⟩
      rw [emp_sep, bagAdd_empty_left] at hE; framecalc using hE
    exact ⟨st2, ex2, envData2, tcData2,
      hp2.mono (fun _ h => h) (fun q hq => by
        rcases hq with rfl | rfl | hF
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr hF))),
      hE2, hT2, hm2'⟩
  have hRes := hStep envRaw stRaw declPtr d st restRoots hBag envData tcData hits misses rej
    F_frame m hrt0 henv0 hst0 hSup hPre hEnv0 hTc0 hNeed hDen hRoot hmSplit hPlainRun
  refine lkCps_mono hModeVM hRes fun ⟨_, ⟨⟩⟩ m' h' => ?_
  rcases h' with ⟨st', ex', hBag', envData', tcData', hits', misses', rej', hp', hE', hT', hm'⟩
  have hmPack : (lkDecodeModeVBlkInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np pCb pExec
      pes mvM st' hBag' ⋆
      (lkDecodeModel.inv rt st'
         (bagAdd ex' (bagAdd envData'.bag (bagAdd tcData'.bag (bagAdd hBag' restRoots)))) ⋆
       envData'.mem st' envRaw ⋆ tcData'.mem st' stRaw rt 0#64 envRaw ⋆ F_frame)) m' :=
    sep_mono (P := lkDecodeModeVBlkBodyInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np pExec
        pes mvM st' hBag' ⋆
      lkAccelHooksMem (blk + 400#64) pCb (blk + 296#64) 0#32 1#32 hits' misses' rej')
      (fun _ h => lkDecodeModeVBlkInv_iff_body_sep_hooks.mpr ⟨hits', misses', rej', h⟩)
      (by framecalc using hm')
  exact ⟨st', ex', hBag', envData', tcData', hp', hE', hT', by framecalc using hmPack⟩

/-- **`[P0-2]` Concrete Inhabitation of `sfDeclStepTotalSafe_modeV_of_plain_and_hook` on
`nvPosModeVDeclStepSpec rcOut` over `sfSafeEnvInv` + `sfSafeMvTcInv`:**
actively mutates `blk + 16#64` from `oldMvEnv` to `envRaw ≠ 0#64` via
`lkDecodeModeVBlkBodyInv_sync_mvEnv`, proving our split-body Mode-V bridge is genuinely inhabitable
with live Mode-V state mutations and directly feeding Witness 4! -/
theorem sfDeclStepTotalSafe_nvPosModeV_safeInv (rcOut : BitVec 32) {DeclPre : LkDecl → Prop}
    {rt blk rsl ev roH pm cw cs pins np pCb pExec : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} :
    SfDeclStepTotalSafe (nvPosModeVDeclStepSpec rcOut) DeclPre sfSafeEnvInv sfSafeMvTcInv
      (sfModeVRootsBag rsl ev roH pm cw cs pes) rt (blk + 400#64)
      (lkDecodeModeVBlkInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np pCb pExec pes mvM)
      (fun q => q = blk ∨ q = pins) := by
  let S_triv : Spec [i64, i64, i64, i64, i32, i64] [i32] := fun _ m Q _ => Q (rcOut, ()) m
  have hTrivM : SpecMono S_triv := fun _ _ _ _ _ _ h hi => hi _ _ h
  have hTrivSafe : SfDeclStepTotalSafe S_triv DeclPre sfSafeEnvInv sfSafeMvTcInv bagEmpty
      rt 0#64 sfPlainHookInv (fun _ => False) :=
    fun _ _ _ _ st _ hb envD tcD _ m _ _ _ _ _ hE hT _ _ _ hm =>
      ⟨st, bagEmpty, hb, envD, tcD, LkDecodePreservesOn.refl _ _ _, hE, hT,
       by rwa [bagAdd_empty_left]⟩
  refine sfDeclStepTotalSafe_modeV_of_plain_and_hook (S_declPlain := S_triv)
    (nvPosModeVDeclStepSpec_mono rcOut) hTrivM hTrivSafe
    fun envRaw stRaw declPtr d st restRoots hBag envData tcData hits misses rej F_frame m
      hrtNe henvNe hstNe _ _ hEnv hTc _ hden _ hm _ => ?_
  obtain ⟨mE, mRest1, hu1, hd1, hE, hRest1⟩ := sep_iff.mp (by fperm hm :
    (envData.mem st envRaw ⋆ (tcData.mem st stRaw rt 0#64 envRaw ⋆
      (lkDecodeModeVBlkBodyInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np pExec pes mvM
         st hBag ⋆
       (lkAccelHooksMem (blk + 400#64) pCb (blk + 296#64) 0#32 1#32 hits misses rej ⋆
        (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd tcData.bag (bagAdd hBag restRoots))) ⋆
         F_frame))))) m)
  obtain ⟨mT, mRest2, hu2, hd2, hT, hRest2⟩ := sep_iff.mp hRest1
  obtain ⟨mB, mRest3, hu3, hd3, hB, hRest3⟩ := sep_iff.mp hRest2
  obtain ⟨mHk, mRest4, hu4, hd4, hHk, hRest4⟩ := sep_iff.mp hRest3
  obtain ⟨R1, hUp⟩ := envData.upEnv_zero (R := emp) (by rw [sep_emp]; exact hE)
  obtain ⟨R2, hHdr⟩ := tcData.header (R := emp) (by rw [sep_emp]; exact hT)
  rcases hB with ⟨hnp1, hnpLe, hpinsNe, hpesLen, hMvDen, mvTc, oldMvEnv, hBagEq, hMvInv, hmB⟩
  subst hBagEq
  cases hpes : pes with
  | nil => rw [hpes] at hpesLen; simp at hpesLen; omega
  | cons e0 restPes =>
    have hPin0Ne : e0.1 ≠ 0#64 := by
      have hp0 := hMvDen.2.2.2.2.2.2; rw [hpes] at hp0
      have hlenMv : 0 < mvM.pins.length := by have := hp0.1; simp at this; omega
      exact (hp0.2 0 (by simp) hlenMv).1
    rw [hpes] at hmB
    obtain ⟨mMvTc, mMidPins, huTc, hdTc, hMvTcMem, hMidPins⟩ := sep_iff.mp (by fperm hmB :
      (mvTc.mem st blk rt 0#64 oldMvEnv ⋆
        (lkDecodeModeVBlkBodyMidMem blk rsl ev roH pm cw cs pins np pExec ⋆
         univPinArrayMem pins (e0 :: restPes))) mB)
    obtain ⟨mMid, mPins, huMP, hdMP, ⟨t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12, hMidMem⟩,
      hPins⟩ := sep_iff.mp hMidPins
    let mvTcRest : Mem 64 → Prop :=
      cell64 blk rt ⋆ cell64 (blk + 8#64) 0#64 ⋆
      lkNameGenMem (blk + 24#64) mvTc.ngPfx mvTc.ngIdx ⋆
      mvTc.c0.mem st (blk + 40#64) ⋆ mvTc.c1.mem st (blk + 64#64) ⋆
      mvTc.c2.mem st (blk + 88#64) ⋆ mvTc.c3.mem st (blk + 112#64) ⋆
      mvTc.c4.mem st (blk + 136#64) ⋆ mvTc.s0.mem st (blk + 160#64) ⋆
      mvTc.s1.mem st (blk + 184#64) ⋆ cell64 (blk + 208#64) mvTc.envVer
    have hMvTcSplit : (cell64 (blk + 16#64) oldMvEnv ⋆ mvTcRest) mMvTc := by
      unfold LkDecodeTcStateData.mem at hMvTcMem; dsimp only [mvTcRest]; fperm hMvTcMem
    obtain ⟨mCellMv, mMvRest, huMv, hdMv, hCellMv, hMvRest⟩ := sep_iff.mp hMvTcSplit
    have hMidFlat : (cell64 (blk + 296#64) blk ⋆ cell64 ((blk + 296#64) + 8#64) (blk + 216#64) ⋆
        cell64 ((blk + 216#64) + 16#64) pins ⋆ cell64 ((blk + 216#64) + 24#64) np ⋆
        (lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
         cell64 (blk + 216#64) rsl ⋆ cell64 ((blk + 216#64) + 8#64) ev ⋆
         cell64 ((blk + 296#64) + 16#64) (blk + 248#64) ⋆
         cell64 ((blk + 296#64) + 24#64) roH ⋆ cell64 ((blk + 296#64) + 32#64) pm ⋆
         cell64 ((blk + 296#64) + 40#64) cw ⋆ cell64 ((blk + 296#64) + 48#64) cs ⋆
         cell64 ((blk + 296#64) + 56#64) pExec ⋆ cell64 ((blk + 296#64) + 64#64) u8 ⋆
         cell64 ((blk + 296#64) + 72#64) u9 ⋆ cell64 ((blk + 296#64) + 80#64) u10 ⋆
         cell64 ((blk + 296#64) + 88#64) u11 ⋆ cell64 ((blk + 296#64) + 96#64) u12)) mMid := by
      unfold lkSfHookCfgMem lkSfModeVCtxMem at hMidMem; fperm hMidMem
    have hHkFlat : (cell64 ((blk + 400#64) + 8#64) (blk + 296#64) ⋆
        cell (t := i32) ((blk + 400#64) + 16#64) 0#32 ⋆
        cell (t := i32) ((blk + 400#64) + 20#64) 1#32 ⋆
        (cell64 (blk + 400#64) pCb ⋆ cell64 ((blk + 400#64) + 24#64) hits ⋆
         cell64 ((blk + 400#64) + 32#64) misses ⋆ cell64 ((blk + 400#64) + 40#64) rej)) mHk := by
      unfold lkAccelHooksMem at hHk; fperm hHk
    have hPinsFlat : (cell64 pins e0.1 ⋆
        (cell64 (pins + 8#64) e0.2.1 ⋆ cell (t := i32) (pins + 16#64) e0.2.2.1 ⋆
         cell (t := i32) (pins + 20#64) e0.2.2.2.1 ⋆ cell64 (pins + 24#64) e0.2.2.2.2 ⋆
         univPinArrayMem (pins + 32#64) restPes)) mPins := by
      unfold univPinArrayMem univPinEntryMem at hPins; fperm hPins
    have hOuterSplit : (cell64 (blk + 16#64) oldMvEnv ⋆
        (Eq mE ⋆ Eq mT ⋆ Eq mMid ⋆ Eq mPins ⋆ Eq mMvRest ⋆ Eq mHk ⋆ Eq mRest4)) m := by
      have hB0 : (cell64 (blk + 16#64) oldMvEnv ⋆ (Eq mMvRest ⋆ (Eq mMid ⋆ Eq mPins))) mB :=
        sep_iff.mpr ⟨mMvTc, mMidPins, huTc, hdTc,
          sep_iff.mpr ⟨mCellMv, mMvRest, huMv, hdMv, hCellMv, rfl⟩,
          sep_iff.mpr ⟨mMid, mPins, huMP, hdMP, rfl, rfl⟩⟩ |> fun hx => by fperm hx
      have hAll0 : (Eq mE ⋆ (Eq mT ⋆ ((cell64 (blk + 16#64) oldMvEnv ⋆
          (Eq mMvRest ⋆ (Eq mMid ⋆ Eq mPins))) ⋆ (Eq mHk ⋆ Eq mRest4)))) m :=
        sep_iff.mpr ⟨mE, mRest1, hu1, hd1, rfl,
          sep_iff.mpr ⟨mT, mRest2, hu2, hd2, rfl,
            sep_iff.mpr ⟨mB, mRest3, hu3, hd3, hB0,
              sep_iff.mpr ⟨mHk, mRest4, hu4, hd4, rfl, rfl⟩⟩⟩⟩
      fperm hAll0
    obtain ⟨mCell0, mO, huO, hdO, hC0, hO⟩ := sep_iff.mp hOuterSplit
    let C10 : Mem 64 → Prop :=
      cell64 (stRaw + 16#64) envRaw ⋆ cell64 (envRaw + 48#64) 0#64 ⋆
      cell64 ((blk + 400#64) + 8#64) (blk + 296#64) ⋆
      cell (t := i32) ((blk + 400#64) + 16#64) 0#32 ⋆
      cell (t := i32) ((blk + 400#64) + 20#64) 1#32 ⋆
      cell64 (blk + 296#64) blk ⋆ cell64 ((blk + 296#64) + 8#64) (blk + 216#64) ⋆
      cell64 ((blk + 216#64) + 16#64) pins ⋆ cell64 ((blk + 216#64) + 24#64) np ⋆
      cell64 pins e0.1
    have hPreMO : (C10 ⋆
        (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ R1 ⋆ R2 ⋆
         lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
         cell64 (blk + 216#64) rsl ⋆ cell64 ((blk + 216#64) + 8#64) ev ⋆
         cell64 ((blk + 296#64) + 16#64) (blk + 248#64) ⋆
         cell64 ((blk + 296#64) + 24#64) roH ⋆ cell64 ((blk + 296#64) + 32#64) pm ⋆
         cell64 ((blk + 296#64) + 40#64) cw ⋆ cell64 ((blk + 296#64) + 48#64) cs ⋆
         cell64 ((blk + 296#64) + 56#64) pExec ⋆ cell64 ((blk + 296#64) + 64#64) u8 ⋆
         cell64 ((blk + 296#64) + 72#64) u9 ⋆ cell64 ((blk + 296#64) + 80#64) u10 ⋆
         cell64 ((blk + 296#64) + 88#64) u11 ⋆ cell64 ((blk + 296#64) + 96#64) u12 ⋆
         cell64 (blk + 400#64) pCb ⋆ cell64 ((blk + 400#64) + 24#64) hits ⋆
         cell64 ((blk + 400#64) + 32#64) misses ⋆ cell64 ((blk + 400#64) + 40#64) rej ⋆
         cell64 (pins + 8#64) e0.2.1 ⋆ cell (t := i32) (pins + 16#64) e0.2.2.1 ⋆
         cell (t := i32) (pins + 20#64) e0.2.2.2.1 ⋆ cell64 (pins + 24#64) e0.2.2.2.2 ⋆
         univPinArrayMem (pins + 32#64) restPes ⋆ Eq mMvRest ⋆ Eq mRest4)) mO := by
      have t1' := sep_mono (P := Eq mE) (fun _ h => h ▸ hUp) (by fperm hO)
      have t2' := sep_mono (P := Eq mT) (fun _ h => h ▸ hHdr) (by fperm t1')
      have t3' := sep_mono (P := Eq mMid) (fun _ h => h ▸ hMidFlat) (by fperm t2')
      have t4' := sep_mono (P := Eq mHk) (fun _ h => h ▸ hHkFlat) (by fperm t3')
      have t5' := sep_mono (P := Eq mPins) (fun _ h => h ▸ hPinsFlat) (by fperm t4')
      dsimp only [C10]; fperm t5'
    obtain ⟨mC10, mR10, hu10, hd10, hC10, _⟩ := sep_iff.mp hPreMO
    have hPreMem : (cell64 (stRaw + 16#64) envRaw ⋆ cell64 (envRaw + 48#64) 0#64 ⋆
        cell64 ((blk + 400#64) + 8#64) (blk + 296#64) ⋆
        cell (t := i32) ((blk + 400#64) + 16#64) 0#32 ⋆
        cell (t := i32) ((blk + 400#64) + 20#64) 1#32 ⋆
        cell64 (blk + 296#64) blk ⋆ cell64 ((blk + 296#64) + 8#64) (blk + 216#64) ⋆
        cell64 ((blk + 216#64) + 16#64) pins ⋆ cell64 ((blk + 216#64) + 24#64) np ⋆
        cell64 pins e0.1 ⋆ cell64 (blk + 16#64) oldMvEnv ⋆ Eq mR10) m := by
      have h0 : (cell64 (blk + 16#64) oldMvEnv ⋆ (C10 ⋆ Eq mR10)) m :=
        sep_iff.mpr ⟨mCell0, mO, huO, hdO, hC0,
          sep_iff.mpr ⟨mC10, mR10, hu10, hd10, hC10, rfl⟩⟩
      dsimp only [C10] at h0; fperm h0
    refine ⟨hrtNe, hstNe, lkDecodeModel.den_ne_zero st _ _ hden,
      envRaw, blk + 296#64, blk, blk + 216#64, pins, np, e0.1, oldMvEnv, Eq mR10,
      henvNe, hpinsNe, hnp1, hPin0Ne, hPreMem, fun m' hm' => ?_⟩
    have hSubSep : ∀ {P Q : Mem 64 → Prop},
        (∀ x y, P x → P y → x = y) → (∀ x y, Q x → Q y → x = y) →
        ∀ x y, (P ⋆ Q) x → (P ⋆ Q) y → x = y := fun hP hQ x y hx hy => by
      obtain ⟨x1, x2, rfl, _, hx1, hx2⟩ := sep_iff.mp hx
      obtain ⟨y1, y2, rfl, _, hy1, hy2⟩ := sep_iff.mp hy
      rw [hP x1 y1 hx1 hy1, hQ x2 y2 hx2 hy2]
    have hSubEq : ∀ {m1 : Mem 64} x y, Eq m1 x → Eq m1 y → x = y :=
      fun _ _ h1 h2 => h1.symm.trans h2
    have hSubC10 : ∀ x y, (C10 ⋆ Eq mR10) x → (C10 ⋆ Eq mR10) y → x = y := by
      dsimp only [C10]
      refine hSubSep (hSubSep (hSubSep (hSubSep (hSubSep (hSubSep (hSubSep (hSubSep
        (hSubSep (hSubSep hSubEq hSubEq) hSubEq) hSubEq) hSubEq) hSubEq) hSubEq) hSubEq)
        hSubEq) hSubEq) hSubEq
    obtain ⟨mCell', mO', hu', hd', hC', hO'⟩ := sep_iff.mp (by dsimp only [C10]; fperm hm' :
      (cell64 (blk + 16#64) envRaw ⋆ (C10 ⋆ Eq mR10)) m')
    have hmOeq : mO' = mO :=
      hSubC10 mO' mO hO' (sep_iff.mpr ⟨mC10, mR10, hu10, hd10, hC10, rfl⟩)
    rw [hmOeq] at hu' hd'
    have hm'Re : (cell64 (blk + 16#64) envRaw ⋆
        (Eq mE ⋆ Eq mT ⋆ Eq mMid ⋆ Eq mPins ⋆ Eq mMvRest ⋆ Eq mHk ⋆ Eq mRest4)) m' :=
      sep_iff.mpr ⟨mCell', mO, hu', hd', hC', hO⟩
    have hm'Body : (lkDecodeModeVBlkBodyInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np pExec
        (e0 :: restPes) mvM st mvTc.bag ⋆
        (envData.mem st envRaw ⋆ tcData.mem st stRaw rt 0#64 envRaw ⋆
         lkAccelHooksMem (blk + 400#64) pCb (blk + 296#64) 0#32 1#32 hits misses rej ⋆
         lkDecodeModel.inv rt st
           (bagAdd envData.bag (bagAdd tcData.bag (bagAdd mvTc.bag restRoots))) ⋆
         F_frame)) m' := by
      have t1' := sep_mono (P := Eq mE) (fun _ h => h ▸ hE) (by fperm hm'Re)
      have t2' := sep_mono (P := Eq mT) (fun _ h => h ▸ hT) (by fperm t1')
      have t3' := sep_mono (P := Eq mMvRest) (fun _ h => h ▸ hMvRest) (by fperm t2')
      have hMidP : lkDecodeModeVBlkBodyMidMem blk rsl ev roH pm cw cs pins np pExec mMid :=
        ⟨t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12, hMidMem⟩
      have t4' := sep_mono (P := Eq mMid) (fun _ h => h ▸ hMidP) (by fperm t3')
      have t5' := sep_mono (P := Eq mPins) (fun _ h => h ▸ hPins) (by fperm t4')
      have t6' := sep_mono (P := Eq mHk) (fun _ h => h ▸ hHk) (by fperm t5')
      have t7' := sep_mono (P := Eq mRest4) (fun _ h => h ▸ hRest4) (by fperm t6')
      have t8' : (({ mvTc with envVer := mvTc.envVer }.mem st blk rt 0#64 envRaw ⋆
          lkDecodeModeVBlkBodyMidMem blk rsl ev roH pm cw cs pins np pExec ⋆
          univPinArrayMem pins (e0 :: restPes)) ⋆
          (envData.mem st envRaw ⋆ tcData.mem st stRaw rt 0#64 envRaw ⋆
           lkAccelHooksMem (blk + 400#64) pCb (blk + 296#64) 0#32 1#32 hits misses rej ⋆
           lkDecodeModel.inv rt st
             (bagAdd envData.bag (bagAdd tcData.bag (bagAdd mvTc.bag restRoots))) ⋆
           F_frame)) m' := by
        have hMvRe : ({ mvTc with envVer := mvTc.envVer }.mem st blk rt 0#64 envRaw) =
            (cell64 (blk + 16#64) envRaw ⋆ mvTcRest) := by
          unfold LkDecodeTcStateData.mem; dsimp only [mvTcRest]
          funext mx; apply propext; exact ⟨fun h => by fperm h, fun h => by fperm h⟩
        rw [hMvRe]; fperm t7'
      exact sep_mono (fun _ h => lkDecodeModeVBlkBodyInv_sync_mvEnv henvNe hnp1 hnpLe hpinsNe
        (hpes ▸ hpesLen) (hpes ▸ hMvDen) hMvInv h) t8'
    refine ⟨st, bagEmpty, mvTc.bag, envData, tcData, hits, misses, rej,
      LkDecodePreservesOn.refl _ _ _, hEnv, hTc, ?_⟩
    rw [bagAdd_empty_left]; fperm hm'Body

/-- **Concrete-Invariant Universal Mode-V Arena Capstone (`sfUnivModeVArenaDomChecked`):**
eliminates ALL `EnvInv`, `TcInv`, `MvTcInv`, `hEnvInit`, `hTcInit`, `hMvTcInit`, and `hMvTcLoc`
parameters from `lk_sf_check_arena_native_modeV_hbody_castB_stepPolicy_total_domChecked` by
plugging in our concrete `sfSafeEnvInv` & `sfSafeMvTcInv`! -/
theorem lk_sf_check_arena_native_modeV_hbody_safeInv_domChecked
    {CanonAxOk : LkAxiomVal → Prop} {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns) (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor ≤ maxB) (hsc : stepCost ≤ maxB) {pCb pExec : BitVec 64}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hInM : SpecMono S_declIn) (hOutM : SpecMono S_declOut)
    (hDeclOut : (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclsHooks).Has
      "lk_sf_check_decl_hooks" S_declOut)
    {ins : NativeInputs} {inBufs scrBufs : List (BitVec 64 × List UInt8)} {m0 : Mem 64}
    (hDom : sfUnivModeVArenaDomChecked ins = true) (hin : ArenaMatchesInputs inBufs ins)
    (hscr : ArenaMatchesScratch scrBufs (lkSfArenaAbiModeV sfSlabLen).scratch)
    (hnwi : ArenaNoWrap inBufs)
    (hCb : (inBufs[1]!).1 ≠ 0#64 → ro.codeAddr "lk_sf_mode_v_cb" = some pCb)
    (hEx : (inBufs[1]!).1 ≠ 0#64 → ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec)
    (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m0)
    (hStep : ∀ (slabPtr hooks envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundCastBStep CanonAxOk sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn S_declOut
        slabPtr 0#64 stRaw envRaw declsPtr hooks)
    (hSafePlainIn : (inBufs[1]!).1 = 0#64 →
      SfDeclStepTotalSafe S_declIn (fun _ => True) sfSafeEnvInv sfSafeMvTcInv bagEmpty
        (scrBufs[0]!).1 0#64 sfPlainHookInv (fun _ => False))
    (hSafePlainOut : (inBufs[1]!).1 = 0#64 →
      SfDeclStepTotalSafe S_declOut (fun _ => True) sfSafeEnvInv sfSafeMvTcInv bagEmpty
        (scrBufs[0]!).1 0#64 sfPlainHookInv (fun _ => False))
    (hSafeMvIn : (inBufs[1]!).1 ≠ 0#64 →
      ∀ (blk rsl ev roH pm cw cs pins np : BitVec 64)
        (pes : List PinEntryTuple) (mvM : UnivModeVBlob),
        blk ≠ 0#64 → univDecodeModeVBlobPure ins[1]! = some mvM →
        1 ≤ np.toNat → np.toNat ≤ 256 → pins ≠ 0#64 → pes.length = np.toNat →
        SfDeclStepTotalSafe S_declIn (fun _ => True) sfSafeEnvInv sfSafeMvTcInv
          (sfModeVRootsBag rsl ev roH pm cw cs pes) (scrBufs[0]!).1 (blk + 400#64)
          (lkDecodeModeVBlkInv sfSafeMvTcInv (scrBufs[0]!).1 blk rsl ev roH pm cw cs pins np
            pCb pExec pes mvM)
          (fun q => q = blk ∨ q = pins))
    (hSafeMvOut : (inBufs[1]!).1 ≠ 0#64 →
      ∀ (blk rsl ev roH pm cw cs pins np : BitVec 64)
        (pes : List PinEntryTuple) (mvM : UnivModeVBlob),
        blk ≠ 0#64 → univDecodeModeVBlobPure ins[1]! = some mvM →
        1 ≤ np.toNat → np.toNat ≤ 256 → pins ≠ 0#64 → pes.length = np.toNat →
        SfDeclStepTotalSafe S_declOut (fun _ => True) sfSafeEnvInv sfSafeMvTcInv
          (sfModeVRootsBag rsl ev roH pm cw cs pes) (scrBufs[0]!).1 (blk + 400#64)
          (lkDecodeModeVBlkInv sfSafeMvTcInv (scrBufs[0]!).1 blk rsl ev roH pm cw cs pins np
            pCb pExec pes mvM)
          (fun q => q = blk ∨ q = pins)) :
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      lk_sf_check_arena_native.body
      (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV sfSlabLen).args.toList) m0
      (fun rets m' =>
        ∃ outs : NativeOutputs,
          ArenaReadsOuts m' scrBufs (lkSfArenaAbiModeV sfSlabLen).outs outs ∧
          sfUnivStepNativePostCastB CanonAxOk ins ⟨rets.1, outs⟩)
      (fun _ _ _ _ => False) :=
  lk_sf_check_arena_native_modeV_hbody_castB_stepPolicy_total_domChecked deps api hL2Sub modeV ro
    hL1Le hndRt hfl hsc hInM hOutM hDeclOut hDom hin hscr hnwi hCb hEx hm hStep
    sfSafeEnvInv_empty sfSafeTcInv_init (fun _ => sfSafeMvTcInv_init)
    (fun _ blk hblk => sfSafeMvTcInv_mvLocal (scrBufs[0]!).1 blk hblk)
    hSafePlainIn hSafePlainOut hSafeMvIn hSafeMvOut

/-- **Concrete-Invariant Pass-2 NativeBin (`sfCanonΓWithNb`) Mode-V Arena Capstone!** -/
theorem lk_sf_check_arena_native_modeV_hbody_safeInv_withNb_domChecked
    {CanonAxOk : LkAxiomVal → Prop} {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns) (ro : RoState)
    (bins : List VerifiedNativeBin)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor ≤ maxB) (hsc : stepCost ≤ maxB) {pCb pExec : BitVec 64}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hInM : SpecMono S_declIn) (hOutM : SpecMono S_declOut)
    (hDeclOut : (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro sf3bPreDeclsHooks).Has
      "lk_sf_check_decl_hooks" S_declOut)
    {ins : NativeInputs} {inBufs scrBufs : List (BitVec 64 × List UInt8)} {m0 : Mem 64}
    (hDom : sfUnivModeVArenaDomChecked ins = true) (hin : ArenaMatchesInputs inBufs ins)
    (hscr : ArenaMatchesScratch scrBufs (lkSfArenaAbiModeV sfSlabLen).scratch)
    (hnwi : ArenaNoWrap inBufs)
    (hCb : (inBufs[1]!).1 ≠ 0#64 → ro.codeAddr "lk_sf_mode_v_cb" = some pCb)
    (hEx : (inBufs[1]!).1 ≠ 0#64 → ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec)
    (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m0)
    (hStep : ∀ (slabPtr hooks envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundCastBStep CanonAxOk sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn S_declOut
        slabPtr 0#64 stRaw envRaw declsPtr hooks)
    (hSafePlainIn : (inBufs[1]!).1 = 0#64 →
      SfDeclStepTotalSafe S_declIn (fun _ => True) sfSafeEnvInv sfSafeMvTcInv bagEmpty
        (scrBufs[0]!).1 0#64 sfPlainHookInv (fun _ => False))
    (hSafePlainOut : (inBufs[1]!).1 = 0#64 →
      SfDeclStepTotalSafe S_declOut (fun _ => True) sfSafeEnvInv sfSafeMvTcInv bagEmpty
        (scrBufs[0]!).1 0#64 sfPlainHookInv (fun _ => False))
    (hSafeMvIn : (inBufs[1]!).1 ≠ 0#64 →
      ∀ (blk rsl ev roH pm cw cs pins np : BitVec 64)
        (pes : List PinEntryTuple) (mvM : UnivModeVBlob),
        blk ≠ 0#64 → univDecodeModeVBlobPure ins[1]! = some mvM →
        1 ≤ np.toNat → np.toNat ≤ 256 → pins ≠ 0#64 → pes.length = np.toNat →
        SfDeclStepTotalSafe S_declIn (fun _ => True) sfSafeEnvInv sfSafeMvTcInv
          (sfModeVRootsBag rsl ev roH pm cw cs pes) (scrBufs[0]!).1 (blk + 400#64)
          (lkDecodeModeVBlkInv sfSafeMvTcInv (scrBufs[0]!).1 blk rsl ev roH pm cw cs pins np
            pCb pExec pes mvM)
          (fun q => q = blk ∨ q = pins))
    (hSafeMvOut : (inBufs[1]!).1 ≠ 0#64 →
      ∀ (blk rsl ev roH pm cw cs pins np : BitVec 64)
        (pes : List PinEntryTuple) (mvM : UnivModeVBlob),
        blk ≠ 0#64 → univDecodeModeVBlobPure ins[1]! = some mvM →
        1 ≤ np.toNat → np.toNat ≤ 256 → pins ≠ 0#64 → pes.length = np.toNat →
        SfDeclStepTotalSafe S_declOut (fun _ => True) sfSafeEnvInv sfSafeMvTcInv
          (sfModeVRootsBag rsl ev roH pm cw cs pes) (scrBufs[0]!).1 (blk + 400#64)
          (lkDecodeModeVBlkInv sfSafeMvTcInv (scrBufs[0]!).1 blk rsl ev roH pm cw cs pins np
            pCb pExec pes mvM)
          (fun q => q = blk ∨ q = pins)) :
    Func.wpRoInd ro (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins) ro)
      lk_sf_check_arena_native.body
      (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV sfSlabLen).args.toList) m0
      (fun rets m' =>
        ∃ outs : NativeOutputs,
          ArenaReadsOuts m' scrBufs (lkSfArenaAbiModeV sfSlabLen).outs outs ∧
          sfUnivStepNativePostCastB CanonAxOk ins ⟨rets.1, outs⟩)
      (fun _ _ _ _ => False) :=
  lk_sf_check_arena_native_modeV_hbody_castB_stepPolicy_withNb_total_domChecked deps api hL2Sub ro
    bins hL1Le hndRt hfl hsc hInM hOutM hDeclOut hDom hin hscr hnwi hCb hEx hm hStep
    sfSafeEnvInv_empty sfSafeTcInv_init (fun _ => sfSafeMvTcInv_init)
    (fun _ blk hblk => sfSafeMvTcInv_mvLocal (scrBufs[0]!).1 blk hblk)
    hSafePlainIn hSafePlainOut hSafeMvIn hSafeMvOut

/-- **Concrete-Invariant `#[bs_kissat, mv_kissat]` Zero-Hyp Mode-V Arena Capstone!**
Discharges domain, 19-rule step-indexed policy, `lkTcStateDestroyExtSpec`, `filePtr = 0#64`,
AND concrete `sfSafeEnvInv`/`sfSafeMvTcInv` (`0` invariant-init/locality hyps!) simultaneously! -/
theorem lk_sf_check_arena_native_modeV_hbody_safeInv_kissat_zeroHyp
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns) (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor ≤ maxB) (hsc : stepCost ≤ maxB) {pCb pExec : BitVec 64}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hInM : SpecMono S_declIn) (hOutM : SpecMono S_declOut)
    (hDeclOut : (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclsHooks).Has
      "lk_sf_check_decl_hooks" S_declOut)
    {inBufs scrBufs : List (BitVec 64 × List UInt8)} {m0 : Mem 64}
    (hin : ArenaMatchesInputs inBufs #[bs_kissat, mv_kissat])
    (hscr : ArenaMatchesScratch scrBufs (lkSfArenaAbiModeV sfSlabLen).scratch)
    (hnwi : ArenaNoWrap inBufs)
    (hCb : (inBufs[1]!).1 ≠ 0#64 → ro.codeAddr "lk_sf_mode_v_cb" = some pCb)
    (hEx : (inBufs[1]!).1 ≠ 0#64 → ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec)
    (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m0)
    (hStep : ∀ (slabPtr hooks envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundCastBStep LkAxiomIsCanonStd3 sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn S_declOut
        slabPtr 0#64 stRaw envRaw declsPtr hooks)
    (hSafePlainIn : (inBufs[1]!).1 = 0#64 →
      SfDeclStepTotalSafe S_declIn (fun _ => True) sfSafeEnvInv sfSafeMvTcInv bagEmpty
        (scrBufs[0]!).1 0#64 sfPlainHookInv (fun _ => False))
    (hSafeMvIn : (inBufs[1]!).1 ≠ 0#64 →
      ∀ (blk rsl ev roH pm cw cs pins np : BitVec 64)
        (pes : List PinEntryTuple) (mvM : UnivModeVBlob),
        blk ≠ 0#64 → univDecodeModeVBlobPure mv_kissat = some mvM →
        1 ≤ np.toNat → np.toNat ≤ 256 → pins ≠ 0#64 → pes.length = np.toNat →
        SfDeclStepTotalSafe S_declIn (fun _ => True) sfSafeEnvInv sfSafeMvTcInv
          (sfModeVRootsBag rsl ev roH pm cw cs pes) (scrBufs[0]!).1 (blk + 400#64)
          (lkDecodeModeVBlkInv sfSafeMvTcInv (scrBufs[0]!).1 blk rsl ev roH pm cw cs pins np
            pCb pExec pes mvM)
          (fun q => q = blk ∨ q = pins)) :
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      lk_sf_check_arena_native.body
      (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV sfSlabLen).args.toList) m0
      (fun rets m' =>
        ∃ outs : NativeOutputs,
          ArenaReadsOuts m' scrBufs (lkSfArenaAbiModeV sfSlabLen).outs outs ∧
          sfUnivStepNativePostCastB LkAxiomIsCanonStd3 #[bs_kissat, mv_kissat] ⟨rets.1, outs⟩ ∧
          (rets.1 = 0#64 → SfBytesSoundCastB8 bs_kissat))
      (fun _ _ _ _ => False) :=
  lk_sf_check_arena_native_modeV_hbody_castB_stepPolicy_kissat_total_zeroHyp deps api hL2Sub
    modeV ro hL1Le hndRt hfl hsc hInM hOutM hDeclOut hin hscr hnwi hCb hEx hm hStep
    sfSafeEnvInv_empty sfSafeTcInv_init (fun _ => sfSafeMvTcInv_init)
    (fun _ blk hblk => sfSafeMvTcInv_mvLocal (scrBufs[0]!).1 blk hblk)
    hSafePlainIn hSafeMvIn

end

/-! ## 5. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 lkSfModeVRunJitSpec_mono
#assert_std3 lkSfModeVExecSpec_mono
#assert_std3 lkSfModeVCbGatesSpec_mono
#assert_std3 sfCanonΓplain_has_mode_v_cb_full
#assert_std3 lkDecMkProd_decode_total_safe
#assert_std3 lkDecMkResOk_decode_total_safe
#assert_std3 lkSfModeVRunJit_decode_total_safe
#assert_std3 SfModeVBlobSafeMeta
#assert_std3 SfModeVCheckProofSafe
#assert_std3 lkSfModeVCb_total_safe
#assert_std3 lkSfModeVCb_satisfies_accelCbTotalSafe
#assert_std3 lkTcAccelDispatch_modeV_total_safe
#assert_std3 sfDeclStepTotalSafe_modeV_of_plain_and_hook
#assert_std3 sfDeclStepTotalSafe_nvPosModeV_safeInv
#assert_std3 lk_sf_check_arena_native_modeV_hbody_safeInv_domChecked
#assert_std3 lk_sf_check_arena_native_modeV_hbody_safeInv_withNb_domChecked
#assert_std3 lk_sf_check_arena_native_modeV_hbody_safeInv_kissat_zeroHyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeAll
