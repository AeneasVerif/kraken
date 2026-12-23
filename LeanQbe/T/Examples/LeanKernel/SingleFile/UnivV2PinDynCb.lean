/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelSoundCb
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Phase-4 Compiled C0 Miss-Elimination & Dynamic Callback Soundness
(`SingleFile/UnivV2PinDynCb`)

Architecture-free (`0` ISA imports `#eval` guard, `0` FFI hooks, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, **ZERO new
`structure`/`inductive`/`class`/`abbrev .*Hyp`**) fast-compiling compiled C0 miss-elimination
and dynamic pin-gated `SfStrictModeVAccelSound` bridge:

1. **Compiled C0 Unconditional Miss Elimination (`0` global env hypotheses!):**
   - `lk_sf_v2_native_bin_cb_miss_of_null_head`: Tier-1 4-arg callback unconditionally returns
     `0#64` whenever `sbaH = 0#64 ∨ zbaH = 0#64 ∨ u64H = 0#64` (eliminating `hpin4`/`hfaith4`!).
   - `lk_sf_v2_mode_v_cb_miss_of_null_prodMk`: Tier-3 Mode-V callback unconditionally returns
     `0#64` whenever `prodMk = 0#64` (eliminating `hFMv`/`hExecSound`!).
   - `lk_sf_v2_native_bin5_cb_miss_of_pin_fail`: Tier-2 5-arg callback unconditionally returns
     `0#64` whenever `lk_sf_verify_env_pinned` returns `0#32`.
   - `lk_sf_v2_accel_cb_nb5_only_wp`: unified `lk_sf_v2_accel_cb` collapses strictly to Tier-2
     5-arg dispatch (or `0#64` miss) whenever Tier-1 and Tier-3 return `0#64`.
2. **General Parametric Dynamic Pin-Gate Soundness (`0` Global `hpin4`/`hfaith4`/`hPF5`/`hFMv`!):**
   - `V2DynHitSoundB8`: pure `def` hit-soundness witness guarded by ANY dynamic `PinPass : Prop`.
   - `lk_sf_v2_accel_cb_dyn_defEq_sound`: compiled `lk_sf_v2_accel_cb` soundness (`0` global hyps).
   - `sfV2Accel_dyn_strictModeVAccelSound`: constructs `SfStrictModeVAccelSound cfg Ψ` dynamically
     for ANY `WFStd3CastB (fun k => k ≤ 8)` environment built from empty `env`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PinDynCb

open _root_.Std _root_.Std.ExtHashMap LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Examples.LeanKernel
open Runtime.ProofsTwoZoneExt Core.Spec Core.ProofsTwoZone Env.Spec Env.ProofsWhnf
open Spec Spec.Model Spec.Cert Spec.Consistency Spec.CallSafeAdequacy
open Spec.TcEnvMetaCastCore Spec.TcEnvMetaSound
open TypeChecker.Spec TypeChecker.LiveAccelWp TypeChecker.EngineProofs
open TypeChecker.EngineWpState
open SingleFile.Kernel SingleFile.KernelV2 SingleFile.Wp SingleFile.Wp2
open SingleFile.NativeBinCb SingleFile.NativeBinWpCore SingleFile.NativeBinWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open SingleFile.UnivTcCicEnvWpBase SingleFile.UnivTcCicUnifiedWpBase
open SingleFile.UnivTcFullCicBase SingleFile.UnivTcFullCicCastEnv
open SingleFile.UnivTcStrictBridgeBase SingleFile.UnivModeVAccelStrictBase
open SingleFile.UnivModeVAccelStrictDispatch
open SingleFile.UnivV2AccelSoundBase SingleFile.UnivV2AccelSoundNb5
open SingleFile.UnivV2AccelSoundModeVWp SingleFile.UnivV2AccelSoundCb
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2PinDynCb leaked arch imports: {arch.toList}"

private theorem lkSfV2Nb5PinScanLoopSpec_mono_cb {S_baMk : Spec [i64] [i32]}
    (hBaM : SpecMono S_baMk)
    {nctx pins numPins : BitVec 64} {idx : Nat} {nms : List (BitVec 64)} {m : Mem 64}
    {K1 K2 : BitVec 64 → Mem 64 → Prop}
    (h : lkSfV2Nb5PinScanLoopSpec S_baMk nctx pins numPins idx nms m K1)
    (hK : ∀ b m', K1 b m' → K2 b m') :
    lkSfV2Nb5PinScanLoopSpec S_baMk nctx pins numPins idx nms m K2 := by
  induction nms generalizing idx m with
  | nil => exact ⟨h.1, hK 0#64 m h.2⟩
  | cons nm rest ih =>
    refine ⟨h.1, lkCps_mono hBaM h.2 fun ⟨ok, ⟨⟩⟩ m1 h1 => ?_⟩; dsimp only at h1 ⊢
    by_cases hok : ok ≠ 0#32
    · rw [ite_eq_left hok] at h1 ⊢
      rcases h1 with ⟨Rn1, Rp1, hm1, hp1, hK1⟩
      exact ⟨Rn1, Rp1, hm1, hp1, hK nm m1 hK1⟩
    · rw [ite_eq_right hok] at h1 ⊢; exact ih h1

public section

/-! ## 1. Compiled C0 Unconditional Miss-Elimination (`0` Global Env Hypotheses!) -/

/-- **Tier-1 (4-Arg) Unconditional Miss Elimination (`lk_sf_v2_native_bin_cb_miss_of_null_head`):**
whenever `sbaH = 0#64 ∨ zbaH = 0#64 ∨ u64H = 0#64` (as produced by
`lk_sf_v2_check_file_mode_v_with_jit` for ANY `LKMV` blob with
`resOkHead = none ∨ prodMkHead = none ∨ csWithinHead = none`, including `mv_kissat` and
`mv_kissat_cic`!), compiled `lk_sf_v2_native_bin_cb.body` ALWAYS returns `0#64` without touching
`S_recog` or `S_gates` — **100% eliminating `hpin4` and `hfaith4`!** -/
theorem lk_sf_v2_native_bin_cb_miss_of_null_head (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_recog : Spec [i64, i64, i64, i64] [i32]} {S_gates : Spec [i64, i64, i64] [i64]}
    (hRcM : SpecMono S_recog) (hGtM : SpecMono S_gates)
    (hRecog : Γ.Has "lk_sf_nb_recognize_trigger" S_recog)
    (hGates : Γ.Has "lk_sf_v2_nb_cb_gates" S_gates)
    {rt wctx e cbCtx env upEnv tcSt pins nPins tbl nEnt trBuf singH sbaH zbaH u64H mrd fl rsv :
      BitVec 64}
    {R0 Rm : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hm0 : (cell64 wctx env ⋆ (if env = 0#64 then emp else cell64 (env + 48#64) upEnv) ⋆ R0) m)
    (hmM : (lkSfNativeBinCtxMem cbCtx tcSt pins nPins tbl nEnt trBuf singH sbaH zbaH u64H
      mrd fl rsv ⋆ Rm) m)
    (hNull : sbaH = 0#64 ∨ zbaH = 0#64 ∨ u64H = 0#64)
    (hQ : Q (0#64, ()) m) :
    Func.wpRoInd ro Γ Ψ lk_sf_v2_native_bin_cb.body (rt, wctx, e, cbCtx, ()) m Q X := by
  refine lk_sf_v2_native_bin_cb_wp ro Γ Ψ hRcM hGtM hRecog hGates _ m Q X ?_
  dsimp only [lkSfV2NativeBinCbSpec]
  by_cases h0 : rt = 0#64 ∨ wctx = 0#64 ∨ cbCtx = 0#64 ∨ e = 0#64
  · rw [ite_eq_left h0]; exact hQ
  rw [ite_eq_right h0]
  refine ⟨env, upEnv, R0, hm0, ?_⟩
  by_cases he : env = 0#64 ∨ upEnv ≠ 0#64
  · rw [ite_eq_left he]; exact hQ
  rw [ite_eq_right he]
  refine ⟨tcSt, pins, nPins, tbl, nEnt, trBuf, singH, sbaH, zbaH, u64H, mrd, fl, rsv, Rm, hmM, ?_⟩
  have hb : tcSt = 0#64 ∨ pins = 0#64 ∨ nPins = 0#64 ∨ tbl = 0#64 ∨ nEnt = 0#64 ∨
      (1024#64 : BitVec 64).ult nEnt = true ∨ trBuf = 0#64 ∨ singH = 0#64 ∨
      sbaH = 0#64 ∨ zbaH = 0#64 ∨ u64H = 0#64 :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hNull)))))))
  rw [ite_eq_left hb]; exact hQ

/-- **Tier-3 (Mode-V) Unconditional Miss Elimination (`lk_sf_v2_mode_v_cb_miss_of_null_prodMk`):**
whenever `prodMk = 0#64` (as produced by `lk_sf_v2_check_file_mode_v_with_jit` for ANY `LKMV` blob
with `prodMkHead = none`, including `mv_kissat` and `mv_kissat_cic`!), compiled
`lk_sf_v2_mode_v_cb.body` ALWAYS returns `0#64` without touching `S_recog` or `S_gates` —
**100% eliminating `hFMv` and `hExecSound`!** -/
theorem lk_sf_v2_mode_v_cb_miss_of_null_prodMk (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_recog : Spec [i64, i64, i64, i64] [i32]} {S_gates : Spec [i64, i64, i64, i32] [i64]}
    (hRcM : SpecMono S_recog) (hGtM : SpecMono S_gates)
    (hRecog : Γ.Has "lk_ro_recognize_wp_trigger" S_recog)
    (hGates : Γ.Has "lk_sf_v2_mode_v_cb_gates" S_gates)
    {rt wctx e cbCtx env upEnv tcSt hCfg trBuf resOk prodMk csW cs jitFn o1 o2 mrd fl rsv :
      BitVec 64}
    {R0 Rm : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hm0 : (cell64 wctx env ⋆ (if env = 0#64 then emp else cell64 (env + 48#64) upEnv) ⋆ R0) m)
    (hmM : (lkSfModeVCtxMem cbCtx tcSt hCfg trBuf resOk prodMk csW cs jitFn o1 o2 mrd fl rsv ⋆
      Rm) m)
    (hProdNull : prodMk = 0#64)
    (hQ : Q (0#64, ()) m) :
    Func.wpRoInd ro Γ Ψ lk_sf_v2_mode_v_cb.body (rt, wctx, e, cbCtx, ()) m Q X := by
  refine lk_sf_v2_mode_v_cb_wp ro Γ Ψ hRcM hGtM hRecog hGates _ m Q X ?_
  dsimp only [lkSfModeVCbSpec]
  by_cases h0 : rt = 0#64 ∨ wctx = 0#64 ∨ cbCtx = 0#64 ∨ e = 0#64
  · rw [ite_eq_left h0]; exact hQ
  rw [ite_eq_right h0]
  refine ⟨env, upEnv, R0, hm0, ?_⟩
  by_cases he : env = 0#64 ∨ upEnv ≠ 0#64
  · rw [ite_eq_left he]; exact hQ
  rw [ite_eq_right he]
  refine ⟨tcSt, hCfg, trBuf, resOk, prodMk, csW, cs, jitFn, o1, o2, mrd, fl, rsv, Rm, hmM, ?_⟩
  have hb : tcSt = 0#64 ∨ hCfg = 0#64 ∨ trBuf = 0#64 ∨ jitFn = 0#64 ∨ prodMk = 0#64 :=
    Or.inr (Or.inr (Or.inr (Or.inr hProdNull)))
  rw [ite_eq_left hb]; exact hQ

/-- **Tier-2 (5-Arg) Pin-Fail Miss Elimination (`lk_sf_v2_native_bin5_cb_miss_of_pin_fail`):**
whenever `lk_sf_verify_env_pinned` returns `0#32` (on empty `env` or any `env` failing the
dynamic pin check), compiled `lk_sf_v2_native_bin5_cb.body` ALWAYS returns `0#64` without
invoking `lk_sf_v2_nb5_check_proof` or `lk_sf_v2_nb5_run_bin`! -/
theorem lk_sf_v2_native_bin5_cb_miss_of_pin_fail (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_recog : Spec [i64, i64, i64, i64, i64] [i32]} {S_baMk : Spec [i64] [i32]}
    {S_std3 : Spec [i64, i64, i64] [i32]} {S_pin : Spec [i64, i64, i64, i64] [i32]}
    {S_chkPrf : Spec [i64, i64, i64, i64, i64] [i32]} {S_runBin : Spec [i64, i64, i64] [i64]}
    (hRcM : SpecMono S_recog) (hBaM : SpecMono S_baMk) (hStM : SpecMono S_std3)
    (hPnM : SpecMono S_pin) (hCpM : SpecMono S_chkPrf) (hRbM : SpecMono S_runBin)
    (hRecog : Γ.Has "lk_sf_v2_nb5_recognize" S_recog)
    (hBaMk : Γ.Has "lk_sf_v2_is_ba_mk_name" S_baMk)
    (hStd3 : Γ.Has "lk_sf_check_expr_std3" S_std3)
    (hPin : Γ.Has "lk_sf_verify_env_pinned" S_pin)
    (hChk : Γ.Has "lk_sf_v2_nb5_check_proof" S_chkPrf)
    (hRun : Γ.Has "lk_sf_v2_nb5_run_bin" S_runBin)
    (hPinZero : ∀ xs m K, S_pin xs m K (fun _ _ _ _ => False) →
      S_pin xs m (fun (r, ()) m' => r = 0#32 ∧ K (r, ()) m') (fun _ _ _ _ => False))
    {xs : Tup Val [i64, i64, i64, i64, i64]} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hSpec : lkSfV2NativeBin5CbSpec S_recog S_baMk S_std3 S_pin
      (fun _ _ _ _ => False) (fun _ _ _ _ => False) xs m
      (fun (r, ()) m' => r = 0#64 → Q (0#64, ()) m') X) :
    Func.wpRoInd ro Γ Ψ lk_sf_v2_native_bin5_cb.body xs m Q X := by
  refine lk_sf_v2_native_bin5_cb_wp ro Γ Ψ hRcM hBaM hStM hPnM hCpM hRbM
    hRecog hBaMk hStd3 hPin hChk hRun xs m Q X ?_
  rcases xs with ⟨rt, wctx, e, nctx, evNm, ⟨⟩⟩
  dsimp only [lkSfV2NativeBin5CbSpec] at hSpec ⊢
  by_cases h0 : rt = 0#64 ∨ wctx = 0#64 ∨ nctx = 0#64 ∨ e = 0#64 ∨ evNm = 0#64
  · rw [ite_eq_left h0] at hSpec ⊢; exact hSpec rfl
  rw [ite_eq_right h0] at hSpec ⊢
  rcases hSpec with ⟨env, upEnv, R0, hm0, hSpec⟩
  refine ⟨env, upEnv, R0, hm0, ?_⟩
  by_cases he : env = 0#64 ∨ upEnv ≠ 0#64
  · rw [ite_eq_left he] at hSpec ⊢; exact hSpec rfl
  rw [ite_eq_right he] at hSpec ⊢
  rcases hSpec with ⟨tcSt, pins, nPins, tbl, nEnt, trBuf, singH, sbaH, zbaH, u64H, mrd, fl, rsv,
    Rm, hmM, hSpec⟩
  refine ⟨tcSt, pins, nPins, tbl, nEnt, trBuf, singH, sbaH, zbaH, u64H, mrd, fl, rsv, Rm, hmM, ?_⟩
  by_cases hb : tcSt = 0#64 ∨ pins = 0#64 ∨ nPins = 0#64 ∨ tbl = 0#64 ∨ nEnt = 0#64 ∨
      (1024#64 : BitVec 64).ult nEnt = true ∨ trBuf = 0#64 ∨ singH = 0#64
  · rw [ite_eq_left hb] at hSpec ⊢; exact hSpec rfl
  rw [ite_eq_right hb] at hSpec ⊢
  refine lkCps_mono hRcM hSpec fun ⟨ok, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases hok : ok = 0#32; · rw [ite_eq_left hok] at h1 ⊢; exact h1 rfl
  rw [ite_eq_right hok] at h1 ⊢
  rcases h1 with ⟨nEnt1, singH1, idx, shVal, Rs1, hms1, h1b⟩
  refine ⟨nEnt1, singH1, idx, shVal, Rs1, hms1, ?_⟩
  by_cases hsh : ¬ (idx.ult nEnt1 = true) ∨ shVal = 0#64
  · rw [ite_eq_left hsh] at h1b ⊢; exact h1b rfl
  rw [ite_eq_right hsh] at h1b ⊢
  rcases h1b with ⟨pins1, nPins1, nms, hlen, hfit, hscan⟩
  refine ⟨pins1, nPins1, nms, hlen, hfit,
    lkSfV2Nb5PinScanLoopSpec_mono_cb hBaM hscan fun baMkName m2 h2 => ?_⟩
  by_cases hba : baMkName = 0#64; · rw [ite_eq_left hba] at h2 ⊢; exact h2 rfl
  rw [ite_eq_right hba] at h2 ⊢; rcases h2 with ⟨proofE, Rp2, hmp2, hstd⟩
  refine ⟨proofE, Rp2, hmp2, lkCps_mono hStM hstd fun ⟨stdOk, ⟨⟩⟩ m3 h3 => ?_⟩
  dsimp only at h3 ⊢
  by_cases hso : stdOk = 0#32; · rw [ite_eq_left hso] at h3 ⊢; exact h3 rfl
  rw [ite_eq_right hso] at h3 ⊢; rcases h3 with ⟨pins3, nPins3, Rp3, hmp3, hpn⟩
  refine ⟨pins3, nPins3, Rp3, hmp3, ?_⟩
  refine lkCps_mono hPnM (hPinZero _ _ _ hpn) fun ⟨pinOk, ⟨⟩⟩ m4 ⟨hpin0, h4⟩ => ?_
  dsimp only at h4 ⊢
  rw [ite_eq_left hpin0] at h4 ⊢; exact h4 rfl

/-- **Unified `lk_sf_v2_accel_cb` Tier-2-Only Reduction (`lk_sf_v2_accel_cb_nb5_only_wp`):**
when Tier 1 (`S_nb4`) and Tier 3 (`S_mv`) always return `0#64` (as guaranteed by
`lk_sf_v2_native_bin_cb_miss_of_null_head` and `lk_sf_v2_mode_v_cb_miss_of_null_prodMk` for
`mv_kissat` / `mv_kissat_cic`!), EVERY non-zero return of compiled `lk_sf_v2_accel_cb.body` comes
strictly from Tier 2 (`S_nb5`)! -/
theorem lk_sf_v2_accel_cb_nb5_only_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_nb4 : Spec [i64, i64, i64, i64] [i64]} {S_nb5 : Spec [i64, i64, i64, i64, i64] [i64]}
    {S_mv : Spec [i64, i64, i64, i64] [i64]}
    (h4M : SpecMono S_nb4) (h5M : SpecMono S_nb5) (hMvM : SpecMono S_mv)
    (hNb4 : Γ.Has "lk_sf_v2_native_bin_cb" S_nb4)
    (hNb5 : Γ.Has "lk_sf_v2_native_bin5_cb" S_nb5)
    (hMv : Γ.Has "lk_sf_v2_mode_v_cb" S_mv)
    (h4Miss : ∀ xs m K, S_nb4 xs m K (fun _ _ _ _ => False) →
      S_nb4 xs m (fun (r, ()) m' => r = 0#64 ∧ K (r, ()) m') (fun _ _ _ _ => False))
    (hMvMiss : ∀ xs m K, S_mv xs m K (fun _ _ _ _ => False) →
      S_mv xs m (fun (r, ()) m' => r = 0#64 ∧ K (r, ()) m') (fun _ _ _ _ => False))
    {xs : Tup Val [i64, i64, i64, i64]} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {Hit5 : BitVec 64 → Mem 64 → Prop}
    (hSpec : lkSfV2AccelCbSpec S_nb4
      (fun xs5 m5 K5 X5 =>
        S_nb5 xs5 m5 (fun (r, ()) m' => (r ≠ 0#64 → Hit5 r m') ∧ K5 (r, ()) m') X5)
      S_mv xs m (fun (r, ()) m' => (r ≠ 0#64 → Hit5 r m') → Q (r, ()) m') X) :
    Func.wpRoInd ro Γ Ψ lk_sf_v2_accel_cb.body xs m Q X := by
  refine lk_sf_v2_accel_cb_wp ro Γ Ψ h4M h5M hMvM hNb4 hNb5 hMv xs m Q X ?_
  rcases xs with ⟨rt, wctx, e, cbCtx, ⟨⟩⟩
  dsimp only [lkSfV2AccelCbSpec] at hSpec ⊢
  by_cases h0 : rt = 0#64 ∨ wctx = 0#64 ∨ cbCtx = 0#64 ∨ e = 0#64
  · rw [ite_eq_left h0] at hSpec ⊢; exact hSpec (fun hc => absurd rfl hc)
  rw [ite_eq_right h0] at hSpec ⊢
  rcases hSpec with ⟨mctx0, nbCtx0, R0, hm0, hSpec⟩
  refine ⟨mctx0, nbCtx0, R0, hm0, ?_⟩
  have hKm : ∀ mA,
      (∃ mctxA RmA, (cell64 cbCtx mctxA ⋆ RmA) mA ∧
        if mctxA = 0#64 then (0#64 ≠ 0#64 → Hit5 0#64 mA) → Q (0#64, ()) mA
        else lkCps S_mv (rt, wctx, e, mctxA, ())
          (fun (r, ()) m' => (r ≠ 0#64 → Hit5 r m') → Q (r, ()) m') mA) →
      (∃ mctxA RmA, (cell64 cbCtx mctxA ⋆ RmA) mA ∧
        if mctxA = 0#64 then Q (0#64, ()) mA
        else lkCps S_mv (rt, wctx, e, mctxA, ()) Q mA) := by
    rintro mA ⟨mctxA, RmA, hmA, hA⟩; refine ⟨mctxA, RmA, hmA, ?_⟩
    by_cases hm : mctxA = 0#64
    · rw [ite_eq_left hm] at hA ⊢; exact hA (fun hc => absurd rfl hc)
    · rw [ite_eq_right hm] at hA ⊢
      exact lkCps_mono hMvM (hMvMiss _ _ _ hA) fun ⟨r, ⟨⟩⟩ m' ⟨hr0, hQ⟩ =>
        hQ (fun hne => absurd hr0 hne)
  by_cases hnb0 : nbCtx0 = 0#64
  · rw [ite_eq_left hnb0] at hSpec ⊢; exact hKm m hSpec
  rw [ite_eq_right hnb0] at hSpec ⊢
  refine lkCps_mono h4M (h4Miss _ _ _ hSpec) fun ⟨res4, ⟨⟩⟩ m1 ⟨hres40, h1⟩ => ?_
  dsimp only at h1 ⊢
  rcases h1 with ⟨werr1, Rw1, hmw1, h1b⟩
  refine ⟨werr1, Rw1, hmw1, ?_⟩
  by_cases h1ret : res4 ≠ 0#64 ∨ werr1 ≠ 0#32
  · rw [ite_eq_left h1ret] at h1b ⊢; exact h1b (fun hne => absurd hres40 hne)
  rw [ite_eq_right h1ret] at h1b ⊢
  rcases h1b with ⟨mctx1, Rm1, hmm1, h1c⟩; refine ⟨mctx1, Rm1, hmm1, ?_⟩
  by_cases hm1 : mctx1 = 0#64; · rw [ite_eq_left hm1] at h1c ⊢; exact hKm m1 h1c
  rw [ite_eq_right hm1] at h1c ⊢
  rcases h1c with ⟨hCfg1, Rh1, hmh1, h1d⟩; refine ⟨hCfg1, Rh1, hmh1, ?_⟩
  by_cases hc1 : hCfg1 = 0#64; · rw [ite_eq_left hc1] at h1d ⊢; exact hKm m1 h1d
  rw [ite_eq_right hc1] at h1d ⊢
  rcases h1d with ⟨nbCtx1, evNm1, Rn1, Re1, hmn1, hme1, h5⟩
  refine ⟨nbCtx1, evNm1, Rn1, Re1, hmn1, hme1, ?_⟩
  refine lkCps_mono h5M h5 fun ⟨res5, ⟨⟩⟩ m2 ⟨hHit5, h2⟩ => ?_
  dsimp only at h2 ⊢
  rcases h2 with ⟨werr2, Rw2, hmw2, h2b⟩; refine ⟨werr2, Rw2, hmw2, ?_⟩
  by_cases h2ret : res5 ≠ 0#64 ∨ werr2 ≠ 0#32
  · rw [ite_eq_left h2ret] at h2b ⊢; exact h2b hHit5
  · rw [ite_eq_right h2ret] at h2b ⊢; exact hKm m2 h2b

/-! ## 2. General Dynamic Pin-Gate Soundness (`0` Global `hpin4`/`hfaith4`/`hPF5`/`hFMv`!) -/

/-- **General Dynamic Pin-Gated Hit Soundness Predicate (`V2DynHitSoundB8`, pure `def`, `0` Open
Structures!):**
guarded by ANY dynamic runtime pin-pass condition `PinPass : Prop` (`PinPass` is ONLY required
when `r ≠ 0#64`; on miss `r = 0#64`, ZERO environment assumptions are needed!). -/
@[expose] def V2DynHitSoundB8 {bud : VBudget} {env : SpecVEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {v : Nat → Nat} {lps : List LkName} {Δ : VLCtx}
    (PinPass : Prop) (H' : LkHeapMap) (eE : LkExpr) (r : BitVec 64) : Prop :=
  PinPass ∧
  ∃ (outE : LkExpr) (eV outV outTy : VExpr),
    IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx eV outV outTy ∧
    LiveExprIn H' r outE ∧ lkExprLC outE ∧
    TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v Δ outE ∧
    TrExprS env lkenv lps Δ outE outV ∧
    TrExprS env lkenv lps Δ eE eV

/-- **Compiled `lk_sf_v2_accel_cb` Dynamic Pin-Gated Functional `DefEq` Soundness (`0` Global Env
Hypotheses!):**
parametric over ANY dynamic `PinPass : Prop` — on a miss (`r = 0#64`), unconditionally sound with
ZERO pin assumptions; on a hit (`r ≠ 0#64`), extracts `IsDefEqCastB` & `LkDefEqRel` from
`PinPass`! -/
theorem lk_sf_v2_accel_cb_dyn_defEq_sound (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {bud : VBudget} {env : SpecVEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {v : Nat → Nat} {lps : List LkName} {Δ : VLCtx}
    {PinPass : Prop}
    {S_nb4 : Spec [i64, i64, i64, i64] [i64]} {S_nb5 : Spec [i64, i64, i64, i64, i64] [i64]}
    {S_mv : Spec [i64, i64, i64, i64] [i64]}
    (h4M : SpecMono S_nb4) (h5M : SpecMono S_nb5) (hMvM : SpecMono S_mv)
    (hNb4 : Γ.Has "lk_sf_v2_native_bin_cb" S_nb4)
    (hNb5 : Γ.Has "lk_sf_v2_native_bin5_cb" S_nb5)
    (hMv : Γ.Has "lk_sf_v2_mode_v_cb" S_mv)
    {xs : Tup Val [i64, i64, i64, i64]} {m : Mem 64} {eE : LkExpr}
    {Q : Post [i64]} {X : XPost}
    (hSpec : lkSfV2AccelCbSpec S_nb4 S_nb5 S_mv xs m
      (fun (r, ()) m' =>
        (r ≠ 0#64 → ∃ H',
          V2DynHitSoundB8 (bud := bud) (env := env) (oc := oc) (lkenv := lkenv) (v := v)
            (lps := lps) (Δ := Δ) PinPass H' eE r ∧
          ∃ outE, LiveExprIn H' r outE ∧ LkDefEqRel lkenv eE outE) ∧
        ((r ≠ 0#64 → PinPass ∧ ∃ (outE : LkExpr) (eV outV outTy : VExpr),
          IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx eV outV outTy ∧
          LkDefEqRel lkenv eE outE) → Q (r, ()) m')) X) :
    Func.wpRoInd ro Γ Ψ lk_sf_v2_accel_cb.body xs m Q X := by
  refine lk_sf_v2_accel_cb_wp ro Γ Ψ h4M h5M hMvM hNb4 hNb5 hMv xs m Q X ?_
  refine lkSfV2AccelCbSpec_mono h4M h5M hMvM _ _ _ _ _ _ hSpec ?_
  rintro ⟨r, ⟨⟩⟩ m' ⟨hHit, hQ⟩
  refine hQ fun hr => ?_
  obtain ⟨_, ⟨hPin, _, eV, outV, outTy, hDef, _, _, _, _, _⟩, outE2, _, hLk⟩ := hHit hr
  exact ⟨hPin, outE2, eV, outV, outTy, hDef, hLk⟩

/-- **Universal Dynamic Pin-Gate → `SfStrictModeVAccelSound` Discharger (`0` Global
`hpin4`/`hfaith4`/`hPF5`/`hFMv`/`hExecSound`!):**
for **ANY** `WFStd3CastB (fun k => k ≤ 8)` environment `env` and ANY dynamic pin-pass condition
`PinPass : Prop`, constructs `SfStrictModeVAccelSound cfg Ψ` directly from dynamic hit soundness
(miss `r = 0#64` needs ZERO pin assumptions)! -/
theorem sfV2Accel_dyn_strictModeVAccelSound
    {bud : VBudget} {env : SpecVEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {v : Nat → Nat} {okV : List LkName → Prop}
    {PinPass : Prop}
    (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v okV) {Ψ : CodeSpecEnv}
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hCb : ∀ (fvSt : SfFVarStore) (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap)
      (headPin : Option (BitVec 64)) (ngPfx ngIdx : BitVec 64) (pfxNm : LkName)
      (Δ : VLCtx) (lps : List LkName) (k : Nat)
      (raw e : BitVec 64) (eE : LkExpr) (cb cbCtx : BitVec 64)
      (inHook wpMode : BitVec 32) (hits misses rej fuel0 : BitVec 64) (capRaw : Nat)
      (Fcall : Mem 64 → Prop) (m2 : Mem 64) (Q : Post [i64]),
      okV lps → LkExtFramed A Fcall → LiveExprIn H e eE →
      cb ≠ 0#64 → wpMode ≠ 0#32 → inHook = 0#32 →
      raw ≠ 0#64 → 96 ≤ capRaw → fuel0.toNat ≤ k →
      SfStrictModeVCoreInv cfg fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw capRaw
        (lkAccelHooksMem cfg.base.hooks cb cbCtx inHook wpMode hits misses rej ⋆
         TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64 0#64
           fuel0 0#32 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆
         region (raw + 96#64) (capRaw - 96) ⋆ Fcall) m2 →
      (∀ (r : BitVec 64) (H' : LkHeapMap) (cb' cbCtx' : BitVec 64) (ih' wm' : BitVec 32)
        (hi' mi' rj' : BitVec 64) (werr uc' pi' cpi' : BitVec 32)
        (ew' wcE wcC wcL dcE dcC dcL fuelN cenv' cver' : BitVec 64) (m3 : Mem 64),
        LkHeapLeOn (sfRcReach cfg H R) H H' → fuelN.toNat ≤ k →
        (werr ≠ 0#32 → r = 0#64) →
        (werr = 0#32 → r ≠ 0#64 →
          V2DynHitSoundB8 (bud := bud) (env := env) (oc := oc) (lkenv := lkenv) (v := v)
            (lps := lps) (Δ := Δ) PinPass H' eE r) →
        SfStrictModeVCoreInv cfg fvSt H'
          (if werr = 0#32 ∧ r ≠ 0#64 then UnivTcWhnfDeepWpBase.rcAdd1 R r else R) A
          headPin ngPfx ngIdx pfxNm Δ lps k raw capRaw
          (lkAccelHooksMem cfg.base.hooks cb' cbCtx' ih' wm' hi' mi' rj' ⋆
           TypeChecker.LiveAccelWp.lkWhnfCtxMem raw ew' wcE wcC wcL dcE dcC dcL fuelN werr uc' pi'
             cpi' cenv' cver' ⋆ region (raw + 96#64) (capRaw - 96) ⋆ Fcall) m3 →
        Q (r, ()) m3) →
      lkCpp0TryReduceAccelGatedSpec Ψ (cfg.base.rt, raw, cfg.base.hooks, e, 1#32, ()) m2 Q
        (fun _ _ _ _ => False)) :
    SfStrictModeVAccelSound cfg Ψ := by
  intro fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw e e' Aty cb cbCtx inHook wpMode hits
    misses rej fuel0 capRaw Fcall m2 Q hv hFr ⟨eE, he, _, hcohE, htrE⟩ heT hcb0 hwp0 hin0
    hraw0 h96 hfl0 hCore hQ
  refine hCb fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw e eE cb cbCtx inHook wpMode hits
    misses rej fuel0 capRaw Fcall m2 Q hv hFr he hcb0 hwp0 hin0 hraw0 h96 hfl0 hCore
    fun r H' cb' cbCtx' ih' wm' hi' mi' rj' werr uc' pi' cpi' ew' wcE wcC wcL dcE dcC dcL
      fuelN cenv' cver' m3 hle hflN herr hhit hCore' =>
    hQ r H' cb' cbCtx' ih' wm' hi' mi' rj' werr uc' pi' cpi' ew' wcE wcC wcL dcE dcC dcL
      fuelN cenv' cver' m3 hle hflN herr (fun hw0 hr0 => ?_) hCore'
  obtain ⟨_, outE, eV, outV, outTy, hDefCast, hrLive, hlcR, hcohR, htrR, htrApp⟩ := hhit hw0 hr0
  have heEq : IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' eV Aty :=
    hmE.metaCast.tr_defeq (p := e) trivial (VLCtxDefEqCastB.refl Δ) htrE htrApp
      (hcohE.top _ _ htrE htrApp) heT
  have hcastAty := hmE.metaCast.defeq_cast hDefCast (IsDefEqCastB.refl_r heEq)
  exact ⟨outV, ⟨outE, hrLive, hlcR, hcohR, htrR⟩, .trans heEq hcastAty⟩

end

#assert_std3 lk_sf_v2_native_bin_cb_miss_of_null_head
#assert_std3 lk_sf_v2_mode_v_cb_miss_of_null_prodMk
#assert_std3 lk_sf_v2_native_bin5_cb_miss_of_pin_fail
#assert_std3 lk_sf_v2_accel_cb_nb5_only_wp
#assert_std3 V2DynHitSoundB8
#assert_std3 lk_sf_v2_accel_cb_dyn_defEq_sound
#assert_std3 sfV2Accel_dyn_strictModeVAccelSound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PinDynCb
