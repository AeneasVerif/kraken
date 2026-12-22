/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.Wp2
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 V2 Mode-V Callback, Unified Accelerator Callback & TC Adapter WPs
(`SingleFile/UnivV2AccelTcSafeModeVWp`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO** new
`structure`/`inductive`/`class`/`abbrev .*Hyp` declarations!) FrameCalc `Func.wpRoInd` / `Func.wp`
proofs for ALL `12` V2 callback and TC-adapter functions in `KernelV2.lean`:
- All `7` V2 Mode-V callback functions (`lkSfV2ModeVSrc_fns`):
  `lk_sf_v2_mk_cs_app3`, `lk_sf_v2_mk_expected_cs_type`, `lk_sf_v2_mode_v_check_proof` (with
  hardcoded `(64, 128)` Pass-1 budgets!), `lk_sf_v2_mode_v_run_jit`, `lk_sf_v2_mode_v_exec`,
  `lk_sf_v2_mode_v_cb_gates`, `lk_sf_v2_mode_v_cb`.
- Unified V2 accelerator callback: `lk_sf_v2_accel_cb` (4-arg NativeBin → 5-arg NativeBin →
  Mode-V fallback).
- All `4` V2 `LkAddDeclTcOps` TC adapters (`lkSfV2AdCbSrc_fns`):
  `lk_sf_v2_ad_check`, `lk_sf_v2_ad_ensure_sort`, `lk_sf_v2_ad_is_prop`, `lk_sf_v2_ad_is_def_eq`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeModeVWp

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open Runtime.Spec Env.AddDeclProofs
open TypeChecker.EngineWpState
  hiding lkFieldGetSpec_mono lkListHeadSpec_mono lkIncSpec_mono
open Kernel KernelV2 Wp Wp2
open scoped LeanQbe.T.FC LeanQbe.T.BvHom

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2AccelTcSafeModeVWp leaked arch imports: {arch.toList}"

/-! ## 0. Private Helpers -/

private theorem mvwp_sfPropOom_mono {wctx : BitVec 64} {err : BitVec 32} {m : Mem 64}
    {K1 K2 : Mem 64 → Prop} (h : sfPropOomToWctx wctx err m K1)
    (hi : ∀ m', K1 m' → K2 m') : sfPropOomToWctx wctx err m K2 := by
  dsimp only [sfPropOomToWctx] at h ⊢
  by_cases ho : err = 15#32
  · rw [ite_eq_left ho] at h ⊢; rcases h with ⟨old, R, hm, hk⟩
    exact ⟨old, R, hm, fun m' hm' => hi m' (hk m' hm')⟩
  · rw [ite_eq_right ho] at h ⊢; exact hi m h

private theorem mvwp_cell64_inj {p v1 v2 : BitVec 64} {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (cell64 p v1 ⋆ R1) m) (h2 : (cell64 p v2 ⋆ R2) m) : v1 = v2 :=
  Option.some.inj ((loadVal_cell64 h1).symm.trans (loadVal_cell64 h2))

public section

/-! ## 1. V2 Mode-V Callback WPs (`lkSfV2ModeVSrc_fns`, `7` Functions) -/

theorem lk_sf_v2_mk_cs_app3_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_inc : Spec [i64] []} {S_dec : Spec [i64, i64] [i32]}
    {S_mkLit : Spec [i64, i64] [i64]} {S_nat : Spec [i64, i64] [i64]}
    {S_app : Spec [i64, i64, i64] [i64]}
    (hInM : SpecMono S_inc) (hDeM : SpecMono S_dec) (hMlM : SpecMono S_mkLit)
    (hNaM : SpecMono S_nat) (hApM : SpecMono S_app)
    (hInc : Γ.Has "lk_inc" S_inc) (hDec : Γ.Has "lk_dec" S_dec)
    (hMl : Γ.Has "lk_cpp0_mk_nat_lit_expr" S_mkLit) (hNat : Γ.Has "lk_nat_from_u64" S_nat)
    (hAp : Γ.Has "lk_expr_mk_app" S_app) :
    ∀ xs m Q X, lkSfMkCsApp3Spec S_inc S_dec S_mkLit S_nat S_app xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_mk_cs_app3.body xs m Q X :=
  lk_sf_mk_cs_app3_wp ro Γ Ψ hInM hDeM hMlM hNaM hApM hInc hDec hMl hNat hAp

theorem lk_sf_v2_mk_expected_cs_type_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_app3 : Spec [i64, i64, i64] [i64]} {S_dec : Spec [i64, i64] [i32]}
    {S_nat : Spec [i64, i64] [i64]} {S_mkLit : Spec [i64, i64] [i64]}
    {S_app : Spec [i64, i64, i64] [i64]}
    (hA3M : SpecMono S_app3) (hDeM : SpecMono S_dec) (hNaM : SpecMono S_nat)
    (hMlM : SpecMono S_mkLit) (hApM : SpecMono S_app)
    (hApp3 : Γ.Has "lk_sf_v2_mk_cs_app3" S_app3) (hDec : Γ.Has "lk_dec" S_dec)
    (hNat : Γ.Has "lk_nat_from_u64" S_nat) (hMl : Γ.Has "lk_cpp0_mk_nat_lit_expr" S_mkLit)
    (hAp : Γ.Has "lk_expr_mk_app" S_app) :
    ∀ xs m Q X, lkSfMkExpectedCsTypeSpec S_app3 S_dec S_nat S_mkLit S_app xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_mk_expected_cs_type.body xs m Q X := by
  dsimp [lk_sf_v2_mk_expected_cs_type]
  rintro ⟨rt, cbCtx, trBuf, ⟨⟩⟩ m Q X ⟨k, csW, cs, R0, hm0, hbr⟩
  unfold Func.wpRoInd lk_sf_v2_mk_expected_cs_type_body; dsimp only at hbr
  by_cases hk2 : k = 2#32
  · subst hk2; simp only [↓reduceIte, show (2#32 : BitVec 32) ≠ 3#32 by decide] at hbr
    by_cases hh0 : csW = 0#64
    · rw [ite_eq_left hh0] at hbr; subst hh0; sym => fsteps
    rw [ite_eq_right hh0] at hbr; sym => fsteps; ftactic =>
    refine wpRoInd_call_m hApp3 hA3M hbr fun ⟨a3, ⟨⟩⟩ m1 h1 => ?_
    clear hm0; dsimp only at h1 ⊢
    by_cases ha3 : a3 = 0#64; · rw [ite_eq_left ha3] at h1; subst ha3; sym => fsteps
    rw [ite_eq_right ha3] at h1
    rcases h1 with ⟨fl, Rf, hmf, h1⟩; sym => fsteps; ftactic =>
    refine wpRoInd_call_m hNat hNaM h1 fun ⟨fNat, ⟨⟩⟩ m2 h2 => ?_
    clear hmf; dsimp only at h2 ⊢
    by_cases hfn : fNat = 0#64
    · rw [ite_eq_left hfn] at h2; subst hfn; sym => fsteps; ftactic =>
        exact wpRoInd_call_m hDec hDeM h2 fun _ _ hq => by sym => fsteps
    rw [ite_eq_right hfn] at h2; sym => fsteps; ftactic =>
    refine wpRoInd_call_m hMl hMlM h2 fun ⟨eFl, ⟨⟩⟩ m3 h3 => ?_; dsimp only at h3 ⊢
    by_cases hef : eFl = 0#64
    · rw [ite_eq_left hef] at h3; subst hef; sym => fsteps; ftactic =>
        exact wpRoInd_call_m hDec hDeM h3 fun _ _ hq => by sym => fsteps
    rw [ite_eq_right hef] at h3; sym => fsteps; ftactic =>
    refine wpRoInd_call_m hAp hApM h3 fun ⟨a4, ⟨⟩⟩ m4 h4 => ?_
    sym => fsteps; ftactic =>
      exact wpRoInd_call_m hDec hDeM h4 fun _ _ hq => by sym => fsteps
  · rw [ite_eq_right hk2] at hbr
    by_cases hh0 : cs = 0#64
    · rw [ite_eq_left hh0] at hbr; subst hh0; sym => fsteps
    rw [ite_eq_right hh0] at hbr; sym => fsteps; ftactic =>
    refine wpRoInd_call_m hApp3 hA3M hbr fun ⟨a3, ⟨⟩⟩ m1 h1 => ?_
    clear hm0; dsimp only at h1 ⊢
    by_cases ha3 : a3 = 0#64; · rw [ite_eq_left ha3] at h1; subst ha3; sym => fsteps
    rw [ite_eq_right ha3] at h1
    by_cases hk3 : k = 3#32
    · subst hk3; simp only [↓reduceIte] at h1; sym => fsteps
    rw [ite_eq_right hk3] at h1; rcases h1 with ⟨fl, Rf, hmf, h1⟩
    sym => fsteps; ftactic =>
    refine wpRoInd_call_m hNat hNaM h1 fun ⟨fNat, ⟨⟩⟩ m2 h2 => ?_
    clear hmf; dsimp only at h2 ⊢
    by_cases hfn : fNat = 0#64
    · rw [ite_eq_left hfn] at h2; subst hfn; sym => fsteps; ftactic =>
        exact wpRoInd_call_m hDec hDeM h2 fun _ _ hq => by sym => fsteps
    rw [ite_eq_right hfn] at h2; sym => fsteps; ftactic =>
    refine wpRoInd_call_m hMl hMlM h2 fun ⟨eFl, ⟨⟩⟩ m3 h3 => ?_; dsimp only at h3 ⊢
    by_cases hef : eFl = 0#64
    · rw [ite_eq_left hef] at h3; subst hef; sym => fsteps; ftactic =>
        exact wpRoInd_call_m hDec hDeM h3 fun _ _ hq => by sym => fsteps
    rw [ite_eq_right hef] at h3; sym => fsteps; ftactic =>
    refine wpRoInd_call_m hAp hApM h3 fun ⟨a4, ⟨⟩⟩ m4 h4 => ?_
    sym => fsteps; ftactic =>
      exact wpRoInd_call_m hDec hDeM h4 fun _ _ hq => by sym => fsteps

/-- Exact CPS contract for `lk_sf_v2_mode_v_check_proof(rt, wctx, mctx)` with explicit hardcoded
`(64#64, 128#64)` Pass-1 Plain budgets matching `KernelV2.lean`. -/
@[expose] def lkSfV2ModeVCheckProofSpec
    (S_mkExp : Spec [i64, i64, i64] [i64]) (S_fp : Spec [i64, i64, i64, i64, i64] [i32])
    (S_sync : Spec [i64, i64] [])
    (S_mal : Spec [i64, i64] [i64]) (S_free : Spec [i64, i64] [])
    (S_tcInit : Spec [i64, i64, i32, i64, i64, i64] []) (S_tcDest : Spec [i64] [])
    (S_chk : Spec [i64, i64, i64] [i64]) (S_deq : Spec [i64, i64, i64] [i32])
    (S_dec : Spec [i64, i64] [i32]) : Spec [i64, i64, i64] [i32] :=
  fun (rt, wctx, cbCtx, ()) m Q _ =>
  if rt = 0#64 ∨ wctx = 0#64 ∨ cbCtx = 0#64 then Q (0#32, ()) m else
  ∃ (env tcSt trBuf : BitVec 64) (R0 : Mem 64 → Prop),
    (cell64 wctx env ⋆ cell64 cbCtx tcSt ⋆ cell64 (cbCtx + 16#64) trBuf ⋆ R0) m ∧
    if env = 0#64 ∨ tcSt = 0#64 ∨ trBuf = 0#64 then Q (0#32, ()) m else
    ∃ (proofE : BitVec 64) (Rp : Mem 64 → Prop),
      (cell64 (trBuf + 40#64) proofE ⋆ Rp) m ∧
      if proofE = 0#64 ∨ isTaggedScalar proofE = true then Q (0#32, ()) m else
      lkCps S_mkExp (rt, cbCtx, trBuf, ()) (fun (expTy, ()) m1 =>
      if expTy = 0#64 then sfPropOomToWctx wctx 15#32 m1 fun m2 => Q (0#32, ()) m2 else
      ∃ (proofE1 : BitVec 64) (Rp1 : Mem 64 → Prop),
        (cell64 (trBuf + 40#64) proofE1 ⋆ Rp1) m1 ∧
        lkCps S_fp (rt, 0#64, env, proofE1, expTy, ()) (fun (fp, ()) m2 =>
        if fp ≠ 0#32 then lkCps S_dec (rt, expTy, ()) (fun _ m3 => Q (1#32, ()) m3) m2 else
        lkCps S_sync (tcSt, env, ()) (fun () m3 =>
        lkCps S_mal (rt, 120#64, ()) (fun (tcRaw, ()) m4 =>
        if tcRaw = 0#64 then
          sfPropOomToWctx wctx 15#32 m4 fun m5 =>
            lkCps S_dec (rt, expTy, ()) (fun _ m6 => Q (0#32, ()) m6) m5
        else lkCps S_tcInit (tcRaw, tcSt, 1#32, 64#64, 128#64, 0#64, ()) (fun () m5 =>
          ∃ (proofE5 : BitVec 64) (Rp5 : Mem 64 → Prop),
            (cell64 (trBuf + 40#64) proofE5 ⋆ Rp5) m5 ∧
            lkCps S_chk (tcRaw, proofE5, 1#64, ()) (fun (infTy, ()) m6 =>
            ∃ (chkErr : BitVec 32) (Rc6 : Mem 64 → Prop),
              (cell (t := i32) (tcRaw + 72#64) chkErr ⋆ Rc6) m6 ∧
              if infTy = 0#64 ∨ chkErr ≠ 0#32 then
                let kFail (m6b : Mem 64) : Prop :=
                  lkCps S_tcDest (tcRaw, ()) (fun () m7 =>
                  lkCps S_free (rt, tcRaw, ()) (fun () m8 =>
                    sfPropOomToWctx wctx chkErr m8 fun m9 =>
                      lkCps S_dec (rt, expTy, ()) (fun _ m10 => Q (0#32, ()) m10) m9) m7) m6b
                if infTy ≠ 0#64 then lkCps S_dec (rt, infTy, ()) (fun _ m6b => kFail m6b) m6
                else kFail m6
              else lkCps S_deq (tcRaw, infTy, expTy, ()) (fun (deq, ()) m7 =>
                ∃ (deqErr : BitVec 32) (Rd7 : Mem 64 → Prop),
                  (cell (t := i32) (tcRaw + 72#64) deqErr ⋆ Rd7) m7 ∧
                  lkCps S_dec (rt, infTy, ()) (fun _ m8 =>
                  lkCps S_tcDest (tcRaw, ()) (fun () m9 =>
                  lkCps S_free (rt, tcRaw, ()) (fun () m10 =>
                    if deq ≠ 1#32 ∨ deqErr ≠ 0#32 then
                      sfPropOomToWctx wctx deqErr m10 fun m11 =>
                        lkCps S_dec (rt, expTy, ()) (fun _ m12 => Q (0#32, ()) m12) m11
                    else lkCps S_dec (rt, expTy, ()) (fun _ m11 => Q (1#32, ()) m11) m10)
                    m9) m8) m7) m6) m5) m4) m3) m2) m1) m

theorem lkSfV2ModeVCheckProofSpec_mono
    {S_mkExp : Spec [i64, i64, i64] [i64]} {S_fp : Spec [i64, i64, i64, i64, i64] [i32]}
    {S_sync : Spec [i64, i64] []}
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_tcInit : Spec [i64, i64, i32, i64, i64, i64] []} {S_tcDest : Spec [i64] []}
    {S_chk : Spec [i64, i64, i64] [i64]} {S_deq : Spec [i64, i64, i64] [i32]}
    {S_dec : Spec [i64, i64] [i32]}
    (hMeM : SpecMono S_mkExp) (hFpM : SpecMono S_fp) (hSyM : SpecMono S_sync)
    (hMaM : SpecMono S_mal) (hFrM : SpecMono S_free) (hTiM : SpecMono S_tcInit)
    (hTdM : SpecMono S_tcDest) (hCkM : SpecMono S_chk) (hDqM : SpecMono S_deq)
    (hDeM : SpecMono S_dec) :
    SpecMono (lkSfV2ModeVCheckProofSpec S_mkExp S_fp S_sync S_mal S_free S_tcInit S_tcDest
      S_chk S_deq S_dec) := by
  rintro ⟨rt, wctx, cbCtx, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkSfV2ModeVCheckProofSpec] at h ⊢
  by_cases g0 : rt = 0#64 ∨ wctx = 0#64 ∨ cbCtx = 0#64
  · rw [ite_eq_left g0] at h ⊢; exact hi _ _ h
  rw [ite_eq_right g0] at h ⊢; rcases h with ⟨env, tcSt, trBuf, R0, hm0, h⟩
  refine ⟨env, tcSt, trBuf, R0, hm0, ?_⟩
  by_cases g1 : env = 0#64 ∨ tcSt = 0#64 ∨ trBuf = 0#64
  · rw [ite_eq_left g1] at h ⊢; exact hi _ _ h
  rw [ite_eq_right g1] at h ⊢; rcases h with ⟨proofE, Rp, hmp, h⟩; refine ⟨proofE, Rp, hmp, ?_⟩
  by_cases g2 : proofE = 0#64 ∨ isTaggedScalar proofE = true
  · rw [ite_eq_left g2] at h ⊢; exact hi _ _ h
  rw [ite_eq_right g2] at h ⊢
  refine lkCps_mono hMeM h fun ⟨expTy, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases g3 : expTy = 0#64
  · rw [ite_eq_left g3] at h1 ⊢; exact mvwp_sfPropOom_mono h1 fun _ hq => hi _ _ hq
  rw [ite_eq_right g3] at h1 ⊢; rcases h1 with ⟨proofE1, Rp1, hmp1, h1⟩
  refine ⟨proofE1, Rp1, hmp1, lkCps_mono hFpM h1 fun ⟨fp, ⟨⟩⟩ m2 h2 => ?_⟩; dsimp only at h2 ⊢
  by_cases g4 : fp ≠ 0#32
  · rw [ite_eq_left g4] at h2 ⊢; exact lkCps_mono hDeM h2 fun _ _ hq => hi _ _ hq
  rw [ite_eq_right g4] at h2 ⊢
  refine lkCps_mono hSyM h2 fun () m3 h3 => lkCps_mono hMaM h3 fun ⟨tcRaw, ⟨⟩⟩ m4 h4 => ?_
  dsimp only at h4 ⊢
  by_cases g5 : tcRaw = 0#64
  · rw [ite_eq_left g5] at h4 ⊢
    exact mvwp_sfPropOom_mono h4 fun _ h5 => lkCps_mono hDeM h5 fun _ _ hq => hi _ _ hq
  rw [ite_eq_right g5] at h4 ⊢
  refine lkCps_mono hTiM h4 fun () m5 ⟨proofE5, Rp5, hmp5, h5⟩ =>
    ⟨proofE5, Rp5, hmp5, lkCps_mono hCkM h5 fun ⟨infTy, ⟨⟩⟩ m6 ⟨chkErr, Rc6, hmc6, h6⟩ =>
      ⟨chkErr, Rc6, hmc6, ?_⟩⟩
  by_cases g6 : infTy = 0#64 ∨ chkErr ≠ 0#32
  · rw [ite_eq_left g6] at h6 ⊢
    have hkf : ∀ m6b,
        (lkCps S_tcDest (tcRaw, ()) (fun () m7 =>
          lkCps S_free (rt, tcRaw, ()) (fun () m8 =>
            sfPropOomToWctx wctx chkErr m8 fun m9 =>
              lkCps S_dec (rt, expTy, ()) (fun _ m10 => Q1 (0#32, ()) m10) m9) m7) m6b) →
        (lkCps S_tcDest (tcRaw, ()) (fun () m7 =>
          lkCps S_free (rt, tcRaw, ()) (fun () m8 =>
            sfPropOomToWctx wctx chkErr m8 fun m9 =>
              lkCps S_dec (rt, expTy, ()) (fun _ m10 => Q2 (0#32, ()) m10) m9) m7) m6b) :=
      fun _ hk => lkCps_mono hTdM hk fun () _ h7 => lkCps_mono hFrM h7 fun () _ h8 =>
        mvwp_sfPropOom_mono h8 fun _ h9 => lkCps_mono hDeM h9 fun _ _ hq => hi _ _ hq
    by_cases gi : infTy ≠ 0#64
    · rw [ite_eq_left gi] at h6 ⊢; exact lkCps_mono hDeM h6 fun _ m6b hk => hkf m6b hk
    · rw [ite_eq_right gi] at h6 ⊢; exact hkf m6 h6
  · rw [ite_eq_right g6] at h6 ⊢
    refine lkCps_mono hDqM h6 fun ⟨deq, ⟨⟩⟩ m7 ⟨deqErr, Rd7, hmd7, h7⟩ =>
      ⟨deqErr, Rd7, hmd7, lkCps_mono hDeM h7 fun _ m8 h8 =>
        lkCps_mono hTdM h8 fun () m9 h9 => lkCps_mono hFrM h9 fun () m10 h10 => ?_⟩
    by_cases gd : deq ≠ 1#32 ∨ deqErr ≠ 0#32
    · rw [ite_eq_left gd] at h10 ⊢
      exact mvwp_sfPropOom_mono h10 fun _ h11 => lkCps_mono hDeM h11 fun _ _ hq => hi _ _ hq
    · rw [ite_eq_right gd] at h10 ⊢; exact lkCps_mono hDeM h10 fun _ _ hq => hi _ _ hq

private theorem mvwp_check_proof_null_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {rt wctx cbCtx : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (g0 : rt = 0#64 ∨ wctx = 0#64 ∨ cbCtx = 0#64) (hq : Q (0#32, ()) m) :
    Func.wpRoInd ro Γ Ψ lk_sf_v2_mode_v_check_proof.body (rt, wctx, cbCtx, ()) m Q X := by
  dsimp [lk_sf_v2_mode_v_check_proof]; unfold Func.wpRoInd lk_sf_v2_mode_v_check_proof_body
  rcases g0 with rfl | rfl | rfl <;> sym => fsteps

private theorem mvwp_check_proof_env_null_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {rt wctx cbCtx env tcSt trBuf : BitVec 64} {R0 : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hrt0 : rt ≠ 0#64) (hw0 : wctx ≠ 0#64) (hc0 : cbCtx ≠ 0#64)
    (hm0 : (cell64 wctx env ⋆ cell64 cbCtx tcSt ⋆ cell64 (cbCtx + 16#64) trBuf ⋆ R0) m)
    (g1 : env = 0#64 ∨ tcSt = 0#64 ∨ trBuf = 0#64) (hq : Q (0#32, ()) m) :
    Func.wpRoInd ro Γ Ψ lk_sf_v2_mode_v_check_proof.body (rt, wctx, cbCtx, ()) m Q X := by
  dsimp [lk_sf_v2_mode_v_check_proof]; unfold Func.wpRoInd lk_sf_v2_mode_v_check_proof_body
  rcases g1 with rfl | rfl | rfl <;> sym => fsteps

private theorem mvwp_check_proof_bad_proof_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {rt wctx cbCtx env tcSt trBuf proofE : BitVec 64} {R0 Rp : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hSc : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hrt0 : rt ≠ 0#64) (hw0 : wctx ≠ 0#64) (hc0 : cbCtx ≠ 0#64)
    (he0 : env ≠ 0#64) (htc0 : tcSt ≠ 0#64) (htr0 : trBuf ≠ 0#64)
    (hm0 : (cell64 wctx env ⋆ cell64 cbCtx tcSt ⋆ cell64 (cbCtx + 16#64) trBuf ⋆ R0) m)
    (hmp : (cell64 (trBuf + 40#64) proofE ⋆ Rp) m)
    (hbad : proofE = 0#64 ∨ isTaggedScalar proofE = true) (hq : Q (0#32, ()) m) :
    Func.wpRoInd ro Γ Ψ lk_sf_v2_mode_v_check_proof.body (rt, wctx, cbCtx, ()) m Q X := by
  dsimp [lk_sf_v2_mode_v_check_proof]; unfold Func.wpRoInd lk_sf_v2_mode_v_check_proof_body
  by_cases hp0 : proofE = 0#64
  · subst hp0; sym => fsteps
  have hsc : isTaggedScalar proofE = true := hbad.resolve_left hp0
  sym => fsteps; ftactic =>
    refine ⟨fun r m' => r = (1#32, ()) ∧ m' = m, fun _ _ _ _ => False,
      hSc _ _ _ _ (by dsimp only [lkIsScalarSpec, vals, Arg.val]; rw [ite_eq_left hsc]
                      exact ⟨rfl, rfl⟩),
      ?_, fun _ _ _ _ hf => False.elim hf⟩
    rintro ⟨sv, ⟨⟩⟩ m' ⟨hsv, rfl⟩; injection hsv with hsv; subst hsv; sym => fsteps

theorem lk_sf_v2_mode_v_check_proof_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_mkExp : Spec [i64, i64, i64] [i64]} {S_fp : Spec [i64, i64, i64, i64, i64] [i32]}
    {S_sync : Spec [i64, i64] []}
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_tcInit : Spec [i64, i64, i32, i64, i64, i64] []} {S_tcDest : Spec [i64] []}
    {S_chk : Spec [i64, i64, i64] [i64]} {S_deq : Spec [i64, i64, i64] [i32]}
    {S_dec : Spec [i64, i64] [i32]}
    (hMeM : SpecMono S_mkExp) (hFpM : SpecMono S_fp) (hSyM : SpecMono S_sync)
    (hMaM : SpecMono S_mal) (hFrM : SpecMono S_free) (hTiM : SpecMono S_tcInit)
    (hTdM : SpecMono S_tcDest) (hCkM : SpecMono S_chk) (hDqM : SpecMono S_deq)
    (hDeM : SpecMono S_dec)
    (hSc : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hMkExp : Γ.Has "lk_sf_v2_mk_expected_cs_type" S_mkExp)
    (hFp : Γ.Has "lk_env_const_proof_fastpath" S_fp)
    (hSync : Γ.Has "lk_sf_v2_sync_ctx_env" S_sync)
    (hMal : Γ.Has "c0_mheap_malloc" S_mal) (hFree : Γ.Has "c0_mheap_free" S_free)
    (hTcInit : Γ.Has "lk_tc_init" S_tcInit) (hTcDest : Γ.Has "lk_tc_destroy" S_tcDest)
    (hNil : Γ.Has "lk_list_nil" lkSfListNilSpec)
    (hChk : Γ.Has "lk_tc_check" S_chk) (hDeq : Γ.Has "lk_tc_is_def_eq" S_deq)
    (hDec : Γ.Has "lk_dec" S_dec) :
    ∀ xs m Q X, lkSfV2ModeVCheckProofSpec S_mkExp S_fp S_sync S_mal S_free S_tcInit S_tcDest
        S_chk S_deq S_dec xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_mode_v_check_proof.body xs m Q X := by
  dsimp [lk_sf_v2_mode_v_check_proof]; rintro ⟨rt, wctx, cbCtx, ⟨⟩⟩ m Q X h
  dsimp only [lkSfV2ModeVCheckProofSpec] at h
  by_cases g0 : rt = 0#64 ∨ wctx = 0#64 ∨ cbCtx = 0#64
  · rw [ite_eq_left g0] at h; exact mvwp_check_proof_null_wp ro Γ Ψ g0 h
  rw [ite_eq_right g0] at h; rcases h with ⟨env, tcSt, trBuf, R0, hm0, h⟩
  have ⟨hrt0, g01⟩ := not_or.mp g0; have ⟨hw0, hc0⟩ := not_or.mp g01
  by_cases g1 : env = 0#64 ∨ tcSt = 0#64 ∨ trBuf = 0#64
  · rw [ite_eq_left g1] at h
    exact mvwp_check_proof_env_null_wp ro Γ Ψ hrt0 hw0 hc0 hm0 g1 h
  rw [ite_eq_right g1] at h; rcases h with ⟨proofE, Rp, hmp, h⟩
  have ⟨he0, g11⟩ := not_or.mp g1; have ⟨htc0, htr0⟩ := not_or.mp g11
  by_cases hbad : proofE = 0#64 ∨ isTaggedScalar proofE = true
  · rw [ite_eq_left hbad] at h
    exact mvwp_check_proof_bad_proof_wp ro Γ Ψ hSc hrt0 hw0 hc0 he0 htc0 htr0 hm0 hmp hbad h
  have ⟨hp0, hsc⟩ := not_or.mp hbad
  rw [ite_eq_right hbad] at h
  unfold Func.wpRoInd lk_sf_v2_mode_v_check_proof_body
  sym => fsteps; ftactic =>
  refine ⟨fun r m' => r = (0#32, ()) ∧ m' = m, fun _ _ _ _ => False,
    hSc _ _ _ _ (by dsimp only [lkIsScalarSpec, vals, Arg.val]; rw [ite_eq_right hsc]
                    exact ⟨rfl, rfl⟩),
    ?_, fun _ _ _ _ hf => False.elim hf⟩
  rintro ⟨sv, ⟨⟩⟩ m' ⟨hsv, rfl⟩; injection hsv with hsv; subst hsv; clear hm0 hmp hSc hbad
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hMkExp hMeM h fun ⟨expTy, ⟨⟩⟩ m1 h1 => ?_; clear h; dsimp only at h1 ⊢
  by_cases g3 : expTy = 0#64
  · rw [ite_eq_left g3] at h1; subst g3; dsimp only [sfPropOomToWctx] at h1
    simp only [↓reduceIte] at h1; rcases h1 with ⟨_, _, _, _⟩; sym => fsteps; ftactic => framecalc
  rw [ite_eq_right g3] at h1; rcases h1 with ⟨proofE1, Rp1, hmp1, h1⟩
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hFp hFpM h1 fun ⟨fp, ⟨⟩⟩ m2 h2 => ?_; clear h1 hmp1; dsimp only at h2 ⊢
  by_cases g4 : fp ≠ 0#32
  · rw [ite_eq_left g4] at h2; sym => fsteps; ftactic =>
      exact wpRoInd_call_m hDec hDeM h2 fun _ _ hq => by sym => fsteps
  rw [ite_eq_right g4] at h2; have hfp0 : fp = 0#32 := Classical.not_not.mp g4; subst hfp0
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hSync hSyM h2 fun () m3 h3 => ?_; clear h2; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hMal hMaM h3 fun ⟨tcRaw, ⟨⟩⟩ m4 h4 => ?_; clear h3; dsimp only at h4 ⊢
  by_cases g5 : tcRaw = 0#64
  · rw [ite_eq_left g5] at h4; subst g5; dsimp only [sfPropOomToWctx] at h4
    simp only [↓reduceIte] at h4; rcases h4 with ⟨_, _, _, hk5⟩
    sym => fsteps; ftactic =>
      exact wpRoInd_call_m hDec hDeM (hk5 _ (by framecalc)) fun _ _ hq => by sym => fsteps
  rw [ite_eq_right g5] at h4; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hTcInit hTiM h4 fun () m5 ⟨proofE5, Rp5, hmp5, h5⟩ => ?_; clear h4
  sym => fsteps; ftactic =>
  refine ⟨fun r m' => r = (1#64, ()) ∧ m' = m5, fun _ _ _ _ => False,
    hNil _ _ _ _ ⟨rfl, rfl⟩, ?_, fun _ _ _ _ hf => False.elim hf⟩
  rintro ⟨nilV, ⟨⟩⟩ m5b ⟨hN, rfl⟩
  injection hN with hN; subst hN; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hChk hCkM h5 fun ⟨infTy, ⟨⟩⟩ m6 ⟨chkErr, Rc6, hmc6, h6⟩ => ?_
  clear h5 hmp5; dsimp only at h6 ⊢
  by_cases g6 : infTy = 0#64 ∨ chkErr ≠ 0#32
  · rw [ite_eq_left g6] at h6
    by_cases gi : infTy = 0#64
    · subst gi; simp only [not_true_eq_false, ↓reduceIte] at h6
      sym => fsteps; ftactic =>
        refine wpRoInd_call_m hTcDest hTdM h6 fun () m7 h7 => ?_; sym => fsteps; ftactic =>
        refine wpRoInd_call_m hFree hFrM h7 fun () m8 h8 => ?_; dsimp only [sfPropOomToWctx] at h8
        by_cases ho : chkErr = 15#32
        · rw [ite_eq_left ho] at h8; subst ho; rcases h8 with ⟨_, _, _, hk9⟩
          sym => fsteps; ftactic =>
            exact wpRoInd_call_m hDec hDeM (hk9 _ (by framecalc)) fun _ _ hq => by sym => fsteps
        · rw [ite_eq_right ho] at h8; sym => fsteps; ftactic =>
            exact wpRoInd_call_m hDec hDeM h8 fun _ _ hq => by sym => fsteps
    · have hce : chkErr ≠ 0#32 := g6.resolve_left gi
      rw [ite_eq_left gi] at h6; sym => fsteps; ftactic =>
        refine wpRoInd_call_m hDec hDeM h6 fun _ m6b h6b => ?_; sym => fsteps; ftactic =>
        refine wpRoInd_call_m hTcDest hTdM h6b fun () m7 h7 => ?_; sym => fsteps; ftactic =>
        refine wpRoInd_call_m hFree hFrM h7 fun () m8 h8 => ?_; dsimp only [sfPropOomToWctx] at h8
        by_cases ho : chkErr = 15#32
        · rw [ite_eq_left ho] at h8; subst ho; rcases h8 with ⟨_, _, _, hk9⟩
          sym => fsteps; ftactic =>
            exact wpRoInd_call_m hDec hDeM (hk9 _ (by framecalc)) fun _ _ hq => by sym => fsteps
        · rw [ite_eq_right ho] at h8; sym => fsteps; ftactic =>
            exact wpRoInd_call_m hDec hDeM h8 fun _ _ hq => by sym => fsteps
  · rw [ite_eq_right g6] at h6
    have ⟨hi0, hc0'⟩ := not_or.mp g6
    have hce0 : chkErr = 0#32 := Classical.not_not.mp hc0'; subst hce0
    sym => fsteps; ftactic =>
    clear hmc6
    refine wpRoInd_call_m hDeq hDqM h6 fun ⟨deq, ⟨⟩⟩ m7 ⟨deqErr, Rd7, hmd7, h7⟩ => ?_; clear h6
    sym => fsteps; ftactic =>
    clear hmd7
    refine wpRoInd_call_m hDec hDeM h7 fun _ m8 h8 => ?_; sym => fsteps; ftactic =>
    refine wpRoInd_call_m hTcDest hTdM h8 fun () m9 h9 => ?_; sym => fsteps; ftactic =>
    refine wpRoInd_call_m hFree hFrM h9 fun () m10 h10 => ?_
    clear hTcInit hTcDest hChk hDeq hMal hFree hSync hFp hMkExp hNil
    by_cases gd : deq ≠ 1#32 ∨ deqErr ≠ 0#32
    · rw [ite_eq_left gd] at h10; dsimp only [sfPropOomToWctx] at h10
      by_cases hd1 : deq ≠ 1#32
      · by_cases ho : deqErr = 15#32
        · rw [ite_eq_left ho] at h10; subst ho; rcases h10 with ⟨_, _, _, hk11⟩
          sym => fsteps; ftactic =>
            exact wpRoInd_call_m hDec hDeM (hk11 _ (by framecalc)) fun _ _ hq => by sym => fsteps
        · rw [ite_eq_right ho] at h10; sym => fsteps; ftactic =>
            exact wpRoInd_call_m hDec hDeM h10 fun _ _ hq => by sym => fsteps
      · have hd1e : deq = 1#32 := Classical.not_not.mp hd1; subst hd1e
        have hde : deqErr ≠ 0#32 := gd.resolve_left (by decide)
        by_cases ho : deqErr = 15#32
        · rw [ite_eq_left ho] at h10; subst ho; rcases h10 with ⟨_, _, _, hk11⟩
          sym => fsteps; ftactic =>
            exact wpRoInd_call_m hDec hDeM (hk11 _ (by framecalc)) fun _ _ hq => by sym => fsteps
        · rw [ite_eq_right ho] at h10; sym => fsteps; ftactic =>
            exact wpRoInd_call_m hDec hDeM h10 fun _ _ hq => by sym => fsteps
    · rw [ite_eq_right gd] at h10
      have hd1e : deq = 1#32 := Classical.not_not.mp (fun h => gd (Or.inl h)); subst hd1e
      have hde0 : deqErr = 0#32 := Classical.not_not.mp (fun h => gd (Or.inr h)); subst hde0
      sym => fsteps; ftactic =>
        exact wpRoInd_call_m hDec hDeM h10 fun _ _ hq => by sym => fsteps

theorem lk_sf_v2_mode_v_run_jit_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_dec : Spec [i64, i64] [i32]}
    {S_mkRes : Spec [i64, i64, i64, i64, i64] [i64]}
    {S_mkProd : Spec [i64, i64, i64, i64] [i64]}
    (hDeM : SpecMono S_dec) (hMrM : SpecMono S_mkRes) (hMpM : SpecMono S_mkProd)
    (hDec : Γ.Has "lk_dec" S_dec)
    (hMkRes : Γ.Has "lk_cpp0_mk_res_ok_pair_expr" S_mkRes)
    (hMkProd : Γ.Has "lk_cpp0_mk_prod_nat_nat_expr" S_mkProd) :
    ∀ xs m Q X, lkSfModeVRunJitSpec Ψ S_dec S_mkRes S_mkProd xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_mode_v_run_jit.body xs m Q X :=
  lk_sf_mode_v_run_jit_wp ro Γ Ψ hDeM hMrM hMpM hDec hMkRes hMkProd

theorem lk_sf_v2_mode_v_exec_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_chkPrf : Spec [i64, i64, i64] [i32]} {S_runJit : Spec [i64, i64, i64, i32] [i64]}
    (hCpM : SpecMono S_chkPrf) (hRjM : SpecMono S_runJit)
    (hChkPrf : Γ.Has "lk_sf_v2_mode_v_check_proof" S_chkPrf)
    (hRunJit : Γ.Has "lk_sf_v2_mode_v_run_jit" S_runJit) :
    ∀ xs m Q X, lkSfModeVExecSpec S_chkPrf S_runJit xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_mode_v_exec.body xs m Q X := by
  dsimp [lk_sf_v2_mode_v_exec]; rintro ⟨rt, wctx, cbCtx, kind, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lk_sf_v2_mode_v_exec_body; dsimp only [lkSfModeVExecSpec] at h
  refine wpRoInd_call_m hChkPrf hCpM h fun ⟨ok, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases hok : ok = 0#32
  · rw [ite_eq_left hok] at h1; subst hok; sym => fsteps
  · rw [ite_eq_right hok] at h1; sym => fsteps; ftactic =>
      exact wpRoInd_call_m hRunJit hRjM h1 fun _ _ hq => hq

theorem lk_sf_v2_mode_v_cb_gates_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_std3 : Spec [i64, i64, i64] [i32]} {S_pin : Spec [i64, i64, i64, i64] [i32]}
    {S_exec : Spec [i64, i64, i64, i32] [i64]}
    (hStM : SpecMono S_std3) (hPnM : SpecMono S_pin) (hExM : SpecMono S_exec)
    (hStd3 : Γ.Has "lk_sf_check_expr_std3" S_std3)
    (hPin : Γ.Has "lk_sf_verify_env_pinned" S_pin)
    (hExec : Γ.Has "lk_sf_v2_mode_v_exec" S_exec) :
    ∀ xs m Q X, lkSfModeVCbGatesSpec S_std3 S_pin S_exec xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_mode_v_cb_gates.body xs m Q X := by
  dsimp [lk_sf_v2_mode_v_cb_gates]
  rintro ⟨rt, wctx, cbCtx, kind, ⟨⟩⟩ m Q X ⟨env, hCfg, trBuf, proofE, R0, hm0, hStd⟩
  unfold Func.wpRoInd lk_sf_v2_mode_v_cb_gates_body
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hStd3 hStM hStd fun ⟨stdOk, ⟨⟩⟩ m1 h1 => ?_; clear hm0; dsimp only at h1 ⊢
  by_cases hs : stdOk = 0#32; · rw [ite_eq_left hs] at h1; subst hs; sym => fsteps
  rw [ite_eq_right hs] at h1; rcases h1 with ⟨pinsPtr, numPins, R1, hm1, hPinCall⟩
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hPin hPnM hPinCall fun ⟨pinOk, ⟨⟩⟩ m2 h2 => ?_; clear hm1;
  dsimp only at h2 ⊢
  by_cases hp : pinOk = 0#32; · rw [ite_eq_left hp] at h2; subst hp; sym => fsteps
  rw [ite_eq_right hp] at h2; sym => fsteps; ftactic =>
  exact wpRoInd_call_m hExec hExM h2 fun _ _ hq => hq

private theorem mvwp_cb_null_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {rt wctx e cbCtx : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (h0 : rt = 0#64 ∨ wctx = 0#64 ∨ cbCtx = 0#64 ∨ e = 0#64) (hq : Q (0#64, ()) m) :
    Func.wpRoInd ro Γ Ψ lk_sf_v2_mode_v_cb.body (rt, wctx, e, cbCtx, ()) m Q X := by
  dsimp [lk_sf_v2_mode_v_cb]; unfold Func.wpRoInd lk_sf_v2_mode_v_cb_body
  rcases h0 with rfl | rfl | rfl | rfl <;> sym => fsteps

private theorem mvwp_cb_mctx_null_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {rt wctx e cbCtx env tcSt hCfg trBuf resOk prodMk csW cs jitFn o1 o2 mrd fl rsv : BitVec 64}
    {R0 Rm : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hrt0 : rt ≠ 0#64) (hw0 : wctx ≠ 0#64) (hc0 : cbCtx ≠ 0#64) (he0 : e ≠ 0#64)
    (hez : env ≠ 0#64) (hm0 : (cell64 wctx env ⋆ cell64 (env + 48#64) 0#64 ⋆ R0) m)
    (hmM : (lkSfModeVCtxMem cbCtx tcSt hCfg trBuf resOk prodMk csW cs jitFn
      o1 o2 mrd fl rsv ⋆ Rm) m)
    (hmBad : tcSt = 0#64 ∨ hCfg = 0#64 ∨ trBuf = 0#64 ∨ jitFn = 0#64 ∨ prodMk = 0#64)
    (hq : Q (0#64, ()) m) :
    Func.wpRoInd ro Γ Ψ lk_sf_v2_mode_v_cb.body (rt, wctx, e, cbCtx, ()) m Q X := by
  dsimp [lk_sf_v2_mode_v_cb]; unfold Func.wpRoInd lk_sf_v2_mode_v_cb_body
  unfold lkSfModeVCtxMem at hmM
  by_cases h1 : tcSt = 0#64; · subst h1; sym => fsteps
  by_cases h2 : hCfg = 0#64; · subst h2; sym => fsteps
  by_cases h3 : trBuf = 0#64; · subst h3; sym => fsteps
  by_cases h4 : jitFn = 0#64; · subst h4; sym => fsteps
  have h5 : prodMk = 0#64 :=
    (((hmBad.resolve_left h1).resolve_left h2).resolve_left h3).resolve_left h4
  subst h5; sym => fsteps

theorem lk_sf_v2_mode_v_cb_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_recog : Spec [i64, i64, i64, i64] [i32]}
    {S_gates : Spec [i64, i64, i64, i32] [i64]}
    (hRcM : SpecMono S_recog) (hGtM : SpecMono S_gates)
    (hRecog : Γ.Has "lk_ro_recognize_wp_trigger" S_recog)
    (hGates : Γ.Has "lk_sf_v2_mode_v_cb_gates" S_gates) :
    ∀ xs m Q X, lkSfModeVCbSpec S_recog S_gates xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_mode_v_cb.body xs m Q X := by
  dsimp [lk_sf_v2_mode_v_cb]; rintro ⟨rt, wctx, e, cbCtx, ⟨⟩⟩ m Q X h
  dsimp only [lkSfModeVCbSpec] at h
  by_cases h0 : rt = 0#64 ∨ wctx = 0#64 ∨ cbCtx = 0#64 ∨ e = 0#64
  · rw [ite_eq_left h0] at h; exact mvwp_cb_null_wp ro Γ Ψ h0 h
  rw [ite_eq_right h0] at h; rcases h with ⟨env, upEnv, R0, hm0, hbr⟩
  have ⟨hrt0, h01⟩ := not_or.mp h0; have ⟨hw0, h02⟩ := not_or.mp h01
  have ⟨hc0, he0⟩ := not_or.mp h02
  by_cases hez : env = 0#64
  · subst hez; rw [ite_eq_left (Or.inl rfl)] at hbr; simp only [↓reduceIte, sep_emp] at hm0
    unfold Func.wpRoInd lk_sf_v2_mode_v_cb_body; sym => fsteps
  simp only [hez, ↓reduceIte] at hm0
  by_cases hup : upEnv ≠ 0#64
  · rw [ite_eq_left (Or.inr hup)] at hbr
    unfold Func.wpRoInd lk_sf_v2_mode_v_cb_body; sym => fsteps
  have hup0 : upEnv = 0#64 := Classical.not_not.mp hup; subst hup0
  rw [ite_eq_right (by rintro (h | h); exact hez h; exact h rfl)] at hbr
  rcases hbr with ⟨tcSt, hCfg, trBuf, resOk, prodMk, csW, cs, jitFn, o1, o2, mrd, fl, rsv,
    Rm, hmM, hbr2⟩
  by_cases hmBad : tcSt = 0#64 ∨ hCfg = 0#64 ∨ trBuf = 0#64 ∨ jitFn = 0#64 ∨ prodMk = 0#64
  · rw [ite_eq_left hmBad] at hbr2
    exact mvwp_cb_mctx_null_wp ro Γ Ψ hrt0 hw0 hc0 he0 hez hm0 hmM hmBad hbr2
  unfold Func.wpRoInd lk_sf_v2_mode_v_cb_body; unfold lkSfModeVCtxMem at hmM
  rw [ite_eq_right hmBad] at hbr2; rcases hbr2 with ⟨rslNm, evNm, Rh, hmh, hRec⟩
  have h1 : tcSt ≠ 0#64 := fun x => hmBad (Or.inl x)
  have h2 : hCfg ≠ 0#64 := fun x => hmBad (Or.inr (Or.inl x))
  have h3 : trBuf ≠ 0#64 := fun x => hmBad (Or.inr (Or.inr (Or.inl x)))
  have h4 : jitFn ≠ 0#64 := fun x => hmBad (Or.inr (Or.inr (Or.inr (Or.inl x))))
  have h5 : prodMk ≠ 0#64 := fun x => hmBad (Or.inr (Or.inr (Or.inr (Or.inr x))))
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hRecog hRcM hRec fun ⟨rc, ⟨⟩⟩ m1 h1r => ?_; clear hm0 hmM hmh
  dsimp only at h1r ⊢
  by_cases hrc : rc ≠ 0#32; · rw [ite_eq_left hrc] at h1r; sym => fsteps
  have hrc0 : rc = 0#32 := Classical.not_not.mp hrc; subst hrc0
  rw [ite_eq_right (fun h => h rfl)] at h1r; rcases h1r with ⟨kind, Rt1, hmt1, h2r⟩
  by_cases hkd : kind ≠ 2#32 ∧ kind ≠ 3#32
  · rw [ite_eq_left hkd] at h2r; have hk2 := hkd.1; have hk3 := hkd.2; sym => fsteps
  rw [ite_eq_right hkd] at h2r; rcases h2r with ⟨resOk1, Rr1, hmr1, h2r⟩
  by_cases hk2 : kind = 2#32
  · subst hk2; simp only [↓reduceIte, true_and] at hmr1 h2r
    by_cases hr0 : resOk1 = 0#64
    · rw [ite_eq_left hr0] at h2r; subst hr0; sym => fsteps
    · rw [ite_eq_right hr0] at h2r; sym => fsteps; ftactic =>
      clear hmt1 hmr1
      exact wpRoInd_call_m hGates hGtM h2r fun _ _ hq => hq
  · have hk3 : kind = 3#32 := Classical.byContradiction fun hne => hkd ⟨hk2, hne⟩
    subst hk3
    simp only [show (3#32 : BitVec 32) ≠ 2#32 by decide, false_and, ↓reduceIte] at hmr1 h2r
    sym => fsteps; ftactic =>
    clear hmt1 hmr1
    exact wpRoInd_call_m hGates hGtM h2r fun _ _ hq => hq

/-! ## 2. Unified V2 Accelerator Callback (`lk_sf_v2_accel_cb`) -/

/-- Exact CPS contract for `lk_sf_v2_accel_cb(rt, wctx, e, cb_ctx)`. -/
@[expose] def lkSfV2AccelCbSpec
    (S_nb4 : Spec [i64, i64, i64, i64] [i64])
    (S_nb5 : Spec [i64, i64, i64, i64, i64] [i64])
    (S_mv : Spec [i64, i64, i64, i64] [i64]) :
    Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, wctx, e, actx, ()) m Q _ =>
  if rt = 0#64 ∨ wctx = 0#64 ∨ actx = 0#64 ∨ e = 0#64 then Q (0#64, ()) m else
  let kModeV (mK : Mem 64) : Prop :=
    ∃ (mctxK : BitVec 64) (RmK : Mem 64 → Prop),
      (cell64 actx mctxK ⋆ RmK) mK ∧
      if mctxK = 0#64 then Q (0#64, ()) mK else lkCps S_mv (rt, wctx, e, mctxK, ()) Q mK
  ∃ (nbCtx : BitVec 64) (R0 : Mem 64 → Prop),
    (cell64 (actx + 8#64) nbCtx ⋆ R0) m ∧
    if nbCtx = 0#64 then kModeV m else
    lkCps S_nb4 (rt, wctx, e, nbCtx, ()) (fun (res4, ()) m1 =>
    ∃ (werr1 : BitVec 32) (Rw1 : Mem 64 → Prop),
      (cell (t := i32) (wctx + 64#64) werr1 ⋆ Rw1) m1 ∧
      if res4 ≠ 0#64 ∨ werr1 ≠ 0#32 then Q (res4, ()) m1 else
      ∃ (mctx1 : BitVec 64) (Rm1 : Mem 64 → Prop),
        (cell64 actx mctx1 ⋆ Rm1) m1 ∧
        if mctx1 = 0#64 then kModeV m1 else
        ∃ (hCfg1 : BitVec 64) (Rh1 : Mem 64 → Prop),
          (cell64 (mctx1 + 8#64) hCfg1 ⋆ Rh1) m1 ∧
          if hCfg1 = 0#64 then kModeV m1 else
          ∃ (nbCtx1 evNm1 : BitVec 64) (Re1 : Mem 64 → Prop),
            (cell64 (actx + 8#64) nbCtx1 ⋆ cell64 (hCfg1 + 8#64) evNm1 ⋆ Re1) m1 ∧
            lkCps S_nb5 (rt, wctx, e, nbCtx1, evNm1, ()) (fun (res5, ()) m2 =>
            ∃ (werr2 : BitVec 32) (Rw2 : Mem 64 → Prop),
              (cell (t := i32) (wctx + 64#64) werr2 ⋆ Rw2) m2 ∧
              if res5 ≠ 0#64 ∨ werr2 ≠ 0#32 then Q (res5, ()) m2 else kModeV m2) m1) m

theorem lkSfV2AccelCbSpec_mono
    {S_nb4 : Spec [i64, i64, i64, i64] [i64]}
    {S_nb5 : Spec [i64, i64, i64, i64, i64] [i64]}
    {S_mv : Spec [i64, i64, i64, i64] [i64]}
    (hN4M : SpecMono S_nb4) (hN5M : SpecMono S_nb5) (hMvM : SpecMono S_mv) :
    SpecMono (lkSfV2AccelCbSpec S_nb4 S_nb5 S_mv) := by
  rintro ⟨rt, wctx, e, actx, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkSfV2AccelCbSpec] at h ⊢
  by_cases g0 : rt = 0#64 ∨ wctx = 0#64 ∨ actx = 0#64 ∨ e = 0#64
  · rw [ite_eq_left g0] at h ⊢; exact hi _ _ h
  rw [ite_eq_right g0] at h ⊢; rcases h with ⟨nbCtx, R0, hm0, h⟩
  have hKm : ∀ mK,
      (∃ (mctxK : BitVec 64) (RmK : Mem 64 → Prop),
        (cell64 actx mctxK ⋆ RmK) mK ∧
        if mctxK = 0#64 then Q1 (0#64, ()) mK else lkCps S_mv (rt, wctx, e, mctxK, ()) Q1 mK) →
      (∃ (mctxK : BitVec 64) (RmK : Mem 64 → Prop),
        (cell64 actx mctxK ⋆ RmK) mK ∧
        if mctxK = 0#64 then Q2 (0#64, ()) mK else lkCps S_mv (rt, wctx, e, mctxK, ()) Q2 mK) :=
    fun _ ⟨mctxK, RmK, hmK, hk⟩ => ⟨mctxK, RmK, hmK, by
      by_cases hm0 : mctxK = 0#64
      · rw [ite_eq_left hm0] at hk ⊢; exact hi _ _ hk
      · rw [ite_eq_right hm0] at hk ⊢; exact lkCps_mono hMvM hk hi⟩
  refine ⟨nbCtx, R0, hm0, ?_⟩
  by_cases hn0 : nbCtx = 0#64; · rw [ite_eq_left hn0] at h ⊢; exact hKm m h
  rw [ite_eq_right hn0] at h ⊢
  refine lkCps_mono hN4M h fun ⟨res4, ⟨⟩⟩ m1 ⟨werr1, Rw1, hmw1, h1⟩ => ⟨werr1, Rw1, hmw1, ?_⟩
  by_cases g1 : res4 ≠ 0#64 ∨ werr1 ≠ 0#32; · rw [ite_eq_left g1] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right g1] at h1 ⊢; rcases h1 with ⟨mctx1, Rm1, hmm1, h1⟩
  refine ⟨mctx1, Rm1, hmm1, ?_⟩
  by_cases g2 : mctx1 = 0#64; · rw [ite_eq_left g2] at h1 ⊢; exact hKm m1 h1
  rw [ite_eq_right g2] at h1 ⊢; rcases h1 with ⟨hCfg1, Rh1, hmh1, h1⟩
  refine ⟨hCfg1, Rh1, hmh1, ?_⟩
  by_cases g3 : hCfg1 = 0#64; · rw [ite_eq_left g3] at h1 ⊢; exact hKm m1 h1
  rw [ite_eq_right g3] at h1 ⊢; rcases h1 with ⟨nbCtx1, evNm1, Re1, hme1, h1⟩
  refine ⟨nbCtx1, evNm1, Re1, hme1,
    lkCps_mono hN5M h1 fun ⟨res5, ⟨⟩⟩ m2 ⟨werr2, Rw2, hmw2, h2⟩ => ⟨werr2, Rw2, hmw2, ?_⟩⟩
  by_cases g4 : res5 ≠ 0#64 ∨ werr2 ≠ 0#32; · rw [ite_eq_left g4] at h2 ⊢; exact hi _ _ h2
  rw [ite_eq_right g4] at h2 ⊢; exact hKm m2 h2

theorem lk_sf_v2_accel_cb_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_nb4 : Spec [i64, i64, i64, i64] [i64]}
    {S_nb5 : Spec [i64, i64, i64, i64, i64] [i64]}
    {S_mv : Spec [i64, i64, i64, i64] [i64]}
    (hN4M : SpecMono S_nb4) (hN5M : SpecMono S_nb5) (hMvM : SpecMono S_mv)
    (hNb4 : Γ.Has "lk_sf_v2_native_bin_cb" S_nb4)
    (hNb5 : Γ.Has "lk_sf_v2_native_bin5_cb" S_nb5)
    (hMv : Γ.Has "lk_sf_v2_mode_v_cb" S_mv) :
    ∀ xs m Q X, lkSfV2AccelCbSpec S_nb4 S_nb5 S_mv xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_accel_cb.body xs m Q X := by
  dsimp [lk_sf_v2_accel_cb]; rintro ⟨rt, wctx, e, actx, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lk_sf_v2_accel_cb_body; dsimp only [lkSfV2AccelCbSpec] at h
  by_cases g0 : rt = 0#64 ∨ wctx = 0#64 ∨ actx = 0#64 ∨ e = 0#64
  · rw [ite_eq_left g0] at h; rcases g0 with rfl | rfl | rfl | rfl <;> sym => fsteps
  rw [ite_eq_right g0] at h; rcases h with ⟨nbCtx, R0, hm0, h⟩
  have ⟨hrt0, g01⟩ := not_or.mp g0; have ⟨hw0, g02⟩ := not_or.mp g01
  have ⟨ha0, he0⟩ := not_or.mp g02
  by_cases hn0 : nbCtx = 0#64
  · rw [ite_eq_left hn0] at h; subst hn0; rcases h with ⟨mctxK, RmK, hmK, hk⟩
    by_cases hm0k : mctxK = 0#64
    · rw [ite_eq_left hm0k] at hk; subst hm0k; sym => fsteps
    · rw [ite_eq_right hm0k] at hk; sym => fsteps; ftactic =>
        clear hm0 hmK; exact wpRoInd_call_m hMv hMvM hk fun _ _ hq => hq
  rw [ite_eq_right hn0] at h; sym => fsteps; ftactic =>
  clear hm0
  refine wpRoInd_call_m hNb4 hN4M h fun ⟨res4, ⟨⟩⟩ m1 ⟨werr1, Rw1, hmw1, h1⟩ => ?_
  dsimp only at h1 ⊢
  by_cases hr4 : res4 ≠ 0#64
  · rw [ite_eq_left (Or.inl hr4)] at h1; sym => fsteps
  have hr40 : res4 = 0#64 := Classical.not_not.mp hr4; subst hr40
  by_cases hw1 : werr1 ≠ 0#32
  · rw [ite_eq_left (Or.inr hw1)] at h1; sym => fsteps
  have hw10 : werr1 = 0#32 := Classical.not_not.mp hw1; subst hw10
  rw [ite_eq_right (by rintro (h | h) <;> exact h rfl)] at h1
  rcases h1 with ⟨mctx1, Rm1, hmm1, h1⟩
  by_cases hm1 : mctx1 = 0#64
  · rw [ite_eq_left hm1] at h1; subst hm1; rcases h1 with ⟨mctxK, RmK, hmK, hk⟩
    have hEq : mctxK = 0#64 := mvwp_cell64_inj hmK hmm1
    subst hEq; rw [ite_eq_left rfl] at hk; clear hmK; sym => fsteps
  rw [ite_eq_right hm1] at h1; rcases h1 with ⟨hCfg1, Rh1, hmh1, h1⟩
  by_cases hh1 : hCfg1 = 0#64
  · rw [ite_eq_left hh1] at h1; subst hh1; rcases h1 with ⟨mctxK, RmK, hmK, hk⟩
    have hEq : mctxK = mctx1 := mvwp_cell64_inj hmK hmm1
    rw [hEq, ite_eq_right hm1] at hk; clear hmK; sym => fsteps; ftactic =>
      clear hmw1 hmm1 hmh1; exact wpRoInd_call_m hMv hMvM hk fun _ _ hq => hq
  rw [ite_eq_right hh1] at h1; rcases h1 with ⟨nbCtx1, evNm1, Re1, hme1, h1⟩
  sym => fsteps; ftactic =>
  clear hmw1
  refine wpRoInd_call_m hNb5 hN5M h1 fun ⟨res5, ⟨⟩⟩ m2 ⟨werr2, Rw2, hmw2, h2⟩ => ?_
  clear hmm1 hmh1 hme1; dsimp only at h2 ⊢
  by_cases hr5 : res5 ≠ 0#64
  · rw [ite_eq_left (Or.inl hr5)] at h2; sym => fsteps
  have hr50 : res5 = 0#64 := Classical.not_not.mp hr5; subst hr50
  by_cases hw2 : werr2 ≠ 0#32
  · rw [ite_eq_left (Or.inr hw2)] at h2; sym => fsteps
  have hw20 : werr2 = 0#32 := Classical.not_not.mp hw2; subst hw20
  rw [ite_eq_right (by rintro (h | h) <;> exact h rfl)] at h2
  rcases h2 with ⟨mctxK, RmK, hmK, hk⟩
  by_cases hm2k : mctxK = 0#64
  · rw [ite_eq_left hm2k] at hk; subst hm2k; sym => fsteps
  · rw [ite_eq_right hm2k] at hk; sym => fsteps; ftactic =>
      clear hmw2 hmK; exact wpRoInd_call_m hMv hMvM hk fun _ _ hq => hq

/-! ## 3. All `4` V2 `LkAddDeclTcOps` TC Adapter WPs (`lkSfV2AdCbSrc_fns`) -/

theorem lk_sf_v2_ad_check_wp (Γ : Env)
    {S_alloc : Spec [i64, i64, i64, i32] [i64]} {S_op : Spec [i64, i64, i64] [i64]}
    {S_free : Spec [i64] []}
    (hAlM : SpecMono S_alloc) (hOpM : SpecMono S_op) (hFrM : SpecMono S_free)
    (hAlloc : Γ.Has "lk_sf_v2_alloc_tc" S_alloc) (hOp : Γ.Has "lk_tc_check" S_op)
    (hMap : Γ.Has "lk_sf_v2_tc_err_to_ad_err" lkSfTcErrToAdErrSpec)
    (hFree : Γ.Has "lk_sf_v2_free_tc" S_free) :
    ∀ xs m Q X, lkSfAdExprCbSpec S_alloc S_op S_free 13#32 xs m Q X →
      Func.wp Γ lk_sf_v2_ad_check.body xs m Q X := by
  dsimp [lk_sf_v2_ad_check]; rintro ⟨ctx, env, safety, e, lps, outErr, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_v2_ad_check_body; dsimp only [lkSfAdExprCbSpec] at h
  refine wp_call_m hAlloc hAlM h fun ⟨tc, ⟨⟩⟩ m1 h1 => ?_
  by_cases htc : tc = 0#64
  · rw [ite_eq_left htc] at h1; subst htc; dsimp only [sfWriteOptU32] at h1
    by_cases hoe : outErr = 0#64
    · rw [ite_eq_left hoe] at h1; subst hoe; sym => fsteps
    · rw [ite_eq_right hoe] at h1; rcases h1 with ⟨old, R, hm1, hk⟩
      sym => fsteps; ftactic => framecalc
  · rw [ite_eq_right htc] at h1; sym => fsteps; ftactic =>
      refine wp_call_m hOp hOpM h1 fun ⟨r, ⟨⟩⟩ m2 ⟨te, R, hm2, h3⟩ => ?_
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hMap; dsimp only [vals, Arg.val, lkSfTcErrToAdErrSpec]
        let e0 := lkSfTcErrToAdErr te
        change sfWriteOptU32 outErr (if r = 0#64 ∧ e0 = 0#32 then 13#32 else e0) m2 _ at h3
        by_cases hr0 : r = 0#64
        · subst hr0
          by_cases he0 : e0 = 0#32 <;>
          · simp only [he0, and_self, and_false, ↓reduceIte, sfWriteOptU32] at h3
            by_cases hoe : outErr = 0#64
            · rw [ite_eq_left hoe] at h3; subst hoe; sym => fsteps; ftactic =>
                exact wp_call_m hFree hFrM h3 fun () _ hq => by sym => fsteps
            · rw [ite_eq_right hoe] at h3; rcases h3 with ⟨old, Ro, hmo, hk⟩
              sym => fsteps; ftactic =>
                rename_i m3 hm3
                exact wp_call_m hFree hFrM (hk m3 (by framecalc using hm3))
                  fun () _ hq => by sym => fsteps
        · simp only [hr0, false_and, ↓reduceIte, sfWriteOptU32] at h3
          by_cases hoe : outErr = 0#64
          · rw [ite_eq_left hoe] at h3; subst hoe; sym => fsteps; ftactic =>
              exact wp_call_m hFree hFrM h3 fun () _ hq => by sym => fsteps
          · rw [ite_eq_right hoe] at h3; rcases h3 with ⟨old, Ro, hmo, hk⟩
            sym => fsteps; ftactic =>
              rename_i m3 hm3
              exact wp_call_m hFree hFrM (hk m3 (by framecalc using hm3))
                fun () _ hq => by sym => fsteps

theorem lk_sf_v2_ad_ensure_sort_wp (Γ : Env)
    {S_alloc : Spec [i64, i64, i64, i32] [i64]} {S_op : Spec [i64, i64, i64] [i64]}
    {S_free : Spec [i64] []}
    (hAlM : SpecMono S_alloc) (hOpM : SpecMono S_op) (hFrM : SpecMono S_free)
    (hAlloc : Γ.Has "lk_sf_v2_alloc_tc" S_alloc) (hOp : Γ.Has "lk_tc_ensure_sort" S_op)
    (hMap : Γ.Has "lk_sf_v2_tc_err_to_ad_err" lkSfTcErrToAdErrSpec)
    (hFree : Γ.Has "lk_sf_v2_free_tc" S_free) :
    ∀ xs m Q X, lkSfAdExprCbSpec S_alloc S_op S_free 7#32 xs m Q X →
      Func.wp Γ lk_sf_v2_ad_ensure_sort.body xs m Q X := by
  dsimp [lk_sf_v2_ad_ensure_sort]; rintro ⟨ctx, env, safety, se, oe, outErr, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_v2_ad_ensure_sort_body; dsimp only [lkSfAdExprCbSpec] at h
  refine wp_call_m hAlloc hAlM h fun ⟨tc, ⟨⟩⟩ m1 h1 => ?_
  by_cases htc : tc = 0#64
  · rw [ite_eq_left htc] at h1; subst htc; dsimp only [sfWriteOptU32] at h1
    by_cases hoe : outErr = 0#64
    · rw [ite_eq_left hoe] at h1; subst hoe; sym => fsteps
    · rw [ite_eq_right hoe] at h1; rcases h1 with ⟨old, R, hm1, hk⟩
      sym => fsteps; ftactic => framecalc
  · rw [ite_eq_right htc] at h1; sym => fsteps; ftactic =>
      refine wp_call_m hOp hOpM h1 fun ⟨r, ⟨⟩⟩ m2 ⟨te, R, hm2, h3⟩ => ?_
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hMap; dsimp only [vals, Arg.val, lkSfTcErrToAdErrSpec]
        let e0 := lkSfTcErrToAdErr te
        change sfWriteOptU32 outErr (if r = 0#64 ∧ e0 = 0#32 then 7#32 else e0) m2 _ at h3
        by_cases hr0 : r = 0#64
        · subst hr0
          by_cases he0 : e0 = 0#32 <;>
          · simp only [he0, and_self, and_false, ↓reduceIte, sfWriteOptU32] at h3
            by_cases hoe : outErr = 0#64
            · rw [ite_eq_left hoe] at h3; subst hoe; sym => fsteps; ftactic =>
                exact wp_call_m hFree hFrM h3 fun () _ hq => by sym => fsteps
            · rw [ite_eq_right hoe] at h3; rcases h3 with ⟨old, Ro, hmo, hk⟩
              sym => fsteps; ftactic =>
                rename_i m3 hm3
                exact wp_call_m hFree hFrM (hk m3 (by framecalc using hm3))
                  fun () _ hq => by sym => fsteps
        · simp only [hr0, false_and, ↓reduceIte, sfWriteOptU32] at h3
          by_cases hoe : outErr = 0#64
          · rw [ite_eq_left hoe] at h3; subst hoe; sym => fsteps; ftactic =>
              exact wp_call_m hFree hFrM h3 fun () _ hq => by sym => fsteps
          · rw [ite_eq_right hoe] at h3; rcases h3 with ⟨old, Ro, hmo, hk⟩
            sym => fsteps; ftactic =>
              rename_i m3 hm3
              exact wp_call_m hFree hFrM (hk m3 (by framecalc using hm3))
                fun () _ hq => by sym => fsteps

theorem lk_sf_v2_ad_is_prop_wp (Γ : Env)
    {S_alloc : Spec [i64, i64, i64, i32] [i64]} {S_op : Spec [i64, i64] [i32]}
    {S_free : Spec [i64] []}
    (hAlM : SpecMono S_alloc) (hOpM : SpecMono S_op) (hFrM : SpecMono S_free)
    (hAlloc : Γ.Has "lk_sf_v2_alloc_tc" S_alloc) (hOp : Γ.Has "lk_tc_is_prop" S_op)
    (hMap : Γ.Has "lk_sf_v2_tc_err_to_ad_err" lkSfTcErrToAdErrSpec)
    (hFree : Γ.Has "lk_sf_v2_free_tc" S_free) :
    ∀ xs m Q X, lkSfAdIsPropSpec S_alloc S_op S_free xs m Q X →
      Func.wp Γ lk_sf_v2_ad_is_prop.body xs m Q X := by
  dsimp [lk_sf_v2_ad_is_prop]; rintro ⟨ctx, env, safety, ty, outErr, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_v2_ad_is_prop_body; dsimp only [lkSfAdIsPropSpec] at h
  refine wp_call_m hAlloc hAlM h fun ⟨tc, ⟨⟩⟩ m1 h1 => ?_
  by_cases htc : tc = 0#64
  · rw [ite_eq_left htc] at h1; subst htc; dsimp only [sfWriteOptU32] at h1
    by_cases hoe : outErr = 0#64
    · rw [ite_eq_left hoe] at h1; subst hoe; sym => fsteps
    · rw [ite_eq_right hoe] at h1; rcases h1 with ⟨old, R, hm1, hk⟩
      sym => fsteps; ftactic => framecalc
  · rw [ite_eq_right htc] at h1; sym => fsteps; ftactic =>
      refine wp_call_m hOp hOpM h1 fun ⟨r, ⟨⟩⟩ m2 h2 => ?_
      by_cases hr2 : r = 2#32
      · rw [ite_eq_left hr2] at h2; subst hr2; rcases h2 with ⟨te, R, hm2, h3⟩
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hMap; dsimp only [vals, Arg.val, lkSfTcErrToAdErrSpec]
          let e0 := lkSfTcErrToAdErr te
          change sfWriteOptU32 outErr (if e0 = 0#32 then 13#32 else e0) m2 _ at h3
          by_cases he0 : e0 = 0#32 <;>
          · simp only [he0, ↓reduceIte, sfWriteOptU32] at h3
            by_cases hoe : outErr = 0#64
            · rw [ite_eq_left hoe] at h3; subst hoe; sym => fsteps; ftactic =>
                exact wp_call_m hFree hFrM h3 fun () _ hq => by sym => fsteps
            · rw [ite_eq_right hoe] at h3; rcases h3 with ⟨old, Ro, hmo, hk⟩
              sym => fsteps; ftactic =>
                rename_i m3 hm3
                exact wp_call_m hFree hFrM (hk m3 (by framecalc using hm3))
                  fun () _ hq => by sym => fsteps
      · rw [ite_eq_right hr2] at h2; dsimp only [sfWriteOptU32] at h2
        by_cases hr1 : r = 1#32 <;>
        · simp only [hr1, ↓reduceIte] at h2
          by_cases hoe : outErr = 0#64
          · rw [ite_eq_left hoe] at h2; subst hoe; sym => fsteps; ftactic =>
              exact wp_call_m hFree hFrM h2 fun () _ hq => by sym => fsteps
          · rw [ite_eq_right hoe] at h2; rcases h2 with ⟨old, Ro, hmo, hk⟩
            sym => fsteps; ftactic =>
              rename_i m3 hm3
              exact wp_call_m hFree hFrM (hk m3 (by framecalc using hm3))
                fun () _ hq => by sym => fsteps

theorem lk_sf_v2_ad_is_def_eq_wp (Γ : Env)
    {S_alloc : Spec [i64, i64, i64, i32] [i64]} {S_op : Spec [i64, i64, i64] [i32]}
    {S_free : Spec [i64] []}
    (hAlM : SpecMono S_alloc) (hOpM : SpecMono S_op) (hFrM : SpecMono S_free)
    (hAlloc : Γ.Has "lk_sf_v2_alloc_tc" S_alloc) (hOp : Γ.Has "lk_tc_is_def_eq" S_op)
    (hMap : Γ.Has "lk_sf_v2_tc_err_to_ad_err" lkSfTcErrToAdErrSpec)
    (hFree : Γ.Has "lk_sf_v2_free_tc" S_free) :
    ∀ xs m Q X, lkSfAdIsDefEqSpec S_alloc S_op S_free xs m Q X →
      Func.wp Γ lk_sf_v2_ad_is_def_eq.body xs m Q X := by
  dsimp [lk_sf_v2_ad_is_def_eq]; rintro ⟨ctx, env, safety, t, s, outErr, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_v2_ad_is_def_eq_body; dsimp only [lkSfAdIsDefEqSpec] at h
  refine wp_call_m hAlloc hAlM h fun ⟨tc, ⟨⟩⟩ m1 h1 => ?_
  by_cases htc : tc = 0#64
  · rw [ite_eq_left htc] at h1; subst htc; dsimp only [sfWriteOptU32] at h1
    by_cases hoe : outErr = 0#64
    · rw [ite_eq_left hoe] at h1; subst hoe; sym => fsteps
    · rw [ite_eq_right hoe] at h1; rcases h1 with ⟨old, R, hm1, hk⟩
      sym => fsteps; ftactic => framecalc
  · rw [ite_eq_right htc] at h1; sym => fsteps; ftactic =>
      refine wp_call_m hOp hOpM h1 fun ⟨r, ⟨⟩⟩ m2 h2 => ?_
      by_cases hr2 : r = 2#32
      · rw [ite_eq_left hr2] at h2; subst hr2; rcases h2 with ⟨te, R, hm2, h3⟩
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hMap; dsimp only [vals, Arg.val, lkSfTcErrToAdErrSpec]
          let e0 := lkSfTcErrToAdErr te
          change sfWriteOptU32 outErr (if e0 = 0#32 then 13#32 else e0) m2 _ at h3
          by_cases he0 : e0 = 0#32 <;>
          · simp only [he0, ↓reduceIte, sfWriteOptU32] at h3
            by_cases hoe : outErr = 0#64
            · rw [ite_eq_left hoe] at h3; subst hoe; sym => fsteps; ftactic =>
                exact wp_call_m hFree hFrM h3 fun () _ hq => by sym => fsteps
            · rw [ite_eq_right hoe] at h3; rcases h3 with ⟨old, Ro, hmo, hk⟩
              sym => fsteps; ftactic =>
                rename_i m3 hm3
                exact wp_call_m hFree hFrM (hk m3 (by framecalc using hm3))
                  fun () _ hq => by sym => fsteps
      · rw [ite_eq_right hr2] at h2; dsimp only [sfWriteOptU32] at h2
        by_cases hr1 : r = 1#32 <;>
        · simp only [hr1, ↓reduceIte] at h2
          by_cases hoe : outErr = 0#64
          · rw [ite_eq_left hoe] at h2; subst hoe; sym => fsteps; ftactic =>
              exact wp_call_m hFree hFrM h2 fun () _ hq => by sym => fsteps
          · rw [ite_eq_right hoe] at h2; rcases h2 with ⟨old, Ro, hmo, hk⟩
            sym => fsteps; ftactic =>
              rename_i m3 hm3
              exact wp_call_m hFree hFrM (hk m3 (by framecalc using hm3))
                fun () _ hq => by sym => fsteps

end

/-! ## Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 lk_sf_v2_mk_cs_app3_wp
#assert_std3 lk_sf_v2_mk_expected_cs_type_wp
#assert_std3 lkSfV2ModeVCheckProofSpec
#assert_std3 lkSfV2ModeVCheckProofSpec_mono
#assert_std3 lk_sf_v2_mode_v_check_proof_wp
#assert_std3 lk_sf_v2_mode_v_run_jit_wp
#assert_std3 lk_sf_v2_mode_v_exec_wp
#assert_std3 lk_sf_v2_mode_v_cb_gates_wp
#assert_std3 lk_sf_v2_mode_v_cb_wp
#assert_std3 lkSfV2AccelCbSpec
#assert_std3 lkSfV2AccelCbSpec_mono
#assert_std3 lk_sf_v2_accel_cb_wp
#assert_std3 lk_sf_v2_ad_check_wp
#assert_std3 lk_sf_v2_ad_ensure_sort_wp
#assert_std3 lk_sf_v2_ad_is_prop_wp
#assert_std3 lk_sf_v2_ad_is_def_eq_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeModeVWp
