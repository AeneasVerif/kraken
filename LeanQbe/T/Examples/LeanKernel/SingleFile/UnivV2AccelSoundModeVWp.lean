/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelSoundBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 V2 Mode-V & Unified `lk_sf_v2_accel_cb` WPs (`SingleFile/UnivV2AccelSoundModeVWp`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`,
**ZERO new `structure`/`inductive`/`class`/`abbrev .*Hyp`**) FrameCalc verification of ALL `7/7`
V2 Mode-V functions (`lkSfV2ModeVSrc_fns`) + unified `lk_sf_v2_accel_cb` + Mode-V `CoreVm` /
`JitWpBackend` (`JitWpX64.jitWpX64Emit_realized_sound`) `DefEq` soundness!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelSoundModeVWp

open _root_.Std _root_.Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64
open LeanQbe.T.Rep LeanQbe.T.Native LeanQbe.T.Examples.LeanKernel
open Core.Spec Env.Spec Env.AddDeclProofs
open Spec Spec.Model Spec.Cert Spec.Consistency Spec.CallSafeAdequacy
open TypeChecker.Spec TypeChecker.EngineWpState TypeChecker.EngineProofs
open Accel Accel.CoreVM Accel.JitCommon Accel.JitWp
open SingleFile.Kernel SingleFile.SimpleInductV2 SingleFile.KernelV2
open SingleFile.Wp SingleFile.Wp2 SingleFile.NativeBinCb
open SingleFile.UnivV2AccelSoundBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let arch := (← Lean.getEnv).allImportedModuleNames.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2AccelSoundModeVWp leaked arch imports: {arch.toList}"

private theorem wpRoInd_callInd_m {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {f : Arg Val i64} {as bs : List Ty} {xs : Tup (Arg Val) as}
    {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64} {P : Post bs}
    (h : Ψ f.val as bs (vals xs) m P (fun _ _ _ _ => False))
    (hk : ∀ r m', P r m' → wpRoInd ro Γ Ψ Q X (k r) m') :
    wpRoInd ro Γ Ψ Q X (Expr.callInd f xs k) m :=
  ⟨P, fun _ _ _ _ => False, h, hk, fun _ _ _ _ hf => False.elim hf⟩

private theorem v2CbOom_mono {wctx : BitVec 64} {err : BitVec 32} {m : Mem 64}
    {k1 k2 : Mem 64 → Prop} (h : sfPropOomToWctx wctx err m k1)
    (himp : ∀ m', k1 m' → k2 m') : sfPropOomToWctx wctx err m k2 := by
  dsimp only [sfPropOomToWctx] at h ⊢
  by_cases h15 : err = 15#32
  · rw [ite_eq_left h15] at h ⊢
    rcases h with ⟨old, R, hm, hk⟩
    exact ⟨old, R, hm, fun m' hm' => himp m' (hk m' hm')⟩
  · rw [ite_eq_right h15] at h ⊢; exact himp m h

private theorem lkSfModeVCbSpec_mono {S_recog : Spec [i64, i64, i64, i64] [i32]}
    {S_gates : Spec [i64, i64, i64, i32] [i64]}
    (hRcM : SpecMono S_recog) (hGtM : SpecMono S_gates) :
    SpecMono (lkSfModeVCbSpec S_recog S_gates) := by
  rintro ⟨rt, wctx, e, cbCtx, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkSfModeVCbSpec] at h ⊢
  by_cases h0 : rt = 0#64 ∨ wctx = 0#64 ∨ cbCtx = 0#64 ∨ e = 0#64
  · rw [ite_eq_left h0] at h ⊢; exact himp _ _ h
  rw [ite_eq_right h0] at h ⊢; rcases h with ⟨env, upEnv, R0, hm0, h⟩
  refine ⟨env, upEnv, R0, hm0, ?_⟩
  by_cases he : env = 0#64 ∨ upEnv ≠ 0#64; · rw [ite_eq_left he] at h ⊢; exact himp _ _ h
  rw [ite_eq_right he] at h ⊢
  rcases h with ⟨tcSt, hCfg, trBuf, resOk, prodMk, csW, cs, jitFn, o1, o2, mrd, fl, rsv,
    Rm, hmM, h⟩
  refine ⟨tcSt, hCfg, trBuf, resOk, prodMk, csW, cs, jitFn, o1, o2, mrd, fl, rsv, Rm, hmM, ?_⟩
  by_cases hb : tcSt = 0#64 ∨ hCfg = 0#64 ∨ trBuf = 0#64 ∨ jitFn = 0#64 ∨ prodMk = 0#64
  · rw [ite_eq_left hb] at h ⊢; exact himp _ _ h
  rw [ite_eq_right hb] at h ⊢; rcases h with ⟨rslNm, evNm, Rc0, hmc0, h⟩
  refine ⟨rslNm, evNm, Rc0, hmc0, lkCps_mono hRcM h fun ⟨trRc, ⟨⟩⟩ m1 h1 => ?_⟩
  dsimp only at h1 ⊢
  by_cases hrc : trRc ≠ 0#32; · rw [ite_eq_left hrc] at h1 ⊢; exact himp _ _ h1
  rw [ite_eq_right hrc] at h1 ⊢; rcases h1 with ⟨kind, Rt1, hmt1, h1b⟩
  refine ⟨kind, Rt1, hmt1, ?_⟩
  by_cases hk : kind ≠ 2#32 ∧ kind ≠ 3#32; · rw [ite_eq_left hk] at h1b ⊢; exact himp _ _ h1b
  rw [ite_eq_right hk] at h1b ⊢; rcases h1b with ⟨resOk1, Rr1, hmr1, h1c⟩
  refine ⟨resOk1, Rr1, hmr1, ?_⟩
  by_cases hro : kind = 2#32 ∧ resOk1 = 0#64
  · rw [ite_eq_left hro] at h1c ⊢; exact himp _ _ h1c
  · rw [ite_eq_right hro] at h1c ⊢; exact lkCps_mono hGtM h1c fun r m2 hq => himp r m2 hq

private theorem sf_use_heap {P : Mem 64 → Prop} {G : Mem 64 → Prop} {m : Mem 64}
    (hm : P m) (h : P m → G m) : G m := h hm

private theorem v2ModeV_oom_jnz {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {wctx : BitVec 64} {err : BitVec 32} {m : Mem 64}
    {k : Mem 64 → Prop} {_J : Tup Val [] → Mem 64 → Prop}
    (hJ : ∀ m', k m' → _J () m') (hoom : sfPropOomToWctx wctx err m k) :
    wpRoInd ro Γ Ψ Q X
      (Expr.let_ (Op.mk (.cmp .eq i32 .bool rfl) (Arg.var err, Arg.imm 15#32, ())) fun p =>
        Expr.jnz (Arg.var p.1)
          (Expr.let_ (Op.mk (.add i64) (Arg.var wctx, Arg.imm 64#64, ())) fun q =>
            Expr.store (t := i32) (Arg.imm 1#32) (Arg.var q.1) (Expr.jump _J ()))
          (Expr.jump _J ())) m := by
  dsimp only [sfPropOomToWctx] at hoom
  by_cases h15 : err = 15#32
  · rw [ite_eq_left h15] at hoom; subst h15
    rcases hoom with ⟨old, R, hm, hk⟩
    have ⟨hs1, hs2⟩ := store_cell (t := i32) 1#32 (by decide) hm
    refine ⟨fun _ => ⟨hs1, hJ _ (hk _ hs2)⟩, fun hc => ?_⟩
    simp [Arg.val, liftCmp, CmpOp.evalBits] at hc
  · rw [ite_eq_right h15] at hoom
    refine ⟨fun hc => ?_, fun _ => hJ m hoom⟩
    simp [Arg.val, liftCmp, CmpOp.evalBits, h15] at hc

private theorem lk_sf_v2_mode_v_check_proof_null_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {rt wctx mctx : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h0 : rt = 0#64 ∨ wctx = 0#64 ∨ mctx = 0#64) (hq : Q (0#32, ()) m) :
    Func.wpRoInd ro Γ Ψ lk_sf_v2_mode_v_check_proof.body (rt, wctx, mctx, ()) m Q X := by
  dsimp [lk_sf_v2_mode_v_check_proof]; unfold Func.wpRoInd lk_sf_v2_mode_v_check_proof_body
  by_cases hrt : rt = 0#64; · subst hrt; sym => fsteps
  by_cases hw : wctx = 0#64; · subst hw; sym => fsteps
  have hm : mctx = 0#64 := (h0.resolve_left hrt).resolve_left hw; subst hm; sym => fsteps

private theorem lk_sf_v2_mode_v_check_proof_fields_null_wp (ro : RoState) (Γ : Env)
    (Ψ : CodeSpecEnv) {rt wctx mctx env tcSt trBuf : BitVec 64} {R0 : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hrt0 : rt ≠ 0#64) (hw0 : wctx ≠ 0#64) (hm0 : mctx ≠ 0#64)
    (hmem0 : (cell64 wctx env ⋆ cell64 mctx tcSt ⋆ cell64 (mctx + 16#64) trBuf ⋆ R0) m)
    (hb : env = 0#64 ∨ tcSt = 0#64 ∨ trBuf = 0#64) (hq : Q (0#32, ()) m) :
    Func.wpRoInd ro Γ Ψ lk_sf_v2_mode_v_check_proof.body (rt, wctx, mctx, ()) m Q X := by
  dsimp [lk_sf_v2_mode_v_check_proof]; unfold Func.wpRoInd lk_sf_v2_mode_v_check_proof_body
  by_cases h1 : env = 0#64; · subst h1; sym => fsteps_nogrp
  by_cases h2 : tcSt = 0#64; · subst h2; sym => fsteps_nogrp
  have h3 : trBuf = 0#64 := (hb.resolve_left h1).resolve_left h2; subst h3; sym => fsteps_nogrp

public section

/-! ## 1. V2 Mode-V Callback WPs (`7/7` functions in `lkSfV2ModeVSrc_fns`) -/

/-- Complete FrameCalc WP for `lk_sf_v2_mk_cs_app3` (`KernelV2`). -/
theorem lk_sf_v2_mk_cs_app3_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_inc : Spec [i64] []} {S_dec : Spec [i64, i64] [i32]}
    {S_mkLit : Spec [i64, i64] [i64]} {S_nat : Spec [i64, i64] [i64]}
    {S_app : Spec [i64, i64, i64] [i64]}
    (hInM : SpecMono S_inc) (hDeM : SpecMono S_dec) (hMlM : SpecMono S_mkLit)
    (hNaM : SpecMono S_nat) (hApM : SpecMono S_app)
    (hInc : Γ.Has "lk_inc" S_inc) (hDec : Γ.Has "lk_dec" S_dec)
    (hMkLit : Γ.Has "lk_cpp0_mk_nat_lit_expr" S_mkLit) (hNat : Γ.Has "lk_nat_from_u64" S_nat)
    (hApp : Γ.Has "lk_expr_mk_app" S_app) :
    ∀ xs m Q X, lkSfMkCsApp3Spec S_inc S_dec S_mkLit S_nat S_app xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_mk_cs_app3.body xs m Q X := by
  dsimp [lk_sf_v2_mk_cs_app3]; rintro ⟨rt, head, trig, ⟨⟩⟩ m Q X ⟨progN, R0, hm0, h0⟩
  unfold Func.wpRoInd lk_sf_v2_mk_cs_app3_body
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hInc hInM h0 fun () m1 ⟨pN1, R1, hm1, h1⟩ => ?_
  clear hm0; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hMkLit hMlM h1 fun ⟨eP, ⟨⟩⟩ m2 h2 => ?_
  clear hm1; dsimp only at h2 ⊢
  by_cases hep : eP = 0#64; · rw [ite_eq_left hep] at h2; subst hep; sym => fsteps
  rw [ite_eq_right hep] at h2; rcases h2 with ⟨inN, R2, hm2, h2b⟩
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hInc hInM h2b fun () m3 ⟨iN1, R3, hm3, h3⟩ => ?_
  clear hm2; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hMkLit hMlM h3 fun ⟨eI, ⟨⟩⟩ m4 h4 => ?_
  clear hm3; dsimp only at h4 ⊢
  by_cases hei : eI = 0#64
  · rw [ite_eq_left hei] at h4; subst hei; sym => fsteps; ftactic =>
      exact wpRoInd_call_m hDec hDeM h4 fun _ _ hq => by sym => fsteps
  rw [ite_eq_right hei] at h4; rcases h4 with ⟨sL, R4, hm4, h4b⟩
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hNat hNaM h4b fun ⟨sN, ⟨⟩⟩ m5 h5 => ?_
  clear hm4 hNat hNaM; dsimp only at h5 ⊢
  by_cases hsn : sN = 0#64
  · rw [ite_eq_left hsn] at h5; subst hsn; sym => fsteps; ftactic =>
      refine wpRoInd_call_m hDec hDeM h5 fun _ _ h6 => ?_; sym => fsteps; ftactic =>
      exact wpRoInd_call_m hDec hDeM h6 fun _ _ hq => by sym => fsteps
  rw [ite_eq_right hsn] at h5; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hMkLit hMlM h5 fun ⟨eS, ⟨⟩⟩ m6 h6 => ?_
  clear hMkLit hMlM; dsimp only at h6 ⊢
  by_cases hes : eS = 0#64
  · rw [ite_eq_left hes] at h6; subst hes; sym => fsteps; ftactic =>
      refine wpRoInd_call_m hDec hDeM h6 fun _ _ h7 => ?_; sym => fsteps; ftactic =>
      exact wpRoInd_call_m hDec hDeM h7 fun _ _ hq => by sym => fsteps
  rw [ite_eq_right hes] at h6; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hInc hInM h6 fun () m7 h7 => ?_
  clear hInc hInM; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hApp hApM h7 fun ⟨a1, ⟨⟩⟩ m8 h8 => ?_; dsimp only at h8 ⊢
  by_cases ha1 : a1 = 0#64
  · rw [ite_eq_left ha1] at h8; subst ha1; sym => fsteps; ftactic =>
      refine wpRoInd_call_m hDec hDeM h8 fun _ _ h9 => ?_; sym => fsteps; ftactic =>
      refine wpRoInd_call_m hDec hDeM h9 fun _ _ h10 => ?_; sym => fsteps; ftactic =>
      exact wpRoInd_call_m hDec hDeM h10 fun _ _ hq => by sym => fsteps
  rw [ite_eq_right ha1] at h8; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hApp hApM h8 fun ⟨a2, ⟨⟩⟩ m9 h9 => ?_; dsimp only at h9 ⊢
  by_cases ha2 : a2 = 0#64
  · rw [ite_eq_left ha2] at h9; subst ha2; sym => fsteps; ftactic =>
      refine wpRoInd_call_m hDec hDeM h9 fun _ _ h10 => ?_; sym => fsteps; ftactic =>
      refine wpRoInd_call_m hDec hDeM h10 fun _ _ h11 => ?_; sym => fsteps; ftactic =>
      exact wpRoInd_call_m hDec hDeM h11 fun _ _ hq => by sym => fsteps
  rw [ite_eq_right ha2] at h9; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hApp hApM h9 fun ⟨a3, ⟨⟩⟩ m10 h10 => ?_
  clear hApp hApM; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hDec hDeM h10 fun _ _ h11 => ?_; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hDec hDeM h11 fun _ _ h12 => ?_; sym => fsteps; ftactic =>
  exact wpRoInd_call_m hDec hDeM h12 fun _ _ hq => by sym => fsteps

/-- Complete FrameCalc WP for `lk_sf_v2_mk_expected_cs_type` (`KernelV2`). -/
theorem lk_sf_v2_mk_expected_cs_type_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_app3 : Spec [i64, i64, i64] [i64]} {S_dec : Spec [i64, i64] [i32]}
    {S_nat : Spec [i64, i64] [i64]} {S_mkLit : Spec [i64, i64] [i64]}
    {S_app : Spec [i64, i64, i64] [i64]}
    (hA3M : SpecMono S_app3) (hDeM : SpecMono S_dec) (hNaM : SpecMono S_nat)
    (hMlM : SpecMono S_mkLit) (hApM : SpecMono S_app)
    (hApp3 : Γ.Has "lk_sf_v2_mk_cs_app3" S_app3) (hDec : Γ.Has "lk_dec" S_dec)
    (hNat : Γ.Has "lk_nat_from_u64" S_nat) (hMkLit : Γ.Has "lk_cpp0_mk_nat_lit_expr" S_mkLit)
    (hApp : Γ.Has "lk_expr_mk_app" S_app) :
    ∀ xs m Q X, lkSfMkExpectedCsTypeSpec S_app3 S_dec S_nat S_mkLit S_app xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_mk_expected_cs_type.body xs m Q X := by
  dsimp [lk_sf_v2_mk_expected_cs_type]
  rintro ⟨rt, mctx, trig, ⟨⟩⟩ m Q X ⟨kind, csW, cs, R0, hm0, hbr⟩
  unfold Func.wpRoInd lk_sf_v2_mk_expected_cs_type_body; dsimp only at hbr
  by_cases hk2 : kind = 2#32
  · subst hk2; simp only [↓reduceIte, show (2#32 : BitVec 32) ≠ 3#32 by decide] at hbr
    by_cases hhd : csW = 0#64
    · rw [ite_eq_left hhd] at hbr; subst hhd; sym => fsteps
    rw [ite_eq_right hhd] at hbr; sym => fsteps; ftactic =>
    refine wpRoInd_call_m hApp3 hA3M hbr fun ⟨a3, ⟨⟩⟩ m1 h1 => ?_
    clear hm0; dsimp only at h1 ⊢
    by_cases ha3 : a3 = 0#64; · rw [ite_eq_left ha3] at h1; subst ha3; sym => fsteps
    rw [ite_eq_right ha3] at h1; rcases h1 with ⟨fl, R1, hm1, h1b⟩
    sym => fsteps; ftactic =>
    refine wpRoInd_call_m hNat hNaM h1b fun ⟨fN, ⟨⟩⟩ m2 h2 => ?_
    clear hm1; dsimp only at h2 ⊢
    by_cases hfn : fN = 0#64
    · rw [ite_eq_left hfn] at h2; subst hfn; sym => fsteps; ftactic =>
        exact wpRoInd_call_m hDec hDeM h2 fun _ _ hq => by sym => fsteps
    rw [ite_eq_right hfn] at h2; sym => fsteps; ftactic =>
    refine wpRoInd_call_m hMkLit hMlM h2 fun ⟨eF, ⟨⟩⟩ m3 h3 => ?_; dsimp only at h3 ⊢
    by_cases hef : eF = 0#64
    · rw [ite_eq_left hef] at h3; subst hef; sym => fsteps; ftactic =>
        exact wpRoInd_call_m hDec hDeM h3 fun _ _ hq => by sym => fsteps
    rw [ite_eq_right hef] at h3; sym => fsteps; ftactic =>
    refine wpRoInd_call_m hApp hApM h3 fun ⟨a4, ⟨⟩⟩ m4 h4 => ?_; sym => fsteps; ftactic =>
    exact wpRoInd_call_m hDec hDeM h4 fun _ _ hq => by sym => fsteps
  · rw [ite_eq_right hk2] at hbr
    by_cases hhd : cs = 0#64
    · rw [ite_eq_left hhd] at hbr; subst hhd; sym => fsteps
    rw [ite_eq_right hhd] at hbr; sym => fsteps; ftactic =>
    refine wpRoInd_call_m hApp3 hA3M hbr fun ⟨a3, ⟨⟩⟩ m1 h1 => ?_
    clear hm0; dsimp only at h1 ⊢
    by_cases ha3 : a3 = 0#64; · rw [ite_eq_left ha3] at h1; subst ha3; sym => fsteps
    rw [ite_eq_right ha3] at h1
    by_cases hk3 : kind = 3#32; · rw [ite_eq_left hk3] at h1; subst hk3; sym => fsteps
    rw [ite_eq_right hk3] at h1; rcases h1 with ⟨fl, R1, hm1, h1b⟩
    sym => fsteps; ftactic =>
    refine wpRoInd_call_m hNat hNaM h1b fun ⟨fN, ⟨⟩⟩ m2 h2 => ?_
    clear hm1; dsimp only at h2 ⊢
    by_cases hfn : fN = 0#64
    · rw [ite_eq_left hfn] at h2; subst hfn; sym => fsteps; ftactic =>
        exact wpRoInd_call_m hDec hDeM h2 fun _ _ hq => by sym => fsteps
    rw [ite_eq_right hfn] at h2; sym => fsteps; ftactic =>
    refine wpRoInd_call_m hMkLit hMlM h2 fun ⟨eF, ⟨⟩⟩ m3 h3 => ?_; dsimp only at h3 ⊢
    by_cases hef : eF = 0#64
    · rw [ite_eq_left hef] at h3; subst hef; sym => fsteps; ftactic =>
        exact wpRoInd_call_m hDec hDeM h3 fun _ _ hq => by sym => fsteps
    rw [ite_eq_right hef] at h3; sym => fsteps; ftactic =>
    refine wpRoInd_call_m hApp hApM h3 fun ⟨a4, ⟨⟩⟩ m4 h4 => ?_; sym => fsteps; ftactic =>
    exact wpRoInd_call_m hDec hDeM h4 fun _ _ hq => by sym => fsteps

/-- Exact CPS contract for `lk_sf_v2_mode_v_check_proof(rt, wctx, mctx)`:
enforces explicit null/scalar guards and Pass-1 Plain `(64, 128)` `hooks = NULL` TC check! -/
@[expose] def lkSfV2ModeVCheckProofSpec
    (S_isScal : Spec [i64] [i32]) (S_mkExp : Spec [i64, i64, i64] [i64])
    (S_fp : Spec [i64, i64, i64, i64, i64] [i32]) (S_sync : Spec [i64, i64] [])
    (S_mal : Spec [i64, i64] [i64]) (S_free : Spec [i64, i64] [])
    (S_tcInit : Spec [i64, i64, i32, i64, i64, i64] []) (S_tcDest : Spec [i64] [])
    (S_chk : Spec [i64, i64, i64] [i64]) (S_deq : Spec [i64, i64, i64] [i32])
    (S_dec : Spec [i64, i64] [i32]) : Spec [i64, i64, i64] [i32] :=
  fun (rt, wctx, mctx, ()) m Q _ =>
    if rt = 0#64 ∨ wctx = 0#64 ∨ mctx = 0#64 then Q (0#32, ()) m
    else ∃ (env tcSt trBuf : BitVec 64) (R0 : Mem 64 → Prop),
      (cell64 wctx env ⋆ cell64 mctx tcSt ⋆ cell64 (mctx + 16#64) trBuf ⋆ R0) m ∧
      if env = 0#64 ∨ tcSt = 0#64 ∨ trBuf = 0#64 then Q (0#32, ()) m
      else ∃ (proofE0 : BitVec 64) (Rp0 : Mem 64 → Prop),
        (cell64 (trBuf + 40#64) proofE0 ⋆ Rp0) m ∧
        if proofE0 = 0#64 then Q (0#32, ()) m
        else lkCps S_isScal (proofE0, ()) (fun (sc, ()) m0 =>
          if sc ≠ 0#32 then Q (0#32, ()) m0
          else lkCps S_mkExp (rt, mctx, trBuf, ()) (fun (expTy, ()) m1 =>
            if expTy = 0#64 then sfPropOomToWctx wctx 15#32 m1 fun m2 => Q (0#32, ()) m2
            else ∃ (proofE1 : BitVec 64) (Rp1 : Mem 64 → Prop),
              (cell64 (trBuf + 40#64) proofE1 ⋆ Rp1) m1 ∧
              lkCps S_fp (rt, 0#64, env, proofE1, expTy, ()) (fun (fp, ()) m2 =>
                if fp ≠ 0#32 then
                  lkCps S_dec (rt, expTy, ()) (fun _ m3 => Q (1#32, ()) m3) m2
                else lkCps S_sync (tcSt, env, ()) (fun () m3 =>
                  lkCps S_mal (rt, 120#64, ()) (fun (tcRaw, ()) m4 =>
                    if tcRaw = 0#64 then sfPropOomToWctx wctx 15#32 m4 fun m5 =>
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
                                  lkCps S_dec (rt, expTy, ())
                                    (fun _ m10 => Q (0#32, ()) m10) m9) m7) m6b
                            if infTy ≠ 0#64 then
                              lkCps S_dec (rt, infTy, ()) (fun _ m6b => kFail m6b) m6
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
                              else lkCps S_dec (rt, expTy, ())
                                (fun _ m11 => Q (1#32, ()) m11) m10) m9) m8) m7) m6) m5) m4)
                    m3) m2) m1) m0) m

theorem lkSfV2ModeVCheckProofSpec_mono
    {S_isScal : Spec [i64] [i32]} {S_mkExp : Spec [i64, i64, i64] [i64]}
    {S_fp : Spec [i64, i64, i64, i64, i64] [i32]} {S_sync : Spec [i64, i64] []}
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_tcInit : Spec [i64, i64, i32, i64, i64, i64] []} {S_tcDest : Spec [i64] []}
    {S_chk : Spec [i64, i64, i64] [i64]} {S_deq : Spec [i64, i64, i64] [i32]}
    {S_dec : Spec [i64, i64] [i32]}
    (hScM : SpecMono S_isScal) (hMeM : SpecMono S_mkExp) (hFpM : SpecMono S_fp)
    (hSyM : SpecMono S_sync) (hMaM : SpecMono S_mal) (hFrM : SpecMono S_free)
    (hTiM : SpecMono S_tcInit) (hTdM : SpecMono S_tcDest) (hCkM : SpecMono S_chk)
    (hDqM : SpecMono S_deq) (hDcM : SpecMono S_dec) :
    SpecMono (lkSfV2ModeVCheckProofSpec S_isScal S_mkExp S_fp S_sync S_mal S_free
      S_tcInit S_tcDest S_chk S_deq S_dec) := by
  rintro ⟨rt, wctx, mctx, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkSfV2ModeVCheckProofSpec] at h ⊢
  by_cases h0 : rt = 0#64 ∨ wctx = 0#64 ∨ mctx = 0#64
  · rw [ite_eq_left h0] at h ⊢; exact himp _ _ h
  rw [ite_eq_right h0] at h ⊢; rcases h with ⟨env, tcSt, trBuf, R0, hm0, h⟩
  refine ⟨env, tcSt, trBuf, R0, hm0, ?_⟩
  by_cases hb : env = 0#64 ∨ tcSt = 0#64 ∨ trBuf = 0#64
  · rw [ite_eq_left hb] at h ⊢; exact himp _ _ h
  rw [ite_eq_right hb] at h ⊢; rcases h with ⟨proofE0, Rp0, hmp0, h⟩
  refine ⟨proofE0, Rp0, hmp0, ?_⟩
  by_cases hp0 : proofE0 = 0#64; · rw [ite_eq_left hp0] at h ⊢; exact himp _ _ h
  rw [ite_eq_right hp0] at h ⊢
  refine lkCps_mono hScM h fun ⟨sc, ⟨⟩⟩ m0 h0 => ?_; dsimp only at h0 ⊢
  by_cases hsc : sc ≠ 0#32; · rw [ite_eq_left hsc] at h0 ⊢; exact himp _ _ h0
  rw [ite_eq_right hsc] at h0 ⊢
  refine lkCps_mono hMeM h0 fun ⟨expTy, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases hex : expTy = 0#64
  · rw [ite_eq_left hex] at h1 ⊢; exact v2CbOom_mono h1 fun _ hq => himp _ _ hq
  rw [ite_eq_right hex] at h1 ⊢; rcases h1 with ⟨proofE1, Rp1, hmp1, hfp⟩
  refine ⟨proofE1, Rp1, hmp1, lkCps_mono hFpM hfp fun ⟨fp, ⟨⟩⟩ m2 h2 => ?_⟩; dsimp only at h2 ⊢
  by_cases hfp0 : fp ≠ 0#32
  · rw [ite_eq_left hfp0] at h2 ⊢; exact lkCps_mono hDcM h2 fun _ _ hq => himp _ _ hq
  rw [ite_eq_right hfp0] at h2 ⊢
  refine lkCps_mono hSyM h2 fun () _ h3 => lkCps_mono hMaM h3 fun ⟨tcRaw, ⟨⟩⟩ _ h4 => ?_
  dsimp only at h4 ⊢
  by_cases htc : tcRaw = 0#64
  · rw [ite_eq_left htc] at h4 ⊢
    exact v2CbOom_mono h4 fun _ h5 => lkCps_mono hDcM h5 fun _ _ hq => himp _ _ hq
  rw [ite_eq_right htc] at h4 ⊢
  refine lkCps_mono hTiM h4 fun () _ ⟨p5, Rp5, hm5, hck⟩ =>
    ⟨p5, Rp5, hm5, lkCps_mono hCkM hck fun ⟨infTy, ⟨⟩⟩ m6 ⟨chkErr, Rc6, hm6, hbr⟩ =>
      ⟨chkErr, Rc6, hm6, ?_⟩⟩
  by_cases hf : infTy = 0#64 ∨ chkErr ≠ 0#32
  · rw [ite_eq_left hf] at hbr ⊢
    have hk : ∀ m6b,
        lkCps S_tcDest (tcRaw, ()) (fun () m7 => lkCps S_free (rt, tcRaw, ()) (fun () m8 =>
          sfPropOomToWctx wctx chkErr m8 fun m9 =>
            lkCps S_dec (rt, expTy, ()) (fun _ m10 => Q1 (0#32, ()) m10) m9) m7) m6b →
        lkCps S_tcDest (tcRaw, ()) (fun () m7 => lkCps S_free (rt, tcRaw, ()) (fun () m8 =>
          sfPropOomToWctx wctx chkErr m8 fun m9 =>
            lkCps S_dec (rt, expTy, ()) (fun _ m10 => Q2 (0#32, ()) m10) m9) m7) m6b :=
      fun _ h => lkCps_mono hTdM h fun () _ h7 => lkCps_mono hFrM h7 fun () _ h8 =>
        v2CbOom_mono h8 fun _ h9 => lkCps_mono hDcM h9 fun _ _ hq => himp _ _ hq
    by_cases hne : infTy ≠ 0#64
    · rw [ite_eq_left hne] at hbr ⊢; exact lkCps_mono hDcM hbr fun _ m6b h6b => hk m6b h6b
    · rw [ite_eq_right hne] at hbr ⊢; exact hk m6 hbr
  · rw [ite_eq_right hf] at hbr ⊢
    refine lkCps_mono hDqM hbr fun ⟨deq, ⟨⟩⟩ m7 ⟨deqErr, Rd7, hm7, hd1⟩ =>
      ⟨deqErr, Rd7, hm7, lkCps_mono hDcM hd1 fun _ _ hd2 =>
        lkCps_mono hTdM hd2 fun () _ hd3 => lkCps_mono hFrM hd3 fun () _ h10 => ?_⟩
    by_cases hbad : deq ≠ 1#32 ∨ deqErr ≠ 0#32
    · rw [ite_eq_left hbad] at h10 ⊢
      exact v2CbOom_mono h10 fun _ h11 => lkCps_mono hDcM h11 fun _ _ hq => himp _ _ hq
    · rw [ite_eq_right hbad] at h10 ⊢
      exact lkCps_mono hDcM h10 fun _ _ hq => himp _ _ hq

/-- Complete FrameCalc WP for `lk_sf_v2_mode_v_check_proof` (`KernelV2`, explicit `(64, 128)` Pass-1
Plain `hooks = NULL` proof-gate). -/
theorem lk_sf_v2_mode_v_check_proof_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_isScal : Spec [i64] [i32]} {S_mkExp : Spec [i64, i64, i64] [i64]}
    {S_fp : Spec [i64, i64, i64, i64, i64] [i32]} {S_sync : Spec [i64, i64] []}
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_tcInit : Spec [i64, i64, i32, i64, i64, i64] []} {S_tcDest : Spec [i64] []}
    {S_chk : Spec [i64, i64, i64] [i64]} {S_deq : Spec [i64, i64, i64] [i32]}
    {S_dec : Spec [i64, i64] [i32]}
    (hScM : SpecMono S_isScal) (hMeM : SpecMono S_mkExp) (hFpM : SpecMono S_fp)
    (hSyM : SpecMono S_sync) (hMaM : SpecMono S_mal) (hFrM : SpecMono S_free)
    (hTiM : SpecMono S_tcInit) (hTdM : SpecMono S_tcDest) (hCkM : SpecMono S_chk)
    (hDqM : SpecMono S_deq) (hDcM : SpecMono S_dec)
    (hSc : Γ.Has "lk_is_scalar" S_isScal)
    (hMkExp : Γ.Has "lk_sf_v2_mk_expected_cs_type" S_mkExp)
    (hFp : Γ.Has "lk_env_const_proof_fastpath" S_fp)
    (hSync : Γ.Has "lk_sf_v2_sync_ctx_env" S_sync)
    (hMal : Γ.Has "c0_mheap_malloc" S_mal) (hFree : Γ.Has "c0_mheap_free" S_free)
    (hInit : Γ.Has "lk_tc_init" S_tcInit) (hDest : Γ.Has "lk_tc_destroy" S_tcDest)
    (hNil : Γ.Has "lk_list_nil" lkSfListNilSpec)
    (hChk : Γ.Has "lk_tc_check" S_chk) (hDeq : Γ.Has "lk_tc_is_def_eq" S_deq)
    (hDec : Γ.Has "lk_dec" S_dec) :
    ∀ xs m Q X, lkSfV2ModeVCheckProofSpec S_isScal S_mkExp S_fp S_sync S_mal S_free
      S_tcInit S_tcDest S_chk S_deq S_dec xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_mode_v_check_proof.body xs m Q X := by
  dsimp [lk_sf_v2_mode_v_check_proof]; rintro ⟨rt, wctx, mctx, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lk_sf_v2_mode_v_check_proof_body
  dsimp only [lkSfV2ModeVCheckProofSpec] at h
  by_cases h0 : rt = 0#64 ∨ wctx = 0#64 ∨ mctx = 0#64
  · rw [ite_eq_left h0] at h
    exact lk_sf_v2_mode_v_check_proof_null_wp ro Γ Ψ h0 h
  rw [ite_eq_right h0] at h
  have ⟨hrt0, r1⟩ := not_or.mp h0; have ⟨hw0, hm0⟩ := not_or.mp r1; clear h0 r1
  rcases h with ⟨env, tcSt, trBuf, R0, hmem0, h⟩
  by_cases hb : env = 0#64 ∨ tcSt = 0#64 ∨ trBuf = 0#64
  · rw [ite_eq_left hb] at h
    exact lk_sf_v2_mode_v_check_proof_fields_null_wp ro Γ Ψ hrt0 hw0 hm0 hmem0 hb h
  rw [ite_eq_right hb] at h
  have ⟨h1, rb1⟩ := not_or.mp hb; have ⟨h2, h3⟩ := not_or.mp rb1; clear hb rb1
  rcases h with ⟨proofE0, Rp0, hmp0, h⟩
  by_cases hp0 : proofE0 = 0#64
  · rw [ite_eq_left hp0] at h; subst hp0
    clear hSc hScM hMkExp hMeM hFp hFpM hSync hSyM hMal hMaM hFree hFrM hInit hTiM
      hDest hTdM hNil hChk hCkM hDeq hDqM hDec hDcM
    sym => fsteps_nogrp
  rw [ite_eq_right hp0] at h; sym => fsteps_nogrp; ftactic =>
  refine wpRoInd_call_m hSc hScM h fun ⟨sc, ⟨⟩⟩ m0 h0 => ?_
  clear hmem0 hmp0 hSc hScM; dsimp only at h0 ⊢
  by_cases hsc : sc ≠ 0#32
  · rw [ite_eq_left hsc] at h0
    clear hMkExp hMeM hFp hFpM hSync hSyM hMal hMaM hFree hFrM hInit hTiM
      hDest hTdM hNil hChk hCkM hDeq hDqM hDec hDcM
    sym => fsteps_nogrp
  rw [ite_eq_right hsc] at h0
  have hsc0 : sc = 0#32 := Classical.not_not.mp hsc; subst hsc0
  sym => fsteps_nogrp; ftactic =>
  refine wpRoInd_call_m hMkExp hMeM h0 fun ⟨expTy, ⟨⟩⟩ m1 h1 => ?_
  clear hMkExp hMeM; dsimp only at h1 ⊢
  by_cases hex : expTy = 0#64
  · rw [ite_eq_left hex] at h1; subst hex
    dsimp only [sfPropOomToWctx] at h1; simp only [↓reduceIte] at h1
    clear hFp hFpM hSync hSyM hMal hMaM hFree hFrM hInit hTiM
      hDest hTdM hNil hChk hCkM hDeq hDqM hDec hDcM
    rcases h1 with ⟨_, _, _, _⟩; sym => fsteps_nogrp; ftactic => framecalc
  rw [ite_eq_right hex] at h1; rcases h1 with ⟨proofE1, Rp1, hmp1, hfp⟩
  sym => fsteps_nogrp; ftactic =>
  refine wpRoInd_call_m hFp hFpM hfp fun ⟨fp, ⟨⟩⟩ m2 h2 => ?_
  clear hmp1 hFp hFpM; dsimp only at h2 ⊢
  by_cases hfp0 : fp ≠ 0#32
  · rw [ite_eq_left hfp0] at h2
    clear hSync hSyM hMal hMaM hFree hFrM hInit hTiM hDest hTdM hNil hChk hCkM hDeq hDqM
    sym => fsteps_nogrp; ftactic =>
      exact wpRoInd_call_m hDec hDcM h2 fun _ _ hq => by sym => fsteps_nogrp
  rw [ite_eq_right hfp0] at h2
  have hfpEq : fp = 0#32 := Classical.not_not.mp hfp0; subst hfpEq
  sym => fsteps_nogrp; ftactic =>
  refine wpRoInd_call_m hSync hSyM h2 fun () m3 h3 => ?_
  clear hSync hSyM; sym => fsteps_nogrp; ftactic =>
  refine wpRoInd_call_m hMal hMaM h3 fun ⟨tcRaw, ⟨⟩⟩ m4 h4 => ?_
  clear hMal hMaM; dsimp only at h4 ⊢
  by_cases htc : tcRaw = 0#64
  · rw [ite_eq_left htc] at h4; subst htc
    dsimp only [sfPropOomToWctx] at h4; simp only [↓reduceIte] at h4
    clear hFree hFrM hInit hTiM hDest hTdM hNil hChk hCkM hDeq hDqM
    rcases h4 with ⟨_, _, _, hk4⟩; sym => fsteps_nogrp; ftactic =>
      rename_i m5 hm5
      exact wpRoInd_call_m hDec hDcM (hk4 m5 (by framecalc using hm5))
        fun _ _ hq => by sym => fsteps_nogrp
  rw [ite_eq_right htc] at h4; sym => fsteps_nogrp; ftactic =>
  refine wpRoInd_call_m hInit hTiM h4 fun () m5 ⟨p5, Rp5, hm5, hck⟩ => ?_
  clear hInit hTiM; sym => fsteps_nogrp; ftactic =>
  refine ⟨fun r m5' => r = (1#64, ()) ∧ m5' = m5, fun _ _ _ _ => False,
    hNil _ _ _ _ ⟨rfl, rfl⟩, ?_, fun _ _ _ _ hf => False.elim hf⟩
  rintro ⟨nl, ⟨⟩⟩ m5' ⟨hnl, rfl⟩; injection hnl with hnl; subst hnl; clear hNil
  refine wpRoInd_call_m hChk hCkM hck fun ⟨infTy, ⟨⟩⟩ m6 ⟨chkErr, Rc6, hm6, hbr⟩ => ?_
  clear hm5 hChk hCkM; dsimp only at hbr ⊢
  by_cases hf : infTy = 0#64 ∨ chkErr ≠ 0#32
  · rw [ite_eq_left hf] at hbr; clear hDeq hDqM
    by_cases hi0 : infTy = 0#64
    · subst hi0; simp only [not_true_eq_false, ↓reduceIte] at hbr
      sym => fsteps; ftactic =>
      refine wpRoInd_call_m hDest hTdM hbr fun () _ h7 => ?_
      clear hbr; sym => fsteps; ftactic =>
      refine wpRoInd_call_m hFree hFrM h7 fun () m8 h8 => ?_
      clear h7 hDest hTdM hFree hFrM
      rintro ⟨_Joom, ⟨⟩⟩ ⟨hJoom, _⟩; dsimp only [Blocks.get] at hJoom
      exact v2ModeV_oom_jnz
        (fun m9 h9 => hJoom () m9 (wpRoInd_call_m hDec hDcM h9 fun _ _ hq => hq)) h8
    · have hceNe : chkErr ≠ 0#32 := hf.resolve_left hi0
      rw [ite_eq_left hi0] at hbr; sym => fsteps_nogrp; ftactic =>
      refine wpRoInd_call_m hDec hDcM hbr fun _ _ h6b => ?_
      clear hbr; sym => fsteps_nogrp; ftactic =>
      refine wpRoInd_call_m hDest hTdM h6b fun () _ h7 => ?_
      clear h6b; sym => fsteps_nogrp; ftactic =>
      refine wpRoInd_call_m hFree hFrM h7 fun () m8 h8 => ?_
      clear h7 hDest hTdM hFree hFrM
      rintro ⟨_Joom, ⟨⟩⟩ ⟨hJoom, _⟩; dsimp only [Blocks.get] at hJoom
      exact v2ModeV_oom_jnz
        (fun m9 h9 => hJoom () m9 (wpRoInd_call_m hDec hDcM h9 fun _ _ hq => hq)) h8
  · rw [ite_eq_right hf] at hbr
    have ⟨hiNe, hceN⟩ := not_or.mp hf
    have hce0 : chkErr = 0#32 := Classical.not_not.mp hceN; subst hce0
    clear hf hceN; sym => fsteps_nogrp; ftactic =>
    refine wpRoInd_call_m hDeq hDqM hbr fun ⟨deq, ⟨⟩⟩ m7 ⟨deqErr, Rd7, hm7, hd1⟩ => ?_
    clear hbr hm6 hiNe hDeq hDqM; sym => fsteps_nogrp; ftactic =>
    refine wpRoInd_call_m hDec hDcM hd1 fun _ _ hd2 => ?_
    clear hd1 hm7; sym => fsteps_nogrp; ftactic =>
    refine wpRoInd_call_m hDest hTdM hd2 fun () _ hd3 => ?_
    clear hd2 hDest hTdM; sym => fsteps_nogrp; ftactic =>
    refine wpRoInd_call_m hFree hFrM hd3 fun () m10 h10 => ?_
    clear hd3 hFree hFrM
    by_cases hbad : deq ≠ 1#32 ∨ deqErr ≠ 0#32
    · rw [ite_eq_left hbad] at h10
      rintro ⟨_Jdeq, ⟨⟩⟩ ⟨hJdeq, _⟩; dsimp only [Blocks.get] at hJdeq
      have hGo : _Jdeq () m10 := by
        apply hJdeq
        rintro ⟨_Joom, ⟨⟩⟩ ⟨hJoom, _⟩; dsimp only [Blocks.get] at hJoom
        exact v2ModeV_oom_jnz
          (fun m11 h11 => hJoom () m11 (wpRoInd_call_m hDec hDcM h11 fun _ _ hq => hq)) h10
      clear hJdeq h10 hDec hDcM
      by_cases hd1 : deq = 1#32
      · subst hd1; have hdeNe : deqErr ≠ 0#32 := hbad.resolve_left (by decide); sym => fsteps_nogrp
      · sym => fsteps_nogrp
    · rw [ite_eq_right hbad] at h10
      have ⟨hd1n, hdEn⟩ := not_or.mp hbad
      have hdq1 : deq = 1#32 := Classical.not_not.mp hd1n
      have hde0 : deqErr = 0#32 := Classical.not_not.mp hdEn
      subst hdq1; subst hde0; sym => fsteps_nogrp; ftactic =>
      exact wpRoInd_call_m hDec hDcM h10 fun _ _ hq => hq

/-- Complete FrameCalc WP for `lk_sf_v2_mode_v_run_jit` (`KernelV2`, parametric over
`mctx->jit_exec_fn`: covers BOTH `lk_sf_corevm_exec_cb` AND any `JitWpBackend` / `JitWpX64`!). -/
theorem lk_sf_v2_mode_v_run_jit_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_dec : Spec [i64, i64] [i32]} {S_mkRes : Spec [i64, i64, i64, i64, i64] [i64]}
    {S_mkProd : Spec [i64, i64, i64, i64] [i64]}
    (hDeM : SpecMono S_dec) (hMrM : SpecMono S_mkRes) (hMpM : SpecMono S_mkProd)
    (hDec : Γ.Has "lk_dec" S_dec) (hMkRes : Γ.Has "lk_cpp0_mk_res_ok_pair_expr" S_mkRes)
    (hMkProd : Γ.Has "lk_cpp0_mk_prod_nat_nat_expr" S_mkProd) :
    ∀ xs m Q X, lkSfModeVRunJitSpec Ψ S_dec S_mkRes S_mkProd xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_mode_v_run_jit.body xs m Q X := by
  dsimp [lk_sf_v2_mode_v_run_jit]
  rintro ⟨rt, wctx, cbCtx, kind, ⟨⟩⟩ m Q X ⟨trBuf, pN, iN, sL, jf, a1, a2, Rj, hmj, hPsi⟩
  unfold Func.wpRoInd lk_sf_v2_mode_v_run_jit_body
  sym => fsteps; ftactic =>
    rename_i m1 hm1
    have h1 := hPsi m1 (by framecalc using hm1)
    clear hmj hm1 hPsi
    refine wpRoInd_callInd_m h1 fun ⟨ok, ⟨⟩⟩ m2 ⟨rcN, bufN, Rk, hmk, hk3⟩ => ?_
    by_cases hjf : ok = 0#32 ∨ rcN = 0#64 ∨ bufN = 0#64
    · have hJC : ok = 0#32 ∨ (ok ≠ 0#32 ∧ rcN = 0#64) ∨
          (ok ≠ 0#32 ∧ rcN ≠ 0#64 ∧ bufN = 0#64) := by
        by_cases h1 : ok = 0#32
        · exact Or.inl h1
        · by_cases h2 : rcN = 0#64
          · exact Or.inr (Or.inl ⟨h1, h2⟩)
          · exact Or.inr (Or.inr ⟨h1, h2, (hjf.resolve_left h1).resolve_left h2⟩)
      by_cases hrc : rcN = 0#64
      · by_cases hbf : bufN = 0#64
        · rcases hJC with rfl | ⟨hok, _⟩ | ⟨_, hne, _⟩
          · subst hrc; subst hbf; sym => fsteps; ftactic =>
              refine sf_use_heap (G := fun m3 => Q (0#64, ()) m3)
                (P := cell64 (cbCtx + 64#64) 0#64 ⋆ cell64 (cbCtx + 72#64) 0#64 ⋆ Rk)
                (by framecalc) fun hm3 => ?_
              have h3 := hk3 _ hm3
              rw [ite_eq_left hjf] at h3; simp only [not_true_eq_false, ↓reduceIte] at h3; exact h3
          · subst hrc; subst hbf; sym => fsteps; ftactic =>
              refine sf_use_heap (G := fun m3 => Q (0#64, ()) m3)
                (P := cell64 (cbCtx + 64#64) 0#64 ⋆ cell64 (cbCtx + 72#64) 0#64 ⋆ Rk)
                (by framecalc) fun hm3 => ?_
              have h3 := hk3 _ hm3
              rw [ite_eq_left hjf] at h3; simp only [not_true_eq_false, ↓reduceIte] at h3; exact h3
          · exact absurd hrc hne
        · rcases hJC with rfl | ⟨hok, _⟩ | ⟨_, hne, _⟩
          · subst hrc; sym => fsteps; ftactic =>
              refine sf_use_heap (G := wpRoInd (rs := [i64]) ro Γ Ψ Q X _)
                (P := cell64 (cbCtx + 64#64) 0#64 ⋆ cell64 (cbCtx + 72#64) 0#64 ⋆ Rk)
                ?_ fun hm3 => ?_
              · framecalc
              have h3 := hk3 _ hm3; rw [ite_eq_left hjf] at h3
              simp only [not_true_eq_false, hbf, not_false_eq_true, ↓reduceIte] at h3
              exact wpRoInd_call_m hDec hDeM h3 fun _ _ hq => by sym => fsteps
          · subst hrc; sym => fsteps; ftactic =>
              refine sf_use_heap (G := wpRoInd (rs := [i64]) ro Γ Ψ Q X _)
                (P := cell64 (cbCtx + 64#64) 0#64 ⋆ cell64 (cbCtx + 72#64) 0#64 ⋆ Rk)
                ?_ fun hm3 => ?_
              · framecalc
              have h3 := hk3 _ hm3; rw [ite_eq_left hjf] at h3
              simp only [not_true_eq_false, hbf, not_false_eq_true, ↓reduceIte] at h3
              exact wpRoInd_call_m hDec hDeM h3 fun _ _ hq => by sym => fsteps
          · exact absurd hrc hne
      · by_cases hbf : bufN = 0#64
        · rcases hJC with rfl | ⟨_, hr0⟩ | ⟨hok, _, _⟩
          · subst hbf; sym => fsteps; ftactic =>
              refine sf_use_heap (G := wpRoInd (rs := [i64]) ro Γ Ψ Q X _)
                (P := cell64 (cbCtx + 64#64) 0#64 ⋆ cell64 (cbCtx + 72#64) 0#64 ⋆ Rk)
                ?_ fun hm3 => ?_
              · framecalc
              have h3 := hk3 _ hm3; rw [ite_eq_left hjf] at h3
              simp only [hrc, not_false_eq_true, not_true_eq_false, ↓reduceIte] at h3
              exact wpRoInd_call_m hDec hDeM h3 fun _ _ hq => by sym => fsteps
          · exact absurd hr0 hrc
          · subst hbf; sym => fsteps; ftactic =>
              refine sf_use_heap (G := wpRoInd (rs := [i64]) ro Γ Ψ Q X _)
                (P := cell64 (cbCtx + 64#64) 0#64 ⋆ cell64 (cbCtx + 72#64) 0#64 ⋆ Rk)
                ?_ fun hm3 => ?_
              · framecalc
              have h3 := hk3 _ hm3; rw [ite_eq_left hjf] at h3
              simp only [hrc, not_false_eq_true, not_true_eq_false, ↓reduceIte] at h3
              exact wpRoInd_call_m hDec hDeM h3 fun _ _ hq => by sym => fsteps
        · rcases hJC with rfl | ⟨_, hr0⟩ | ⟨_, _, hb0⟩
          · sym => fsteps; ftactic =>
              refine sf_use_heap (G := wpRoInd (rs := [i64]) ro Γ Ψ Q X _)
                (P := cell64 (cbCtx + 64#64) 0#64 ⋆ cell64 (cbCtx + 72#64) 0#64 ⋆ Rk)
                ?_ fun hm3 => ?_
              · framecalc
              have h3 := hk3 _ hm3; rw [ite_eq_left hjf] at h3
              simp only [hrc, hbf, not_false_eq_true, ↓reduceIte] at h3
              refine wpRoInd_call_m hDec hDeM h3 fun _ mA hA => ?_
              sym => fsteps; ftactic =>
                exact wpRoInd_call_m hDec hDeM hA fun _ _ hq => by sym => fsteps
          · exact absurd hr0 hrc
          · exact absurd hb0 hbf
    · have ⟨hok, hjf2⟩ := not_or.mp hjf
      have ⟨hrc, hbf⟩ := not_or.mp hjf2
      by_cases hk2 : kind = 2#32
      · subst hk2; sym => fsteps; ftactic =>
          refine sf_use_heap (G := wpRoInd (rs := [i64]) ro Γ Ψ Q X _)
            (P := cell64 (cbCtx + 64#64) 0#64 ⋆ cell64 (cbCtx + 72#64) 0#64 ⋆ Rk)
            ?_ fun hm3 => ?_
          · framecalc
          have h3 := hk3 _ hm3
          rw [ite_eq_right hjf] at h3; simp only [↓reduceIte] at h3
          rcases h3 with ⟨rH, pH, Rh, hmh, hMr⟩
          clear hmk hk3 hjf hjf2 hok hrc hbf
          sym => fsteps; ftactic =>
            refine wpRoInd_call_m hMkRes hMrM hMr fun ⟨outE, ⟨⟩⟩ m4 h4 => ?_
            clear hmh; dsimp only at h4 ⊢
            by_cases ho0 : outE = 0#64
            · rw [ite_eq_left ho0] at h4; subst ho0
              dsimp only [sfPropOomToWctx] at h4; simp only [↓reduceIte] at h4
              rcases h4 with ⟨_, _, _, _⟩; sym => fsteps; ftactic => framecalc
            · rw [ite_eq_right ho0] at h4; sym => fsteps
      · sym => fsteps; ftactic =>
          refine sf_use_heap (G := wpRoInd (rs := [i64]) ro Γ Ψ Q X _)
            (P := cell64 (cbCtx + 64#64) 0#64 ⋆ cell64 (cbCtx + 72#64) 0#64 ⋆ Rk)
            ?_ fun hm3 => ?_
          · framecalc
          have h3 := hk3 _ hm3
          rw [ite_eq_right hjf] at h3; simp only [hk2, ↓reduceIte] at h3
          rcases h3 with ⟨pH, Rh, hmh, hMp⟩
          clear hmk hk3 hjf hjf2 hok hrc hbf
          sym => fsteps; ftactic =>
            refine wpRoInd_call_m hMkProd hMpM hMp fun ⟨outE, ⟨⟩⟩ m4 h4 => ?_
            clear hmh; dsimp only at h4 ⊢
            by_cases ho0 : outE = 0#64
            · rw [ite_eq_left ho0] at h4; subst ho0
              dsimp only [sfPropOomToWctx] at h4; simp only [↓reduceIte] at h4
              rcases h4 with ⟨_, _, _, _⟩; sym => fsteps; ftactic => framecalc
            · rw [ite_eq_right ho0] at h4; sym => fsteps

/-- Complete FrameCalc WP for `lk_sf_v2_mode_v_exec` (`KernelV2`). -/
theorem lk_sf_v2_mode_v_exec_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_chkPrf : Spec [i64, i64, i64] [i32]} {S_runJit : Spec [i64, i64, i64, i32] [i64]}
    (hCpM : SpecMono S_chkPrf) (hRjM : SpecMono S_runJit)
    (hChkPrf : Γ.Has "lk_sf_v2_mode_v_check_proof" S_chkPrf)
    (hRunJit : Γ.Has "lk_sf_v2_mode_v_run_jit" S_runJit) :
    ∀ xs m Q X, lkSfModeVExecSpec S_chkPrf S_runJit xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_mode_v_exec.body xs m Q X := by
  dsimp [lk_sf_v2_mode_v_exec]; rintro ⟨rt, wctx, cbCtx, kind, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lk_sf_v2_mode_v_exec_body; dsimp only [lkSfModeVExecSpec] at h
  refine wpRoInd_call_m hChkPrf hCpM h fun ⟨ok, ⟨⟩⟩ _ h1 => ?_; dsimp only at h1 ⊢
  by_cases hok : ok = 0#32
  · rw [ite_eq_left hok] at h1; subst hok; sym => fsteps
  · rw [ite_eq_right hok] at h1; sym => fsteps; ftactic =>
      exact wpRoInd_call_m hRunJit hRjM h1 fun _ _ hq => hq

/-- Complete FrameCalc WP for `lk_sf_v2_mode_v_cb_gates` (`KernelV2`). -/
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
  refine wpRoInd_call_m hStd3 hStM hStd fun ⟨stdOk, ⟨⟩⟩ _ h1 => ?_
  clear hm0; dsimp only at h1 ⊢
  by_cases hso : stdOk = 0#32; · rw [ite_eq_left hso] at h1; subst hso; sym => fsteps
  rw [ite_eq_right hso] at h1; rcases h1 with ⟨pinsP, numP, R1, hm1, hPn⟩
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hPin hPnM hPn fun ⟨pinOk, ⟨⟩⟩ _ h2 => ?_
  clear hm1; dsimp only at h2 ⊢
  by_cases hpo : pinOk = 0#32; · rw [ite_eq_left hpo] at h2; subst hpo; sym => fsteps
  rw [ite_eq_right hpo] at h2; sym => fsteps; ftactic =>
  exact wpRoInd_call_m hExec hExM h2 fun _ _ hq => hq

/-- Complete FrameCalc WP for `lk_sf_v2_mode_v_cb` (`KernelV2`). -/
theorem lk_sf_v2_mode_v_cb_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_recog : Spec [i64, i64, i64, i64] [i32]} {S_gates : Spec [i64, i64, i64, i32] [i64]}
    (hRcM : SpecMono S_recog) (hGtM : SpecMono S_gates)
    (hRecog : Γ.Has "lk_ro_recognize_wp_trigger" S_recog)
    (hGates : Γ.Has "lk_sf_v2_mode_v_cb_gates" S_gates) :
    ∀ xs m Q X, lkSfModeVCbSpec S_recog S_gates xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_mode_v_cb.body xs m Q X := by
  dsimp [lk_sf_v2_mode_v_cb]; rintro ⟨rt, wctx, e, cbCtx, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lk_sf_v2_mode_v_cb_body; dsimp only [lkSfModeVCbSpec] at h
  by_cases h0 : rt = 0#64 ∨ wctx = 0#64 ∨ cbCtx = 0#64 ∨ e = 0#64
  · rw [ite_eq_left h0] at h
    by_cases hrt : rt = 0#64; · subst hrt; sym => fsteps
    by_cases hw : wctx = 0#64; · subst hw; sym => fsteps
    by_cases hc : cbCtx = 0#64; · subst hc; sym => fsteps
    have he : e = 0#64 := ((h0.resolve_left hrt).resolve_left hw).resolve_left hc; subst he
    sym => fsteps
  rw [ite_eq_right h0] at h
  have ⟨hrt0, r01⟩ := not_or.mp h0; have ⟨hw0, r02⟩ := not_or.mp r01
  have ⟨hc0, he0⟩ := not_or.mp r02; clear h0 r01 r02
  rcases h with ⟨env, upEnv, R0, hm0, hbr⟩
  by_cases henv : env = 0#64 ∨ upEnv ≠ 0#64
  · rw [ite_eq_left henv] at hbr
    by_cases hez : env = 0#64
    · subst hez; simp only [↓reduceIte] at hm0; sym => fsteps
    · have hup : upEnv ≠ 0#64 := henv.resolve_left hez
      simp only [hez, ↓reduceIte] at hm0; sym => fsteps
  rw [ite_eq_right henv] at hbr
  have ⟨henv0, hupn⟩ := not_or.mp henv
  have hup0 : upEnv = 0#64 := Classical.not_not.mp hupn; subst hup0
  simp only [henv0, ↓reduceIte] at hm0
  rcases hbr with ⟨tcSt, hCfg, trBuf, resOk, prodMk, csW, cs, jitFn, o1, o2, mrd, fl, rsv,
    Rm, hmM, hbr2⟩
  unfold lkSfModeVCtxMem at hmM
  by_cases hmBad : tcSt = 0#64 ∨ hCfg = 0#64 ∨ trBuf = 0#64 ∨ jitFn = 0#64 ∨ prodMk = 0#64
  · rw [ite_eq_left hmBad] at hbr2; clear hRecog hRcM hGates hGtM henv hupn; sym => fsteps_nogrp
  rw [ite_eq_right hmBad] at hbr2
  have ⟨h1, r1⟩ := not_or.mp hmBad; have ⟨h2, r2⟩ := not_or.mp r1
  have ⟨h3, r3⟩ := not_or.mp r2; have ⟨h4, h5⟩ := not_or.mp r3
  clear hmBad r1 r2 r3 henv hupn
  rcases hbr2 with ⟨rslNm, evNm, Rc0, hmc0, hrec⟩
  sym => fsteps_nogrp; ftactic =>
  refine wpRoInd_call_m hRecog hRcM hrec fun ⟨trRc, ⟨⟩⟩ m1 h1r => ?_
  clear hm0 hmM hmc0 hRecog hRcM; dsimp only at h1r ⊢
  by_cases hrc : trRc ≠ 0#32; · rw [ite_eq_left hrc] at h1r; sym => fsteps
  rw [ite_eq_right hrc] at h1r
  have htr0 : trRc = 0#32 := Classical.not_not.mp hrc; subst htr0
  rcases h1r with ⟨kind, Rt1, hmt1, h1b⟩
  by_cases hk : kind ≠ 2#32 ∧ kind ≠ 3#32
  · rw [ite_eq_left hk] at h1b; have ⟨hk2, hk3⟩ := hk; sym => fsteps
  rw [ite_eq_right hk] at h1b; rcases h1b with ⟨resOk1, Rr1, hmr1, h1c⟩
  by_cases hk2 : kind = 2#32
  · subst hk2; simp only [↓reduceIte] at hmr1
    by_cases hro : resOk1 = 0#64
    · rw [ite_eq_left ⟨rfl, hro⟩] at h1c; subst hro; sym => fsteps
    · rw [ite_eq_right (fun hc => hro hc.2)] at h1c; sym => fsteps; ftactic =>
        exact wpRoInd_call_m hGates hGtM h1c fun _ _ hq => hq
  · have hk3 : kind = 3#32 := Classical.not_not.mp fun h => hk ⟨hk2, h⟩; subst hk3
    simp only [show (3#32 : BitVec 32) ≠ 2#32 by decide, false_and, ↓reduceIte] at hmr1 h1c
    sym => fsteps; ftactic =>
    exact wpRoInd_call_m hGates hGtM h1c fun _ _ hq => hq

/-! ## 2. Unified 3-Way `lk_sf_v2_accel_cb` WP (`4-arg NB → 5-arg NB → Mode-V`) -/

/-- Exact all-branch CPS contract for unified `lk_sf_v2_accel_cb(rt, wctx, e, cb_ctx)`:
tries 4-arg `.data.rel.ro` `lk_sf_v2_native_bin_cb`, then 5-arg `lk_sf_v2_native_bin5_cb`, then
Mode-V `lk_sf_v2_mode_v_cb`! -/
@[expose] def lkSfV2AccelCbSpec
    (S_nb4 : Spec [i64, i64, i64, i64] [i64]) (S_nb5 : Spec [i64, i64, i64, i64, i64] [i64])
    (S_mv : Spec [i64, i64, i64, i64] [i64]) : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, wctx, e, cbCtx, ()) m Q _ =>
    if rt = 0#64 ∨ wctx = 0#64 ∨ cbCtx = 0#64 ∨ e = 0#64 then Q (0#64, ()) m
    else ∃ (mctx0 nbCtx0 : BitVec 64) (R0 : Mem 64 → Prop),
      (lkSfV2AccelCtxMem cbCtx mctx0 nbCtx0 ⋆ R0) m ∧
      let kMv (mA : Mem 64) : Prop :=
        ∃ (mctxA : BitVec 64) (RmA : Mem 64 → Prop),
          (cell64 cbCtx mctxA ⋆ RmA) mA ∧
          if mctxA = 0#64 then Q (0#64, ()) mA
          else lkCps S_mv (rt, wctx, e, mctxA, ()) Q mA
      if nbCtx0 = 0#64 then kMv m
      else lkCps S_nb4 (rt, wctx, e, nbCtx0, ()) (fun (res4, ()) m1 =>
        ∃ (werr1 : BitVec 32) (Rw1 : Mem 64 → Prop),
          (cell (t := i32) (wctx + 64#64) werr1 ⋆ Rw1) m1 ∧
          if res4 ≠ 0#64 ∨ werr1 ≠ 0#32 then Q (res4, ()) m1
          else ∃ (mctx1 : BitVec 64) (Rm1 : Mem 64 → Prop),
            (cell64 cbCtx mctx1 ⋆ Rm1) m1 ∧
            if mctx1 = 0#64 then kMv m1
            else ∃ (hCfg1 : BitVec 64) (Rh1 : Mem 64 → Prop),
              (cell64 (mctx1 + 8#64) hCfg1 ⋆ Rh1) m1 ∧
              if hCfg1 = 0#64 then kMv m1
              else ∃ (nbCtx1 evNm1 : BitVec 64) (Rn1 Re1 : Mem 64 → Prop),
                (cell64 (cbCtx + 8#64) nbCtx1 ⋆ Rn1) m1 ∧
                (cell64 (hCfg1 + 8#64) evNm1 ⋆ Re1) m1 ∧
                lkCps S_nb5 (rt, wctx, e, nbCtx1, evNm1, ()) (fun (res5, ()) m2 =>
                  ∃ (werr2 : BitVec 32) (Rw2 : Mem 64 → Prop),
                    (cell (t := i32) (wctx + 64#64) werr2 ⋆ Rw2) m2 ∧
                    if res5 ≠ 0#64 ∨ werr2 ≠ 0#32 then Q (res5, ()) m2
                    else kMv m2) m1) m

theorem lkSfV2AccelCbSpec_mono
    {S_nb4 : Spec [i64, i64, i64, i64] [i64]} {S_nb5 : Spec [i64, i64, i64, i64, i64] [i64]}
    {S_mv : Spec [i64, i64, i64, i64] [i64]}
    (h4M : SpecMono S_nb4) (h5M : SpecMono S_nb5) (hMvM : SpecMono S_mv) :
    SpecMono (lkSfV2AccelCbSpec S_nb4 S_nb5 S_mv) := by
  rintro ⟨rt, wctx, e, cbCtx, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkSfV2AccelCbSpec] at h ⊢
  by_cases h0 : rt = 0#64 ∨ wctx = 0#64 ∨ cbCtx = 0#64 ∨ e = 0#64
  · rw [ite_eq_left h0] at h ⊢; exact himp _ _ h
  rw [ite_eq_right h0] at h ⊢; rcases h with ⟨mctx0, nbCtx0, R0, hm0, h⟩
  refine ⟨mctx0, nbCtx0, R0, hm0, ?_⟩
  have hKm : ∀ mA,
      (∃ mctxA RmA, (cell64 cbCtx mctxA ⋆ RmA) mA ∧
        if mctxA = 0#64 then Q1 (0#64, ()) mA else lkCps S_mv (rt, wctx, e, mctxA, ()) Q1 mA) →
      (∃ mctxA RmA, (cell64 cbCtx mctxA ⋆ RmA) mA ∧
        if mctxA = 0#64 then Q2 (0#64, ()) mA else lkCps S_mv (rt, wctx, e, mctxA, ()) Q2 mA) := by
    rintro mA ⟨mctxA, RmA, hmA, hA⟩; refine ⟨mctxA, RmA, hmA, ?_⟩
    by_cases hm : mctxA = 0#64
    · rw [ite_eq_left hm] at hA ⊢; exact himp _ _ hA
    · rw [ite_eq_right hm] at hA ⊢; exact lkCps_mono hMvM hA fun r m' hq => himp r m' hq
  by_cases hnb0 : nbCtx0 = 0#64
  · rw [ite_eq_left hnb0] at h ⊢; exact hKm m h
  rw [ite_eq_right hnb0] at h ⊢
  refine lkCps_mono h4M h fun ⟨res4, ⟨⟩⟩ m1 ⟨werr1, Rw1, hmw1, h1⟩ => ⟨werr1, Rw1, hmw1, ?_⟩
  dsimp only at h1 ⊢
  by_cases hr4 : res4 ≠ 0#64 ∨ werr1 ≠ 0#32; · rw [ite_eq_left hr4] at h1 ⊢; exact himp _ _ h1
  rw [ite_eq_right hr4] at h1 ⊢; rcases h1 with ⟨mctx1, Rm1, hmm1, h1b⟩
  refine ⟨mctx1, Rm1, hmm1, ?_⟩
  by_cases hm1 : mctx1 = 0#64; · rw [ite_eq_left hm1] at h1b ⊢; exact hKm m1 h1b
  rw [ite_eq_right hm1] at h1b ⊢; rcases h1b with ⟨hCfg1, Rh1, hmh1, h1c⟩
  refine ⟨hCfg1, Rh1, hmh1, ?_⟩
  by_cases hc1 : hCfg1 = 0#64; · rw [ite_eq_left hc1] at h1c ⊢; exact hKm m1 h1c
  rw [ite_eq_right hc1] at h1c ⊢
  rcases h1c with ⟨nbCtx1, evNm1, Rn1, Re1, hmn1, hme1, h5⟩
  refine ⟨nbCtx1, evNm1, Rn1, Re1, hmn1, hme1,
    lkCps_mono h5M h5 fun ⟨res5, ⟨⟩⟩ m2 ⟨werr2, Rw2, hmw2, h2⟩ => ⟨werr2, Rw2, hmw2, ?_⟩⟩
  dsimp only at h2 ⊢
  by_cases hr5 : res5 ≠ 0#64 ∨ werr2 ≠ 0#32
  · rw [ite_eq_left hr5] at h2 ⊢; exact himp _ _ h2
  · rw [ite_eq_right hr5] at h2 ⊢; exact hKm m2 h2

/-- Complete FrameCalc WP for unified `lk_sf_v2_accel_cb` (`KernelV2`). -/
theorem lk_sf_v2_accel_cb_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_nb4 : Spec [i64, i64, i64, i64] [i64]} {S_nb5 : Spec [i64, i64, i64, i64, i64] [i64]}
    {S_mv : Spec [i64, i64, i64, i64] [i64]}
    (h4M : SpecMono S_nb4) (h5M : SpecMono S_nb5) (hMvM : SpecMono S_mv)
    (hNb4 : Γ.Has "lk_sf_v2_native_bin_cb" S_nb4)
    (hNb5 : Γ.Has "lk_sf_v2_native_bin5_cb" S_nb5)
    (hMv : Γ.Has "lk_sf_v2_mode_v_cb" S_mv) :
    ∀ xs m Q X, lkSfV2AccelCbSpec S_nb4 S_nb5 S_mv xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_accel_cb.body xs m Q X := by
  dsimp [lk_sf_v2_accel_cb]; rintro ⟨rt, wctx, e, cbCtx, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lk_sf_v2_accel_cb_body; dsimp only [lkSfV2AccelCbSpec] at h
  by_cases h0 : rt = 0#64 ∨ wctx = 0#64 ∨ cbCtx = 0#64 ∨ e = 0#64
  · rw [ite_eq_left h0] at h
    by_cases hrt : rt = 0#64; · subst hrt; sym => fsteps
    by_cases hw : wctx = 0#64; · subst hw; sym => fsteps
    by_cases hc : cbCtx = 0#64; · subst hc; sym => fsteps
    have he : e = 0#64 := ((h0.resolve_left hrt).resolve_left hw).resolve_left hc; subst he
    sym => fsteps
  rw [ite_eq_right h0] at h
  have ⟨hrt0, r01⟩ := not_or.mp h0; have ⟨hw0, r02⟩ := not_or.mp r01
  have ⟨hc0, he0⟩ := not_or.mp r02; clear h0 r01 r02
  rcases h with ⟨mctx0, nbCtx0, R0, hm0, hbr⟩
  unfold lkSfV2AccelCtxMem at hm0
  by_cases hnb0 : nbCtx0 = 0#64
  · rw [ite_eq_left hnb0] at hbr; subst hnb0
    clear hNb4 h4M hNb5 h5M
    rcases hbr with ⟨mctxA, RmA, hmA, hA⟩
    have hm0s : (cell64 cbCtx mctx0 ⋆ (cell64 (cbCtx + 8#64) 0#64 ⋆ R0)) m := by
      framecalc using hm0
    have hmEq : mctx0 = mctxA :=
      Option.some.inj ((loadVal_cell64 hm0s).symm.trans (loadVal_cell64 hmA))
    subst hmEq; clear hm0s hmA
    by_cases hm : mctx0 = 0#64
    · rw [ite_eq_left hm] at hA; subst hm; sym => fsteps
    · rw [ite_eq_right hm] at hA; sym => fsteps; ftactic =>
        exact wpRoInd_call_m hMv hMvM hA fun _ _ hq => hq
  rw [ite_eq_right hnb0] at hbr
  sym => fsteps_nogrp; ftactic =>
  clear hm0
  have hMvBlk : ∀ mA,
      (∃ mctxA RmA, (cell64 cbCtx mctxA ⋆ RmA) mA ∧
        if mctxA = 0#64 then Q (0#64, ()) mA
        else lkCps (as := [i64, i64, i64, i64]) (bs := [i64]) S_mv
          (rt, wctx, e, mctxA, PUnit.unit) Q mA) →
      J () mA := by
    rintro mA ⟨mctxA, RmA, hmA, hA⟩
    apply hJ
    by_cases hm : mctxA = 0#64
    · rw [ite_eq_left hm] at hA; subst hm; sym => fsteps
    · rw [ite_eq_right hm] at hA; sym => fsteps; ftactic =>
        exact wpRoInd_call_m hMv hMvM hA fun _ _ hq => hq
  clear hJ hMv hMvM
  refine wpRoInd_call_m hNb4 h4M hbr fun ⟨res4, ⟨⟩⟩ m1 ⟨werr1, Rw1, hmw1, h1⟩ => ?_
  clear hNb4 h4M; dsimp only at h1 ⊢
  by_cases hr4 : res4 ≠ 0#64 ∨ werr1 ≠ 0#32
  · rw [ite_eq_left hr4] at h1
    by_cases h4n : res4 ≠ 0#64; · sym => fsteps
    have hr40 : res4 = 0#64 := Classical.not_not.mp h4n; subst hr40
    have hw1n : werr1 ≠ 0#32 := hr4.resolve_left (by decide); sym => fsteps
  rw [ite_eq_right hr4] at h1
  have ⟨hr4n, hw1n⟩ := not_or.mp hr4
  have hr40 : res4 = 0#64 := Classical.not_not.mp hr4n
  have hw10 : werr1 = 0#32 := Classical.not_not.mp hw1n
  subst hr40; subst hw10; clear hr4 hr4n hw1n
  rcases h1 with ⟨mctx1, Rm1, hmm1, h1b⟩
  by_cases hm1 : mctx1 = 0#64
  · rw [ite_eq_left hm1] at h1b; subst hm1
    have hgo := hMvBlk m1 h1b; clear hMvBlk; sym => fsteps
  rw [ite_eq_right hm1] at h1b; rcases h1b with ⟨hCfg1, Rh1, hmh1, h1c⟩
  by_cases hc1 : hCfg1 = 0#64
  · rw [ite_eq_left hc1] at h1c; subst hc1
    have hgo := hMvBlk m1 h1c; clear hMvBlk; sym => fsteps
  rw [ite_eq_right hc1] at h1c; rcases h1c with ⟨nbCtx1, evNm1, Rn1, Re1, hmn1, hme1, h5⟩
  sym => fsteps_nogrp; ftactic =>
  clear hmw1 hmm1 hmh1 hmn1 hme1
  refine wpRoInd_call_m hNb5 h5M h5 fun ⟨res5, ⟨⟩⟩ m2 ⟨werr2, Rw2, hmw2, h2⟩ => ?_
  clear hNb5 h5M; dsimp only at h2 ⊢
  by_cases hr5 : res5 ≠ 0#64 ∨ werr2 ≠ 0#32
  · rw [ite_eq_left hr5] at h2
    by_cases h5n : res5 ≠ 0#64; · sym => fsteps
    have hr50 : res5 = 0#64 := Classical.not_not.mp h5n; subst hr50
    have hw2n : werr2 ≠ 0#32 := hr5.resolve_left (by decide); sym => fsteps
  rw [ite_eq_right hr5] at h2
  have ⟨hr5n, hw2n⟩ := not_or.mp hr5
  have hr50 : res5 = 0#64 := Classical.not_not.mp hr5n
  have hw20 : werr2 = 0#32 := Classical.not_not.mp hw2n
  subst hr50; subst hw20; clear hr5 hr5n hw2n
  have hgo := hMvBlk m2 h2; clear hMvBlk; sym => fsteps

/-! ## 3. Mode-V (`CoreVm` + `JitWpBackend` / `JitWpX64`) `DefEq` Soundness -/

/-- **Compiled V2 Mode-V Callback (`lk_sf_v2_mode_v_cb`) Functional `DefEq` Soundness**
(parametric over ANY `V2ModeVJitExecSound execRel`, covering BOTH `kind = 2` `runSafeLqb0Wp` →
`Res.ok (Prod.mk rc outBuf)` AND `kind = 3` `evalWpLqb0` → `Prod.mk rc outBuf`!). -/
theorem lk_sf_v2_mode_v_cb_sound_gen (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {ns : LkAccelNames} {bud : VBudget} {env : SpecVEnv} {lkenv : LkEnv}
    {vRunSafeWp : Nat → Nat → Nat → Nat → VExpr → VExpr}
    {vEvalWp : Nat → Nat → Nat → VExpr → VExpr}
    {vResOkPair vPairNat : Nat → Nat → VExpr} {vResPairTy vPairTy : VExpr}
    {execRel : Nat → Nat → Nat → Nat → Nat → Prop}
    (hF : V2ModeVEnvFaithfulB8 ns bud env lkenv vRunSafeWp vEvalWp vResOkPair vPairNat
      vResPairTy vPairTy)
    (hExecSound : V2ModeVJitExecSound execRel)
    {S_recog : Spec [i64, i64, i64, i64] [i32]} {S_gates : Spec [i64, i64, i64, i32] [i64]}
    (hRcM : SpecMono S_recog) (hGtM : SpecMono S_gates)
    (hRecog : Γ.Has "lk_ro_recognize_wp_trigger" S_recog)
    (hGates : Γ.Has "lk_sf_v2_mode_v_cb_gates" S_gates)
    {xs : Tup Val [i64, i64, i64, i64]} {m : Mem 64} {eE : LkExpr}
    {Q : Post [i64]} {X : XPost}
    (hSpec : lkSfModeVCbSpec S_recog S_gates xs m
      (fun (r, ()) m' =>
        (r ≠ 0#64 →
          (∃ prog inBuf scrLen fuel h rc outBuf,
            eE = lkMkRunSafeLqb0WpApp ns prog inBuf scrLen fuel h ∧
            lkTrSpecGateB8 bud env lkenv h (lkMkCallSafeWithinType ns prog inBuf scrLen fuel) ∧
            execRel prog inBuf scrLen rc outBuf) ∨
          (∃ prog inBuf scrLen h rc outBuf,
            eE = lkMkEvalWpLqb0App ns prog inBuf scrLen h ∧
            lkTrSpecGateB8 bud env lkenv h (lkMkCallSafeType ns prog inBuf scrLen) ∧
            execRel prog inBuf scrLen rc outBuf)) ∧
        ((r ≠ 0#64 →
          (∃ prog inBuf scrLen fuel h h' rc outBuf,
            eE = lkMkRunSafeLqb0WpApp ns prog inBuf scrLen fuel h ∧
            TrExprS env lkenv [] .empty h h' ∧
            (∀ U v, IsDefEqB (fun k => k ≤ 8) bud env U v []
              (vRunSafeWp prog inBuf scrLen fuel h') (vResOkPair rc outBuf) vResPairTy) ∧
            LkDefEqRel lkenv eE (lkMkResOkPairExpr ns rc outBuf)) ∨
          (∃ prog inBuf scrLen h h' rc outBuf,
            eE = lkMkEvalWpLqb0App ns prog inBuf scrLen h ∧
            TrExprS env lkenv [] .empty h h' ∧
            (∀ U v, IsDefEqB (fun k => k ≤ 8) bud env U v []
              (vEvalWp prog inBuf scrLen h') (vPairNat rc outBuf) vPairTy) ∧
            LkDefEqRel lkenv eE (lkMkPairNatExpr ns rc outBuf))) → Q (r, ()) m')) X) :
    Func.wpRoInd ro Γ Ψ lk_sf_v2_mode_v_cb.body xs m Q X := by
  refine lk_sf_v2_mode_v_cb_wp ro Γ Ψ hRcM hGtM hRecog hGates xs m Q X ?_
  refine lkSfModeVCbSpec_mono hRcM hGtM _ _ _ _ _ _ hSpec ?_
  rintro ⟨r, ⟨⟩⟩ m' ⟨hHit, hQ⟩
  refine hQ fun hr => ?_
  rcases hHit hr with
    ⟨prog, inBuf, scrLen, fuel, h, rc, outBuf, heE, hgate, hEx⟩ |
    ⟨prog, inBuf, scrLen, h, rc, outBuf, heE, hgate, hEx⟩
  · obtain ⟨_, h', _, htrH, hVDef, hLkDef⟩ :=
      v2ModeV_runSafeLqb0Wp_sound_bounded8 hF hExecSound hgate hEx
    exact Or.inl ⟨prog, inBuf, scrLen, fuel, h, h', rc, outBuf, heE, htrH, hVDef, heE ▸ hLkDef⟩
  · obtain ⟨_, h', _, htrH, hVDef, hLkDef⟩ :=
      v2ModeV_evalWpLqb0_sound_bounded8 hF hExecSound hgate hEx
    exact Or.inr ⟨prog, inBuf, scrLen, h, h', rc, outBuf, heE, htrH, hVDef, heE ▸ hLkDef⟩

/-- **CoreVM (`lk_sf_corevm_exec_cb`) Instantiation of `lk_sf_v2_mode_v_cb_sound_gen`!** -/
theorem lk_sf_v2_mode_v_cb_coreVm_sound (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {ns : LkAccelNames} {bud : VBudget} {env : SpecVEnv} {lkenv : LkEnv}
    {vRunSafeWp : Nat → Nat → Nat → Nat → VExpr → VExpr}
    {vEvalWp : Nat → Nat → Nat → VExpr → VExpr}
    {vResOkPair vPairNat : Nat → Nat → VExpr} {vResPairTy vPairTy : VExpr}
    (hF : V2ModeVEnvFaithfulB8 ns bud env lkenv vRunSafeWp vEvalWp vResOkPair vPairNat
      vResPairTy vPairTy)
    {S_recog : Spec [i64, i64, i64, i64] [i32]} {S_gates : Spec [i64, i64, i64, i32] [i64]}
    (hRcM : SpecMono S_recog) (hGtM : SpecMono S_gates)
    (hRecog : Γ.Has "lk_ro_recognize_wp_trigger" S_recog)
    (hGates : Γ.Has "lk_sf_v2_mode_v_cb_gates" S_gates)
    {xs : Tup Val [i64, i64, i64, i64]} {m : Mem 64} {eE : LkExpr}
    {Q : Post [i64]} {X : XPost}
    (hSpec : lkSfModeVCbSpec S_recog S_gates xs m
      (fun (r, ()) m' =>
        let coreRel : Nat → Nat → Nat → Nat → Nat → Prop := fun prog inBuf scrLen rc outBuf =>
          ∃ (progBs inBs workBs' : List UInt8) (fuel workLen : Nat),
            prog = encodeBytesU8 progBs ∧ inBuf = encodeBytesU8 inBs ∧
            CoreVmExecRel progBs inBs scrLen fuel workLen lqb0StatusOk workBs' ∧
            rc = CoreVM.decodeU64LE (workBs'.take 8) ∧
            outBuf = encodeBytesU8
              ((workBs'.drop (vmResultHdrBytes + inBs.length)).take
                (CoreVM.decodeU64LE ((workBs'.drop 8).take 8)))
        (r ≠ 0#64 →
          (∃ prog inBuf scrLen fuel h rc outBuf,
            eE = lkMkRunSafeLqb0WpApp ns prog inBuf scrLen fuel h ∧
            lkTrSpecGateB8 bud env lkenv h (lkMkCallSafeWithinType ns prog inBuf scrLen fuel) ∧
            coreRel prog inBuf scrLen rc outBuf) ∨
          (∃ prog inBuf scrLen h rc outBuf,
            eE = lkMkEvalWpLqb0App ns prog inBuf scrLen h ∧
            lkTrSpecGateB8 bud env lkenv h (lkMkCallSafeType ns prog inBuf scrLen) ∧
            coreRel prog inBuf scrLen rc outBuf)) ∧
        ((r ≠ 0#64 →
          (∃ prog inBuf scrLen fuel h h' rc outBuf,
            eE = lkMkRunSafeLqb0WpApp ns prog inBuf scrLen fuel h ∧
            TrExprS env lkenv [] .empty h h' ∧
            (∀ U v, IsDefEqB (fun k => k ≤ 8) bud env U v []
              (vRunSafeWp prog inBuf scrLen fuel h') (vResOkPair rc outBuf) vResPairTy) ∧
            LkDefEqRel lkenv eE (lkMkResOkPairExpr ns rc outBuf)) ∨
          (∃ prog inBuf scrLen h h' rc outBuf,
            eE = lkMkEvalWpLqb0App ns prog inBuf scrLen h ∧
            TrExprS env lkenv [] .empty h h' ∧
            (∀ U v, IsDefEqB (fun k => k ≤ 8) bud env U v []
              (vEvalWp prog inBuf scrLen h') (vPairNat rc outBuf) vPairTy) ∧
            LkDefEqRel lkenv eE (lkMkPairNatExpr ns rc outBuf))) → Q (r, ()) m')) X) :
    Func.wpRoInd ro Γ Ψ lk_sf_v2_mode_v_cb.body xs m Q X :=
  lk_sf_v2_mode_v_cb_sound_gen ro Γ Ψ hF v2ModeVJitExecSound_of_coreVmExecRel
    hRcM hGtM hRecog hGates hSpec

/-- **Two-Stage C0 JIT (`JitWpBackend`, instantiated by `JitWpX64.jitWpX64Emit_realized_sound`!)
Instantiation of `lk_sf_v2_mode_v_cb_sound_gen` (`0` ISA Imports)!** -/
theorem lk_sf_v2_mode_v_cb_jitWpEmitC0_sound (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (B : JitWpBackend)
    {ns : LkAccelNames} {bud : VBudget} {env : SpecVEnv} {lkenv : LkEnv}
    {vRunSafeWp : Nat → Nat → Nat → Nat → VExpr → VExpr}
    {vEvalWp : Nat → Nat → Nat → VExpr → VExpr}
    {vResOkPair vPairNat : Nat → Nat → VExpr} {vResPairTy vPairTy : VExpr}
    (hF : V2ModeVEnvFaithfulB8 ns bud env lkenv vRunSafeWp vEvalWp vResOkPair vPairNat
      vResPairTy vPairTy)
    {S_recog : Spec [i64, i64, i64, i64] [i32]} {S_gates : Spec [i64, i64, i64, i32] [i64]}
    (hRcM : SpecMono S_recog) (hGtM : SpecMono S_gates)
    (hRecog : Γ.Has "lk_ro_recognize_wp_trigger" S_recog)
    (hGates : Γ.Has "lk_sf_v2_mode_v_cb_gates" S_gates)
    {xs : Tup Val [i64, i64, i64, i64]} {m : Mem 64} {eE : LkExpr}
    {Q : Post [i64]} {X : XPost}
    (hSpec : lkSfModeVCbSpec S_recog S_gates xs m
      (fun (r, ()) m' =>
        let jitRel : Nat → Nat → Nat → Nat → Nat → Prop := fun prog inBuf scrLen rc outBuf =>
          ∃ (progBs inBs outBs' : List UInt8) (cap : Nat) (meta_ : JitEmitMeta) (obs : NativeObs),
            prog = encodeBytesU8 progBs ∧ inBuf = encodeBytesU8 inBs ∧
            JitWpEmitMetaRelOf B.compileMod progBs cap emitStatusOk meta_ outBs' ∧
            (B.mkCodeImage (outBs'.take meta_.totalBytes)).Returns B.sem jitWpEntrySym
              (jitWpAbi inBs.length meta_.effOutLen scrLen meta_.effMaxDepth) #[inBs] obs ∧
            (rc, outBuf) = decodeJitWpOk inBs.length meta_.effOutLen obs
        (r ≠ 0#64 →
          (∃ prog inBuf scrLen fuel h rc outBuf,
            eE = lkMkRunSafeLqb0WpApp ns prog inBuf scrLen fuel h ∧
            lkTrSpecGateB8 bud env lkenv h (lkMkCallSafeWithinType ns prog inBuf scrLen fuel) ∧
            jitRel prog inBuf scrLen rc outBuf) ∨
          (∃ prog inBuf scrLen h rc outBuf,
            eE = lkMkEvalWpLqb0App ns prog inBuf scrLen h ∧
            lkTrSpecGateB8 bud env lkenv h (lkMkCallSafeType ns prog inBuf scrLen) ∧
            jitRel prog inBuf scrLen rc outBuf)) ∧
        ((r ≠ 0#64 →
          (∃ prog inBuf scrLen fuel h h' rc outBuf,
            eE = lkMkRunSafeLqb0WpApp ns prog inBuf scrLen fuel h ∧
            TrExprS env lkenv [] .empty h h' ∧
            (∀ U v, IsDefEqB (fun k => k ≤ 8) bud env U v []
              (vRunSafeWp prog inBuf scrLen fuel h') (vResOkPair rc outBuf) vResPairTy) ∧
            LkDefEqRel lkenv eE (lkMkResOkPairExpr ns rc outBuf)) ∨
          (∃ prog inBuf scrLen h h' rc outBuf,
            eE = lkMkEvalWpLqb0App ns prog inBuf scrLen h ∧
            TrExprS env lkenv [] .empty h h' ∧
            (∀ U v, IsDefEqB (fun k => k ≤ 8) bud env U v []
              (vEvalWp prog inBuf scrLen h') (vPairNat rc outBuf) vPairTy) ∧
            LkDefEqRel lkenv eE (lkMkPairNatExpr ns rc outBuf))) → Q (r, ()) m')) X) :
    Func.wpRoInd ro Γ Ψ lk_sf_v2_mode_v_cb.body xs m Q X :=
  lk_sf_v2_mode_v_cb_sound_gen ro Γ Ψ hF (v2ModeVJitExecSound_of_jitWpEmitC0 B)
    hRcM hGtM hRecog hGates hSpec

end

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
#assert_std3 lk_sf_v2_mode_v_cb_sound_gen
#assert_std3 lk_sf_v2_mode_v_cb_coreVm_sound
#assert_std3 lk_sf_v2_mode_v_cb_jitWpEmitC0_sound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelSoundModeVWp
