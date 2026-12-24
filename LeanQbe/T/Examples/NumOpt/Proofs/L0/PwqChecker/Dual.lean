/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.DualHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.DualEvalHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.MathHelpers
import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalcExt.LoopTacticLemmas
import LeanQbe.T.Logic.FrameCalcExt.SubExprLemmas
meta import LeanQbe.T.Logic.FrameCalc.HeadCore
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0.PwqChecker.Dual`: WP Proofs for Functions 10–12 (`<= std3`)

Verifies the three dual-evaluation and leaf-pruning procedures of `bwen_pwq_l0_checker.h`:
1. `pwq1_dual_fit_lo_wp` (`pwq1DualFitLoSpec`, directly citing `iv64_pwq_point_conj_hi_sound`)
2. `pwq1_eval_dual_top_wp` (`pwq1EvalDualTopSpec`, discharging full `PwqEvalDualTopPost`)
3. `pwq1_step_dual_leaf_wp` (`pwq1StepDualLeafSpec`, discharging `OP_DUAL_PRUNE` & `OP_CLOSE_LEAF`
   via `pwq_eval_dual_top_weak_duality` / `pwq_dataFit_fenchel`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Dual

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0.PwqChecker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.DualHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.DualEvalHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers.Kit
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC

/-! ## 1. Function 10: `pwq1_dual_fit_lo_wp` -/

private theorem wp_df_st_err {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {probPtr stPtr : BitVec 64} {ps : BwenPwqProbStruct} {pb : PwqProbBufs}
    {st : BwenPwqStateStruct} {R : Mem 64 → Prop} (errC : BitVec 64)
    (hm : (PwqProbMem probPtr ps pb ⋆ (BwenPwqStateMem stPtr st ⋆ R)) m)
    (hQ : ∀ m', (PwqProbMem probPtr ps pb ⋆
        (BwenPwqStateMem stPtr { st with cert := { st.cert with err_code := errC } } ⋆ R)) m' →
        Q (false, ()) m') :
    wp Γ Q X (.let_ ⟨.add i64, (.var stPtr, .imm 32, ())⟩ fun a =>
      .store (t := i64) (.imm errC) (.var a.1) (.ret (.imm false, ()))) m := by
  fsteps_straight
  have hmS : (BwenPwqStateMem stPtr st ⋆ (PwqProbMem probPtr ps pb ⋆ R)) m :=
    pwq_sep_lc (PwqProbMem probPtr ps pb) (BwenPwqStateMem stPtr st) R ▸ hm
  have hs := pwqSt_st_i64 4 errC hmS (by decide)
    { st with cert := { st.cert with err_code := errC } } rfl
  refine head_wp_store (val := errC) (addr := stPtr + 32#64) rfl rfl hs fun m' hm' => ?_
  exact head_wp_ret rfl
    (hQ m' (pwq_sep_lc (BwenPwqStateMem stPtr _) (PwqProbMem probPtr ps pb) R ▸ hm'))

private c0_subexpr_slice! dfHeadSlice from pwq1_dual_fit_lo_body at [] cut
  [kAfterLoop at [to_loop 1, body 0, to_jnz 1, jnzF]]

private c0_subexpr_slice! dfTailSlice from pwq1_dual_fit_lo_body at
  [to_loop 1, body 0, to_jnz 1, jnzF] cut []

private theorem df_decomp (probPtr thPtr stPtr : BitVec 64) :
    pwq1_dual_fit_lo_body Val Cont (probPtr, thPtr, stPtr, ()) =
      dfHeadSlice probPtr thPtr stPtr (fun n conjHi => dfTailSlice probPtr thPtr stPtr n conjHi) :=
  rfl

private theorem df_tail_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec) (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec) (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hNorm : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64Spec)
    {probPtr thPtr stPtr conjHi : BitVec 64}
    {ps : BwenPwqProbStruct} {pb : PwqProbBufs} {P : UnifiedProb} {ch : PwqChannels P.n}
    {thWs : List (BitVec 64)} {st0 : BwenPwqStateStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (PwqProbMem probPtr ps pb ⋆ (BwenPwqStateMem stPtr st0 ⋆ R)) m)
    (hThRo : ∀ mR, R mR → ∃ Rt, (array64 thPtr thWs ⋆ Rt) mR)
    (hVal : ValidatedPwqProb ps pb P ch) (hthL : thWs.length = P.n)
    (hCs : PwqCsConstsOk P.n st0.nCoeffHi st0.etaN)
    (hThOk : ∀ i : Fin P.n, f64IsFinite (thWs.getD i.val 0#64) = true ∧
      pwqDualFeas (ch.dLo i) (ch.dHi i) (f64ValRat (thWs.getD i.val 0#64)))
    (hConjLe : finSum (fun i : Fin P.n =>
      pwqPointConj (ch.wPos i) (ch.wNeg i) (f64ValRat (thWs.getD i.val 0#64))) ≤ f64ValRat conjHi)
    (hQ : ∀ (ok : Bool) (st' : BwenPwqStateStruct) (m' : Mem 64),
      PwqPtEq st' st0 → st'.poolLen = st0.poolLen → st'.sp = st0.sp → st'.curPos = st0.curPos →
      st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
      st'.cert.D_lo = st0.cert.D_lo → st'.cert.P_hi = st0.cert.P_hi →
      (PwqProbMem probPtr ps pb ⋆ BwenPwqStateMem stPtr st' ⋆ R) m' →
      (ok = true →
        f64IsFinite st'.curDualFit = true ∧
        f64IsFinite st'.curCtHi = true ∧ 0 ≤ f64ValRat st'.curCtHi ∧
        (∀ i : Fin P.n, f64IsFinite (thWs.getD i.val 0#64) = true ∧
          pwqDualFeas (ch.dLo i) (ch.dHi i) (f64ValRat (thWs.getD i.val 0#64))) ∧
        let θ : RVec P.n := fun i => f64ValRat (thWs.getD i.val 0#64)
        f64ValRat st'.curDualFit ≤ pwqDataFitDual P.y ch θ ∧
        ∃ tau_hi : BitVec 64,
          f64IsFinite tau_hi = true ∧ 0 ≤ f64ValRat tau_hi ∧
          normSq θ ≤ ratSq (f64ValRat tau_hi) ∧
          f64ValRat st0.nCoeffHi * f64ValRat tau_hi ≤ f64ValRat st'.curCtHi) →
      Q (ok, ()) m') :
    wp Γ Q X (dfTailSlice probPtr thPtr stPtr ps.n conjHi) m := by
  unfold dfTailSlice
  have hnEq := hVal.hn
  have hn58 : ps.n.toNat < 2 ^ 58 := hnEq ▸ Nat.lt_of_le_of_lt hVal.hnM (by decide)
  have hPtSelf := pwqPtEq_refl st0
  fsteps_straight
  refine wp_prob_ld_i64 3 ps.pY hm rfl (by decide) rfl ?_
  fsteps_straight
  have hmDot : (cell64 (stPtr + 40#64) st0.cert.tmp_lo ⋆ cell64 (stPtr + 48#64) st0.cert.tmp_hi ⋆
      (PwqProbMem probPtr ps pb ⋆
        (array64 stPtr (pwqStHead5 st0) ⋆ array64 (stPtr + 56#64) (pwqStTail31 st0)) ⋆ R)) m := by
    rw [pwqSt_split_tmp] at hm; simp only [sep_assoc] at hm ⊢
    rw [pwq_sep_lc (PwqProbMem probPtr ps pb), pwq_sep_lc (PwqProbMem probPtr ps pb)] at hm
    exact hm
  refine head_wp_call rfl (hDot (ps.pY, thPtr, ps.n, stPtr + 40#64, stPtr + 48#64, ()) m _ X ?_)
  refine ⟨pb.yWs, thWs, st0.cert.tmp_lo, st0.cert.tmp_hi,
    PwqProbMem probPtr ps pb ⋆
      (array64 stPtr (pwqStHead5 st0) ⋆ array64 (stPtr + 56#64) (pwqStTail31 st0)) ⋆ R,
    hmDot,
    (fun mR hR => ⟨pwqProb_pull_y (by simp only [sep_assoc] at hR; exact hR),
      pwq_lift_ro (P := PwqProbMem probPtr ps pb ⋆
        (array64 stPtr (pwqStHead5 st0) ⋆ array64 (stPtr + 56#64) (pwqStTail31 st0)))
      (by simp only [sep_assoc] at hR ⊢; exact hR) hThRo⟩),
    hnEq ▸ hVal.hyL, hnEq ▸ hthL, hn58, fun ok1 lo1 hi1 m1 hm1 hDotOk => ?_⟩
  let st1 : BwenPwqStateStruct :=
    { st0 with cert := { st0.cert with tmp_lo := lo1, tmp_hi := hi1 } }
  have hm1Full : (PwqProbMem probPtr ps pb ⋆ (BwenPwqStateMem stPtr st1 ⋆ R)) m1 := by
    rw [← pwqSt_join_tmp stPtr st0 lo1 hi1]; simp only [sep_assoc] at hm1 ⊢
    rw [pwq_sep_lc (cell64 (stPtr + 48#64) hi1), pwq_sep_lc (cell64 (stPtr + 40#64) lo1)] at hm1
    exact hm1
  refine pwq_wp_jnz_split (fun hok1 => ?_) (fun _ =>
    wp_df_st_err 5#64 hm1Full fun m2 hm2 =>
      hQ false { st1 with cert := { st1.cert with err_code := 5#64 } } m2
        hPtSelf rfl rfl rfl rfl rfl rfl rfl (by simp only [sep_assoc]; exact hm2)
        (fun h => nomatch h))
  obtain ⟨_, _, _, hDotLo, _⟩ := hDotOk hok1
  fsteps_straight
  have hm1S : (BwenPwqStateMem stPtr st1 ⋆ (PwqProbMem probPtr ps pb ⋆ R)) m1 :=
    pwq_sep_lc (PwqProbMem probPtr ps pb) (BwenPwqStateMem stPtr st1) R ▸ hm1Full
  refine wp_st_ld_f64 5 lo1 hm1S rfl (by decide) rfl ?_
  fsteps_straight
  obtain ⟨Rth, hm1Th, hRejoinTh⟩ := pwq_norm_ro_split
    (A := PwqProbMem probPtr ps pb ⋆ BwenPwqStateMem stPtr st1)
    (by simp only [sep_assoc]; exact hm1Full) hThRo
  have hmNorm : (cell64 (stPtr + 40#64) lo1 ⋆ cell64 (stPtr + 48#64) hi1 ⋆ array64 thPtr thWs ⋆
      (PwqProbMem probPtr ps pb ⋆
        (array64 stPtr (pwqStHead5 st1) ⋆ array64 (stPtr + 56#64) (pwqStTail31 st1)) ⋆
          Rth)) m1 := by
    rw [pwqSt_split_tmp] at hm1Th; simp only [sep_assoc] at hm1Th ⊢
    rw [pwq_sep_lc (PwqProbMem probPtr ps pb), pwq_sep_lc (PwqProbMem probPtr ps pb)] at hm1Th
    have h2 := hm1Th
    rw [pwq_sep_lc (array64 (stPtr + 56#64) (pwqStTail31 st1)) (array64 thPtr thWs),
      pwq_sep_lc (array64 stPtr (pwqStHead5 st1)) (array64 thPtr thWs),
      pwq_sep_lc (PwqProbMem probPtr ps pb) (array64 thPtr thWs)] at h2
    exact h2
  refine head_wp_call rfl (hNorm (thPtr, ps.n, stPtr + 40#64, stPtr + 48#64, ()) m1 _ X ?_)
  refine ⟨thWs, lo1, hi1,
    PwqProbMem probPtr ps pb ⋆
      (array64 stPtr (pwqStHead5 st1) ⋆ array64 (stPtr + 56#64) (pwqStTail31 st1)) ⋆ Rth,
    hmNorm, hnEq ▸ hthL, hn58, fun ok2 lo2 hi2 m2 hm2 hNormOk => ?_⟩
  let st2 : BwenPwqStateStruct :=
    { st1 with cert := { st1.cert with tmp_lo := lo2, tmp_hi := hi2 } }
  have hm2Full : (PwqProbMem probPtr ps pb ⋆ (BwenPwqStateMem stPtr st2 ⋆ R)) m2 := by
    have h2 := hRejoinTh (PwqProbMem probPtr ps pb ⋆ BwenPwqStateMem stPtr st2) m2 (by
      rw [← pwqSt_join_tmp stPtr st1 lo2 hi2]; simp only [sep_assoc] at hm2 ⊢
      rw [pwq_sep_lc (array64 thPtr thWs) (PwqProbMem probPtr ps pb),
        pwq_sep_lc (cell64 (stPtr + 48#64) hi2) (PwqProbMem probPtr ps pb),
        pwq_sep_lc (cell64 (stPtr + 40#64) lo2) (PwqProbMem probPtr ps pb),
        pwq_sep_lc (array64 thPtr thWs) (array64 stPtr (pwqStHead5 st1)),
        pwq_sep_lc (array64 thPtr thWs) (array64 (stPtr + 56#64) (pwqStTail31 st1))] at hm2
      exact hm2)
    simp only [sep_assoc] at h2; exact h2
  refine pwq_wp_jnz_split (fun hok2 => ?_) (fun _ =>
    wp_df_st_err 5#64 hm2Full fun m3 hm3 =>
      hQ false { st2 with cert := { st2.cert with err_code := 5#64 } } m3
        hPtSelf rfl rfl rfl rfl rfl rfl rfl (by simp only [sep_assoc]; exact hm3)
        (fun h => nomatch h))
  obtain ⟨_, _, _, _, _, hNormHi⟩ := hNormOk hok2
  refine head_wp_call rfl (hSubLo (lo1, conjHi, ()) m2 _ X fun dualFit hDualFit => ?_)
  fsteps_straight
  have hm2S : (BwenPwqStateMem stPtr st2 ⋆ (PwqProbMem probPtr ps pb ⋆ R)) m2 :=
    pwq_sep_lc (PwqProbMem probPtr ps pb) (BwenPwqStateMem stPtr st2) R ▸ hm2Full
  refine wp_st_ld_f64 33 st0.nCoeffHi hm2S rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_st_ld_f64 6 hi2 hm2S rfl (by decide) rfl ?_
  refine head_wp_call rfl (hSqrtHi (hi2, ()) m2 _ X fun tauHi hTauHi => ?_)
  refine head_wp_call rfl (hMulHi (st0.nCoeffHi, tauHi, ()) m2 _ X fun ctHi hCtHi => ?_)
  refine pwq_wp_group_unit fun Jerr hJerr => ?_
  have hErrCall : Jerr () m2 := hJerr m2 (wp_df_st_err 5#64 hm2Full fun m3 hm3 =>
    hQ false { st2 with cert := { st2.cert with err_code := 5#64 } } m3
      hPtSelf rfl rfl rfl rfl rfl rfl rfl (by simp only [sep_assoc]; exact hm3)
      (fun h => nomatch h))
  fsteps_straight
  refine pwq_wp_jnz_split (fun hDfFinB => ?_) (fun _ => hErrCall)
  fsteps_straight
  refine pwq_wp_jnz_split (fun hCtFinB => ?_) (fun _ => hErrCall)
  have hDfF : f64IsFinite dualFit = true :=
    (f64IsFinite_iff_expMask dualFit).mpr (bne_iff_ne.mp hDfFinB)
  have hCtF : f64IsFinite ctHi = true :=
    (f64IsFinite_iff_expMask ctHi).mpr (bne_iff_ne.mp hCtFinB)
  fsteps_straight
  let st3 : BwenPwqStateStruct := { st2 with curDualFit := dualFit }
  have hs3 := pwqSt_st_f64 36 dualFit hm2S (by decide) st3 rfl
  refine head_wp_store (val := dualFit) (addr := stPtr + 288#64) rfl rfl hs3 fun m3 hm3S => ?_
  fsteps_straight
  let st4 : BwenPwqStateStruct := { st3 with curCtHi := ctHi }
  have hs4 := pwqSt_st_f64 37 ctHi hm3S (by decide) st4 rfl
  refine head_wp_store (val := ctHi) (addr := stPtr + 296#64) rfl rfl hs4 fun m4 hm4S => ?_
  refine head_wp_ret rfl (hQ true st4 m4 hPtSelf rfl rfl rfl rfl rfl rfl rfl
    (by simp only [sep_assoc]
        exact pwq_sep_lc (BwenPwqStateMem stPtr st4) (PwqProbMem probPtr ps pb) R ▸ hm4S)
    fun _ => ?_)
  obtain ⟨_, hTauF, hCtMul⟩ := hCtHi hCtF
  obtain ⟨_, _, hTauNN, hTauSq⟩ := hTauHi hTauF
  have hCtNN : 0 ≤ f64ValRat ctHi :=
    pwq_r_tr (Rat.mul_nonneg (pwq_csConsts_nCoeff_nonneg hCs) hTauNN) hCtMul
  have hDfLe : f64ValRat dualFit ≤ pwqDataFitDual P.y ch
      (fun i => f64ValRat (thWs.getD i.val 0#64)) := by
    unfold pwqDataFitDual
    have hDotEq : dot (fun i : Fin ps.n.toNat => f64ValRat (pb.yWs.getD i.val 0#64))
        (fun i : Fin ps.n.toNat => f64ValRat (thWs.getD i.val 0#64)) =
        dot P.y (fun i : Fin P.n => f64ValRat (thWs.getD i.val 0#64)) := by
      have hfn : ∀ (n' : Nat) (he : n' = P.n),
          dot (fun i : Fin n' => f64ValRat (pb.yWs.getD i.val 0#64))
              (fun i : Fin n' => f64ValRat (thWs.getD i.val 0#64)) =
          dot P.y (fun i : Fin P.n => f64ValRat (thWs.getD i.val 0#64)) := by
        intro n' he; subst he; unfold dot
        exact finSum_congr fun i => by dsimp only; rw [(hVal.hyFin i).2]
      exact hfn ps.n.toNat hnEq
    rw [hDotEq] at hDotLo
    exact pwq_r_tr (hDualFit hDfF).2.2 (pwq_r_sub_le hDotLo hConjLe)
  have hNormEq : normSq (fun i : Fin P.n => f64ValRat (thWs.getD i.val 0#64)) ≤ f64ValRat hi2 := by
    have hfn : ∀ (n' : Nat) (he : n' = P.n),
        normSq (fun i : Fin n' => f64ValRat (thWs.getD i.val 0#64)) =
        normSq (fun i : Fin P.n => f64ValRat (thWs.getD i.val 0#64)) := by
      intro n' he; subst he; rfl
    rwa [hfn ps.n.toNat hnEq] at hNormHi
  exact ⟨hDfF, hCtF, hCtNN, hThOk, hDfLe, tauHi, hTauF, hTauNN,
    pwq_r_tr hNormEq hTauSq, hCtMul⟩

/-- Function 10: `pwq1_dual_fit_lo` WP soundness (`pwq1DualFitLoSpec`). -/
public theorem pwq1_dual_fit_lo_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec) (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec) (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec) (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec) (hNorm : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64Spec) :
    ∀ xs m Q X, pwq1DualFitLoSpec xs m Q X →
      Func.wp Γ pwq1_dual_fit_lo_body xs m Q X := by
  rintro ⟨probPtr, thPtr, stPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, ch, thWs, st0, R, hm, hThRo, hVal, hthL, hCs, hQ⟩
  unfold Func.wp; rw [df_decomp]; unfold dfHeadSlice
  have hmR : (PwqProbMem probPtr ps pb ⋆ (BwenPwqStateMem stPtr st0 ⋆ R)) mem := by
    simp only [sep_assoc] at hm; exact hm
  have hnEq := hVal.hn; have hnM := hVal.hnM; have hPtSelf := pwqPtEq_refl st0
  have hErr4 : ∀ m', (PwqProbMem probPtr ps pb ⋆
      (BwenPwqStateMem stPtr { st0 with cert := { st0.cert with err_code := 4#64 } } ⋆ R)) m' →
      Q (false, ()) m' := fun m' hm' =>
    hQ false { st0 with cert := { st0.cert with err_code := 4#64 } } m' hPtSelf
      rfl rfl rfl rfl rfl rfl rfl (by simp only [sep_assoc]; exact hm') (fun h => nomatch h)
  have hErr5 : ∀ m', (PwqProbMem probPtr ps pb ⋆
      (BwenPwqStateMem stPtr { st0 with cert := { st0.cert with err_code := 5#64 } } ⋆ R)) m' →
      Q (false, ()) m' := fun m' hm' =>
    hQ false { st0 with cert := { st0.cert with err_code := 5#64 } } m' hPtSelf
      rfl rfl rfl rfl rfl rfl rfl (by simp only [sep_assoc]; exact hm') (fun h => nomatch h)
  refine wp_prob_ld_i64 0 ps.n hmR (BitVec.add_zero probPtr).symm (by decide) rfl ?_
  refine wp_loop_inv (ts := [f64, i64])
    (fun (conjHi, iBV, ()) mL =>
      mL = mem ∧ iBV.toNat ≤ P.n ∧ f64IsFinite conjHi = true ∧
      (∀ k : Fin P.n, k.val < iBV.toNat →
        f64IsFinite (thWs.getD k.val 0#64) = true ∧
        pwqDualFeas (ch.dLo k) (ch.dHi k) (f64ValRat (thWs.getD k.val 0#64))) ∧
      finSum (fun k : Fin P.n => if k.val < iBV.toNat then
        pwqPointConj (ch.wPos k) (ch.wNeg k) (f64ValRat (thWs.getD k.val 0#64)) else 0) ≤
        f64ValRat conjHi)
    (fun (_, iBV, ()) _ => P.n - iBV.toNat)
    (fun J1 hJ1 => by
      fsteps_straight
      refine hJ1 (0#64, 0#64, ()) mem ⟨rfl, Nat.zero_le _, f64IsFinite_zero,
        fun _ hk => absurd hk (Nat.not_lt_zero _), ?_⟩
      change finSum (fun k : Fin P.n => if k.val < 0 then
        pwqPointConj (ch.wPos k) (ch.wNeg k) (f64ValRat (thWs.getD k.val 0#64)) else 0) ≤
        f64ValRat 0#64
      rw [pwq_finSum_lt_zero, f64ValRat_zero]; exact Rat.le_refl)
    (fun J1 (conjHi, iBV, ()) mL ⟨hmEq, hiLe, hConjF, hThSo, hSumLe⟩ ih1 => ?_)
  subst mL
  fsteps_straight
  refine pwq_wp_jnz_split (fun hiUlt => ?_) (fun hiNot => ?_)
  · have hiLt : iBV.toNat < P.n := hnEq ▸ pwq_ult_true_lt hiUlt
    let iF : Fin P.n := ⟨iBV.toNat, hiLt⟩
    have hi1 : (iBV + 1#64).toNat = iBV.toNat + 1 :=
      pwq_bv64_add1 (Nat.lt_of_lt_of_le (Nat.add_lt_add_right hiLt 1)
        (Nat.le_trans (Nat.add_le_add_right hnM 1) (by decide)))
    obtain ⟨Rt, hRt⟩ := pwq_lift_ro (P := PwqProbMem probPtr ps pb ⋆ BwenPwqStateMem stPtr st0)
      (by simp only [sep_assoc] at hm ⊢; exact hm) hThRo
    fsteps_straight
    refine head_wp_load rfl (pwq_loadVal_f64_bv (hthL.symm ▸ hiLt) hRt) ?_
    let ti := thWs[iBV.toNat]'(hthL.symm ▸ hiLt)
    have htiEq : ti = thWs.getD iF.val 0#64 := getElem_eq_getD thWs 0#64 (hthL.symm ▸ hiLt) rfl
    refine pwq_wp_group_unit fun Jerr4 hJerr4 => ?_
    have hE4 : Jerr4 () mem := hJerr4 mem (wp_df_st_err 4#64 hmR hErr4)
    fsteps_straight
    refine pwq_wp_jnz_split (fun htiFinB => ?_) (fun _ => hE4)
    have htiF : f64IsFinite ti = true := (f64IsFinite_iff_expMask ti).mpr (bne_iff_ne.mp htiFinB)
    fsteps_straight
    refine wp_prob_ld_i64 6 ps.pDLo hmR rfl (by decide) rfl ?_
    fsteps_straight
    obtain ⟨RdLo, hRdLo⟩ := pwqProb_pull_dLo hmR
    refine head_wp_load rfl (pwq_loadVal_f64_bv (hVal.hdLoL.symm ▸ hiLt) hRdLo) ?_
    fsteps_straight
    refine pwq_wp_jnz_split (fun hGeLo => ?_) (fun _ => hE4)
    fsteps_straight
    refine wp_prob_ld_i64 7 ps.pDHi hmR rfl (by decide) rfl ?_
    fsteps_straight
    obtain ⟨RdHi, hRdHi⟩ := pwqProb_pull_dHi hmR
    refine head_wp_load rfl (pwq_loadVal_f64_bv (hVal.hdHiL.symm ▸ hiLt) hRdHi) ?_
    fsteps_straight
    refine pwq_wp_jnz_split (fun hLeHi => ?_) (fun _ => hE4)
    have hdLoEq : pb.dLoWs[iBV.toNat]'(hVal.hdLoL.symm ▸ hiLt) = pb.dLoWs.getD iF.val 0#64 :=
      getElem_eq_getD _ 0#64 _ rfl
    have hdHiEq : pb.dHiWs[iBV.toNat]'(hVal.hdHiL.symm ▸ hiLt) = pb.dHiWs.getD iF.val 0#64 :=
      getElem_eq_getD _ 0#64 _ rfl
    have hFeasI : pwqDualFeas (ch.dLo iF) (ch.dHi iF) (f64ValRat ti) :=
      ⟨pwq_f64_ge_loBound htiF (hdLoEq ▸ hVal.hdLoDec iF) hGeLo,
       pwq_f64_le_hiBound htiF (hdHiEq ▸ hVal.hdHiDec iF) hLeHi⟩
    refine pwq_wp_group_t (ts := [f64]) fun Jconj hJconj => ?_
    have hAfterConj : ∀ (conjNew : BitVec 64),
        (f64IsFinite conjNew = true →
          finSum (fun k : Fin P.n => if k.val < iBV.toNat + 1 then
            pwqPointConj (ch.wPos k) (ch.wNeg k) (f64ValRat (thWs.getD k.val 0#64)) else 0) ≤
            f64ValRat conjNew) →
        Jconj (conjNew, ()) mem := fun conjNew hConjStep => hJconj (conjNew, ()) mem (by
      fsteps_straight
      refine pwq_wp_jnz_split (fun hCFinB => ?_) (fun _ => wp_df_st_err 5#64 hmR hErr5)
      have hCF : f64IsFinite conjNew = true :=
        (f64IsFinite_iff_expMask conjNew).mpr (bne_iff_ne.mp hCFinB)
      fsteps_straight
      refine ih1 (conjNew, iBV +
          1#64, ()) mem (by dsimp only; rw [hi1]; exact pwq_n_sub_succ_lt hiLt)
        ⟨rfl, hi1 ▸ hiLt, hCF, fun k hk => ?_, hi1 ▸ hConjStep hCF⟩
      rw [hi1] at hk
      by_cases hki : k.val = iBV.toNat
      · have hkf : k = iF := Fin.ext hki; subst hkf; rw [← htiEq]; exact ⟨htiF, hFeasI⟩
      · exact hThSo k (pwq_n_lt_succ_ne hk hki))
    fsteps_straight
    refine pwq_wp_jnz_split (fun hGt0 => ?_) (fun hNotGt0 => ?_)
    · have htiPos : 0 < f64ValRat ti := pwq_f64_gt_zero_of_cmp htiF hGt0
      fsteps_straight
      refine wp_prob_ld_i64 4 ps.pWPos hmR rfl (by decide) rfl ?_
      fsteps_straight
      obtain ⟨Rwp, hRwp⟩ := pwqProb_pull_wPos hmR
      refine head_wp_load rfl (pwq_loadVal_f64_bv (hVal.hwPosL.symm ▸ hiLt) hRwp) ?_
      let wpB := pb.wPosWs[iBV.toNat]'(hVal.hwPosL.symm ▸ hiLt)
      have hwpEq : wpB = pb.wPosWs.getD iF.val 0#64 := getElem_eq_getD _ 0#64 _ rfl
      have ⟨hwpF, hwpVal, _⟩ := hVal.hwPosFin iF
      rw [← hwpEq] at hwpF hwpVal
      fsteps_straight
      refine pwq_wp_jnz_split (fun hwpGt0 => ?_) (fun _ => wp_df_st_err 4#64 hmR hErr4)
      have hwpPos : 0 < ch.wPos iF := hwpVal ▸ pwq_f64_gt_zero_of_cmp hwpF hwpGt0
      refine head_wp_call rfl (hMulLo (0x4000000000000000#64, wpB,
        ()) mem _ X fun denLo hDenLo => ?_)
      refine pwq_wp_group_unit fun Je5 hJe5 => ?_
      have hE5 : Je5 () mem := hJe5 mem (wp_df_st_err 5#64 hmR hErr5)
      fsteps_straight
      refine pwq_wp_jnz_split (fun hDenFinB => ?_) (fun _ => hE5)
      fsteps_straight
      refine pwq_wp_jnz_split (fun hDenGt0 => ?_) (fun _ => hE5)
      have hDenF : f64IsFinite denLo = true :=
        (f64IsFinite_iff_expMask denLo).mpr (bne_iff_ne.mp hDenFinB)
      have hDenPos : 0 < f64ValRat denLo := pwq_f64_gt_zero_of_cmp hDenF hDenGt0
      have hDenLe : f64ValRat denLo ≤ 2 * ch.wPos iF := by
        have h := (hDenLo hDenF).2.2; rwa [f64ValRat_two, hwpVal] at h
      refine head_wp_call rfl (hMulHi (ti, ti, ()) mem _ X fun sqHi hSqHi => ?_)
      refine head_wp_call rfl (hDivHi (sqHi, denLo, ()) mem _ X fun qHi hQHi => ?_)
      refine head_wp_call rfl (hAddHi (conjHi, qHi, ()) mem _ X fun conjNew hAdd => ?_)
      refine hAfterConj conjNew fun hCNFin => ?_
      obtain ⟨_, hqF, hAddLe⟩ := hAdd hCNFin
      obtain ⟨hsqF, _, _, hqLe⟩ := hQHi hqF
      have hsqLe := (hSqHi hsqF).2.2
      have hpt : pwqPointConj (ch.wPos iF) (ch.wNeg iF) (f64ValRat ti) ≤ f64ValRat qHi :=
        iv64_pwq_point_conj_hi_sound (hVal.hwPosFin iF).2.2 (hVal.hwNegFin iF).2.2
          ti sqHi denLo qHi
          (fun _ _ => ⟨hsqLe, hDenPos, hDenLe, hqLe⟩)
          (fun hneg _ => False.elim (Rat.not_lt.mpr (Rat.le_of_lt htiPos) hneg))
          (fun hz => by
            rcases hz with h0 | ⟨_, hw0⟩ | ⟨hneg, _⟩
            · exact False.elim (Rat.lt_irrefl (h0 ▸ htiPos))
            · exact False.elim (Rat.lt_irrefl (hw0 ▸ hwpPos))
            · exact False.elim (Rat.not_lt.mpr (Rat.le_of_lt htiPos) hneg))
      rw [pwq_finSum_lt_step hiLt, ← htiEq]
      exact pwq_r_tr (pwq_r_add_le hSumLe hpt) hAddLe
    · have htiLe0 : f64ValRat ti ≤ 0 := pwq_f64_gt_zero_false_le htiF hNotGt0
      refine pwq_wp_group_t (ts := [f64]) fun Jc2 hJc2 => ?_
      have hAfterConj2 : ∀ (conjNew : BitVec 64),
          (f64IsFinite conjNew = true →
            finSum (fun k : Fin P.n => if k.val < iBV.toNat + 1 then
              pwqPointConj (ch.wPos k) (ch.wNeg k) (f64ValRat (thWs.getD k.val 0#64)) else 0) ≤
              f64ValRat conjNew) →
          Jc2 (conjNew, ()) mem := fun conjNew hStep =>
        hJc2 (conjNew, ()) mem (hAfterConj conjNew hStep)
      fsteps_straight
      refine pwq_wp_jnz_split (fun hLt0 => ?_) (fun hNotLt0 => ?_)
      · have htiNeg : f64ValRat ti < 0 := pwq_f64_lt_zero_of_cmp htiF hLt0
        fsteps_straight
        refine wp_prob_ld_i64 5 ps.pWNeg hmR rfl (by decide) rfl ?_
        fsteps_straight
        obtain ⟨Rwn, hRwn⟩ := pwqProb_pull_wNeg hmR
        refine head_wp_load rfl (pwq_loadVal_f64_bv (hVal.hwNegL.symm ▸ hiLt) hRwn) ?_
        let wnB := pb.wNegWs[iBV.toNat]'(hVal.hwNegL.symm ▸ hiLt)
        have hwnEq : wnB = pb.wNegWs.getD iF.val 0#64 := getElem_eq_getD _ 0#64 _ rfl
        have ⟨hwnF, hwnVal, _⟩ := hVal.hwNegFin iF
        rw [← hwnEq] at hwnF hwnVal
        fsteps_straight
        refine pwq_wp_jnz_split (fun hwnGt0 => ?_) (fun _ => wp_df_st_err 4#64 hmR hErr4)
        have hwnPos : 0 < ch.wNeg iF := hwnVal ▸ pwq_f64_gt_zero_of_cmp hwnF hwnGt0
        refine head_wp_call rfl (hMulLo (0x4000000000000000#64, wnB,
          ()) mem _ X fun denLo hDenLo => ?_)
        refine pwq_wp_group_unit fun Je5 hJe5 => ?_
        have hE5 : Je5 () mem := hJe5 mem (wp_df_st_err 5#64 hmR hErr5)
        fsteps_straight
        refine pwq_wp_jnz_split (fun hDenFinB => ?_) (fun _ => hE5)
        fsteps_straight
        refine pwq_wp_jnz_split (fun hDenGt0 => ?_) (fun _ => hE5)
        have hDenF : f64IsFinite denLo = true :=
          (f64IsFinite_iff_expMask denLo).mpr (bne_iff_ne.mp hDenFinB)
        have hDenPos : 0 < f64ValRat denLo := pwq_f64_gt_zero_of_cmp hDenF hDenGt0
        have hDenLe : f64ValRat denLo ≤ 2 * ch.wNeg iF := by
          have h := (hDenLo hDenF).2.2; rwa [f64ValRat_two, hwnVal] at h
        refine head_wp_call rfl (hMulHi (ti, ti, ()) mem _ X fun sqHi hSqHi => ?_)
        refine head_wp_call rfl (hDivHi (sqHi, denLo, ()) mem _ X fun qHi hQHi => ?_)
        refine head_wp_call rfl (hAddHi (conjHi, qHi, ()) mem _ X fun conjNew hAdd => ?_)
        refine hAfterConj2 conjNew fun hCNFin => ?_
        obtain ⟨_, hqF, hAddLe⟩ := hAdd hCNFin
        obtain ⟨hsqF, _, _, hqLe⟩ := hQHi hqF
        have hsqLe := (hSqHi hsqF).2.2
        have hpt : pwqPointConj (ch.wPos iF) (ch.wNeg iF) (f64ValRat ti) ≤ f64ValRat qHi :=
          iv64_pwq_point_conj_hi_sound (hVal.hwPosFin iF).2.2 (hVal.hwNegFin iF).2.2
            ti sqHi denLo qHi
            (fun hpos _ => False.elim (Rat.not_lt.mpr (Rat.le_of_lt htiNeg) hpos))
            (fun _ _ => ⟨hsqLe, hDenPos, hDenLe, hqLe⟩)
            (fun hz => by
              rcases hz with h0 | ⟨hpos, _⟩ | ⟨_, hw0⟩
              · exact False.elim (Rat.lt_irrefl (h0 ▸ htiNeg))
              · exact False.elim (Rat.not_lt.mpr (Rat.le_of_lt htiNeg) hpos)
              · exact False.elim (Rat.lt_irrefl (hw0 ▸ hwnPos)))
        rw [pwq_finSum_lt_step hiLt, ← htiEq]
        exact pwq_r_tr (pwq_r_add_le hSumLe hpt) hAddLe
      · have hti0 : f64ValRat ti = 0 :=
          Rat.le_antisymm htiLe0 (pwq_f64_lt_zero_false_ge htiF hNotLt0)
        refine hAfterConj2 conjHi fun _ => ?_
        rw [pwq_finSum_lt_step hiLt, ← htiEq, hti0]
        have hpt0 : pwqPointConj (ch.wPos iF) (ch.wNeg iF) 0 = 0 := by unfold pwqPointConj; simp
        rwa [hpt0, Rat.add_zero]
  · have hiEq : iBV.toNat = P.n :=
      Nat.le_antisymm hiLe (Nat.le_of_not_lt (hnEq ▸ pwq_ult_false_not_lt hiNot))
    rw [hiEq] at hThSo hSumLe; rw [pwq_finSum_lt_full] at hSumLe
    exact df_tail_wp hSubLo hMulHi hSqrtHi hDot hNorm hmR hThRo hVal hthL hCs
      (fun k => hThSo k k.isLt) hSumLe hQ

/-! ## 2. Function 11: `pwq1_eval_dual_top_wp` -/

private theorem ev_pack_state {probPtr stPtr topPtr : BitVec 64}
    {ps : BwenPwqProbStruct} {pb : PwqProbBufs} {st0 st : BwenPwqStateStruct} {sb0 : PwqBufs}
    {p : Nat} {cnOk : List (BitVec 8)} {cnHi clg mmax mcnt cj dhp : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hPt : PwqPtEq st st0) (hSaL : sb0.stackAssignBs.length = st0.maxDepth.toNat * bwenAlign8 p)
    (hspm1 : (st0.sp - 1#64).toNat = st0.sp.toNat - 1)
    (hspM1Lt : st0.sp.toNat - 1 < st0.maxDepth.toNat)
    (hStrEq : st0.stride.toNat =
        bwenAlign8 p) (hProdLt : st0.maxDepth.toNat * bwenAlign8 p < 2 ^ 40)
    (htopPtr : topPtr = st0.pStackAssign + (st0.sp - 1#64) * st0.stride)
    (hm : EvMem probPtr stPtr topPtr ps pb st0 st
      ((sb0.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 p)).take (bwenAlign8 p))
      cnOk cnHi clg mmax mcnt cj dhp
      (Shield (array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
        array64 st0.pWork2n sb0.w2nWs ⋆
        (array (t := i8) st0.pStackAssign (sb0.stackAssignBs.take ((st0.sp.toNat -
            1) * bwenAlign8 p)) ⋆
         array (t := i8) (st0.pStackAssign + BitVec.ofNat 64 ((st0.sp.toNat - 1) * bwenAlign8 p +
           bwenAlign8 p))
           (sb0.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 p + bwenAlign8 p))) ⋆
        array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTmpBeta sb0.tmpBetaWs) ⋆ R) m) :
    (PwqProbMem probPtr ps pb ⋆
      PwqStateMem stPtr st
        { sb0 with colNormHiWs := cnHi, colNormOkBs := cnOk, clGWs := clg,
                   mpMaxWs := mmax, mpCntWs := mcnt, cjWs := cj, dhpWs := dhp } ⋆ R) m := by
  unfold PwqStateMem
  rw [hPt.1, hPt.2.1, hPt.2.2.1, hPt.2.2.2.1, hPt.2.2.2.2.1, hPt.2.2.2.2.2.1, hPt.2.2.2.2.2.2.1,
    hPt.2.2.2.2.2.2.2.1, hPt.2.2.2.2.2.2.2.2.1, hPt.2.2.2.2.2.2.2.2.2.1,
    hPt.2.2.2.2.2.2.2.2.2.2.1, hPt.2.2.2.2.2.2.2.2.2.2.2.1, hPt.2.2.2.2.2.2.2.2.2.2.2.2.1]
  rw [pwq_array_i8_row_split (rBV := st0.sp - 1#64) (sBV := st0.stride)
    hSaL (hspm1.symm ▸ hspM1Lt) hStrEq hProdLt, hspm1, ← htopPtr]
  unfold EvMem Shield at hm; simp only [sep_assoc] at hm ⊢
  -- Reorder the 11 heap components into `PwqStateMem` order
  have h1 := hm
  repeat (first
    | rw [pwq_sep_lc (array (t := i8) topPtr _) (array64 st0.pPoolPHi _)] at h1
    | rw [pwq_sep_lc (array64 st0.pColNormHi _) (array64 st0.pPoolPHi _)] at h1
    | rw [pwq_sep_lc (array (t := i8) st0.pColNormOk _) (array64 st0.pPoolPHi _)] at h1
    | rw [pwq_sep_lc (array64 st0.pClG _) (array64 st0.pPoolPHi _)] at h1
    | rw [pwq_sep_lc (array64 st0.pMpMax _) (array64 st0.pPoolPHi _)] at h1
    | rw [pwq_sep_lc (array64 st0.pMpCnt _) (array64 st0.pPoolPHi _)] at h1
    | rw [pwq_sep_lc (array64 st0.pCjBuf _) (array64 st0.pPoolPHi _)] at h1
    | rw [pwq_sep_lc (array64 st0.pDhpBuf _) (array64 st0.pPoolPHi _)] at h1
    | rw [pwq_sep_lc (array (t := i8) topPtr _) (array64 st0.pPoolBeta _)] at h1
    | rw [pwq_sep_lc (array64 st0.pColNormHi _) (array64 st0.pPoolBeta _)] at h1
    | rw [pwq_sep_lc (array (t := i8) st0.pColNormOk _) (array64 st0.pPoolBeta _)] at h1
    | rw [pwq_sep_lc (array64 st0.pClG _) (array64 st0.pPoolBeta _)] at h1
    | rw [pwq_sep_lc (array64 st0.pMpMax _) (array64 st0.pPoolBeta _)] at h1
    | rw [pwq_sep_lc (array64 st0.pMpCnt _) (array64 st0.pPoolBeta _)] at h1
    | rw [pwq_sep_lc (array64 st0.pCjBuf _) (array64 st0.pPoolBeta _)] at h1
    | rw [pwq_sep_lc (array64 st0.pDhpBuf _) (array64 st0.pPoolBeta _)] at h1
    | rw [pwq_sep_lc (array (t := i8) topPtr _) (array64 st0.pWork2n _)] at h1
    | rw [pwq_sep_lc (array64 st0.pColNormHi _) (array64 st0.pWork2n _)] at h1
    | rw [pwq_sep_lc (array (t := i8) st0.pColNormOk _) (array64 st0.pWork2n _)] at h1
    | rw [pwq_sep_lc (array64 st0.pClG _) (array64 st0.pWork2n _)] at h1
    | rw [pwq_sep_lc (array64 st0.pMpMax _) (array64 st0.pWork2n _)] at h1
    | rw [pwq_sep_lc (array64 st0.pMpCnt _) (array64 st0.pWork2n _)] at h1
    | rw [pwq_sep_lc (array64 st0.pCjBuf _) (array64 st0.pWork2n _)] at h1
    | rw [pwq_sep_lc (array64 st0.pDhpBuf _) (array64 st0.pWork2n _)] at h1
    | rw [pwq_sep_lc (array (t := i8) topPtr _) (array64 st0.pColNormHi _)] at h1
    | rw [pwq_sep_lc (array (t := i8) topPtr _) (array (t := i8) st0.pColNormOk _)] at h1
    | rw [pwq_sep_lc (array64 st0.pClG _) (array (t := i8) st0.pStackAssign _)] at h1
    | rw [pwq_sep_lc (array64 st0.pMpMax _) (array (t := i8) st0.pStackAssign _)] at h1
    | rw [pwq_sep_lc (array64 st0.pMpCnt _) (array (t := i8) st0.pStackAssign _)] at h1
    | rw [pwq_sep_lc (array64 st0.pCjBuf _) (array (t := i8) st0.pStackAssign _)] at h1
    | rw [pwq_sep_lc (array64 st0.pDhpBuf _) (array (t := i8) st0.pStackAssign _)] at h1
    | rw [pwq_sep_lc (array64 st0.pClG _) (array (t := i8) (st0.pStackAssign + _) _)] at h1
    | rw [pwq_sep_lc (array64 st0.pMpMax _) (array (t := i8) (st0.pStackAssign + _) _)] at h1
    | rw [pwq_sep_lc (array64 st0.pMpCnt _) (array (t := i8) (st0.pStackAssign + _) _)] at h1
    | rw [pwq_sep_lc (array64 st0.pCjBuf _) (array (t := i8) (st0.pStackAssign + _) _)] at h1
    | rw [pwq_sep_lc (array64 st0.pDhpBuf _) (array (t := i8) (st0.pStackAssign + _) _)] at h1
    | rw [pwq_sep_lc (array64 st0.pClG _) (array64 st0.pStackMm _)] at h1
    | rw [pwq_sep_lc (array64 st0.pMpMax _) (array64 st0.pStackMm _)] at h1
    | rw [pwq_sep_lc (array64 st0.pMpCnt _) (array64 st0.pStackMm _)] at h1
    | rw [pwq_sep_lc (array64 st0.pCjBuf _) (array64 st0.pStackMm _)] at h1
    | rw [pwq_sep_lc (array64 st0.pDhpBuf _) (array64 st0.pStackMm _)] at h1)
  exact h1

private theorem ev_unpack_state {probPtr stPtr topPtr : BitVec 64}
    {ps : BwenPwqProbStruct} {pb : PwqProbBufs} {st0 st : BwenPwqStateStruct} {sb0 : PwqBufs}
    {p : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hPt : PwqPtEq st st0) (hSaL : sb0.stackAssignBs.length = st0.maxDepth.toNat * bwenAlign8 p)
    (hspm1 : (st0.sp - 1#64).toNat = st0.sp.toNat - 1)
    (hspM1Lt : st0.sp.toNat - 1 < st0.maxDepth.toNat)
    (hStrEq : st0.stride.toNat =
        bwenAlign8 p) (hProdLt : st0.maxDepth.toNat * bwenAlign8 p < 2 ^ 40)
    (htopPtr : topPtr = st0.pStackAssign + (st0.sp - 1#64) * st0.stride)
    (hm : (PwqProbMem probPtr ps pb ⋆ PwqStateMem stPtr st sb0 ⋆ R) m) :
    EvMem probPtr stPtr topPtr ps pb st0 st
      ((sb0.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 p)).take (bwenAlign8 p))
      sb0.colNormOkBs sb0.colNormHiWs sb0.clGWs sb0.mpMaxWs sb0.mpCntWs sb0.cjWs sb0.dhpWs
      (Shield (array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
        array64 st0.pWork2n sb0.w2nWs ⋆
        (array (t := i8) st0.pStackAssign (sb0.stackAssignBs.take ((st0.sp.toNat -
            1) * bwenAlign8 p)) ⋆
         array (t := i8) (st0.pStackAssign + BitVec.ofNat 64 ((st0.sp.toNat - 1) * bwenAlign8 p +
           bwenAlign8 p))
           (sb0.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 p + bwenAlign8 p))) ⋆
        array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTmpBeta sb0.tmpBetaWs) ⋆ R) m := by
  unfold PwqStateMem at hm
  rw [hPt.1, hPt.2.1, hPt.2.2.1, hPt.2.2.2.1, hPt.2.2.2.2.1, hPt.2.2.2.2.2.1, hPt.2.2.2.2.2.2.1,
    hPt.2.2.2.2.2.2.2.1, hPt.2.2.2.2.2.2.2.2.1, hPt.2.2.2.2.2.2.2.2.2.1,
    hPt.2.2.2.2.2.2.2.2.2.2.1, hPt.2.2.2.2.2.2.2.2.2.2.2.1, hPt.2.2.2.2.2.2.2.2.2.2.2.2.1] at hm
  rw [pwq_array_i8_row_split (rBV := st0.sp - 1#64) (sBV := st0.stride)
    hSaL (hspm1.symm ▸ hspM1Lt) hStrEq hProdLt, hspm1, ← htopPtr] at hm
  unfold EvMem Shield; simp only [sep_assoc] at hm ⊢
  have h1 := hm
  repeat (first
    | rw [pwq_sep_lc (array (t := i8) st0.pColNormOk _) (array (t := i8) topPtr _)] at h1
    | rw [pwq_sep_lc (array64 st0.pColNormHi _) (array (t := i8) topPtr _)] at h1
    | rw [pwq_sep_lc (array64 st0.pWork2n _) (array (t := i8) topPtr _)] at h1
    | rw [pwq_sep_lc (array64 st0.pPoolBeta _) (array (t := i8) topPtr _)] at h1
    | rw [pwq_sep_lc (array64 st0.pPoolPHi _) (array (t := i8) topPtr _)] at h1
    | rw [pwq_sep_lc (array64 st0.pWork2n _) (array64 st0.pColNormHi _)] at h1
    | rw [pwq_sep_lc (array64 st0.pPoolBeta _) (array64 st0.pColNormHi _)] at h1
    | rw [pwq_sep_lc (array64 st0.pPoolPHi _) (array64 st0.pColNormHi _)] at h1
    | rw [pwq_sep_lc (array64 st0.pWork2n _) (array (t := i8) st0.pColNormOk _)] at h1
    | rw [pwq_sep_lc (array64 st0.pPoolBeta _) (array (t := i8) st0.pColNormOk _)] at h1
    | rw [pwq_sep_lc (array64 st0.pPoolPHi _) (array (t := i8) st0.pColNormOk _)] at h1
    | rw [pwq_sep_lc (array64 st0.pStackMm _) (array64 st0.pClG _)] at h1
    | rw [pwq_sep_lc (array (t := i8) (st0.pStackAssign + _) _) (array64 st0.pClG _)] at h1
    | rw [pwq_sep_lc (array (t := i8) st0.pStackAssign _) (array64 st0.pClG _)] at h1
    | rw [pwq_sep_lc (array64 st0.pWork2n _) (array64 st0.pClG _)] at h1
    | rw [pwq_sep_lc (array64 st0.pPoolBeta _) (array64 st0.pClG _)] at h1
    | rw [pwq_sep_lc (array64 st0.pPoolPHi _) (array64 st0.pClG _)] at h1
    | rw [pwq_sep_lc (array64 st0.pStackMm _) (array64 st0.pMpMax _)] at h1
    | rw [pwq_sep_lc (array (t := i8) (st0.pStackAssign + _) _) (array64 st0.pMpMax _)] at h1
    | rw [pwq_sep_lc (array (t := i8) st0.pStackAssign _) (array64 st0.pMpMax _)] at h1
    | rw [pwq_sep_lc (array64 st0.pWork2n _) (array64 st0.pMpMax _)] at h1
    | rw [pwq_sep_lc (array64 st0.pPoolBeta _) (array64 st0.pMpMax _)] at h1
    | rw [pwq_sep_lc (array64 st0.pPoolPHi _) (array64 st0.pMpMax _)] at h1
    | rw [pwq_sep_lc (array64 st0.pStackMm _) (array64 st0.pMpCnt _)] at h1
    | rw [pwq_sep_lc (array (t := i8) (st0.pStackAssign + _) _) (array64 st0.pMpCnt _)] at h1
    | rw [pwq_sep_lc (array (t := i8) st0.pStackAssign _) (array64 st0.pMpCnt _)] at h1
    | rw [pwq_sep_lc (array64 st0.pWork2n _) (array64 st0.pMpCnt _)] at h1
    | rw [pwq_sep_lc (array64 st0.pPoolBeta _) (array64 st0.pMpCnt _)] at h1
    | rw [pwq_sep_lc (array64 st0.pPoolPHi _) (array64 st0.pMpCnt _)] at h1
    | rw [pwq_sep_lc (array64 st0.pStackMm _) (array64 st0.pCjBuf _)] at h1
    | rw [pwq_sep_lc (array (t := i8) (st0.pStackAssign + _) _) (array64 st0.pCjBuf _)] at h1
    | rw [pwq_sep_lc (array (t := i8) st0.pStackAssign _) (array64 st0.pCjBuf _)] at h1
    | rw [pwq_sep_lc (array64 st0.pWork2n _) (array64 st0.pCjBuf _)] at h1
    | rw [pwq_sep_lc (array64 st0.pPoolBeta _) (array64 st0.pCjBuf _)] at h1
    | rw [pwq_sep_lc (array64 st0.pPoolPHi _) (array64 st0.pCjBuf _)] at h1
    | rw [pwq_sep_lc (array64 st0.pStackMm _) (array64 st0.pDhpBuf _)] at h1
    | rw [pwq_sep_lc (array (t := i8) (st0.pStackAssign + _) _) (array64 st0.pDhpBuf _)] at h1
    | rw [pwq_sep_lc (array (t := i8) st0.pStackAssign _) (array64 st0.pDhpBuf _)] at h1
    | rw [pwq_sep_lc (array64 st0.pWork2n _) (array64 st0.pDhpBuf _)] at h1
    | rw [pwq_sep_lc (array64 st0.pPoolBeta _) (array64 st0.pDhpBuf _)] at h1
    | rw [pwq_sep_lc (array64 st0.pPoolPHi _) (array64 st0.pDhpBuf _)] at h1)
  exact h1

private theorem ev_dlo_combine {dLo lhs fb fl bn ch fit lam1 mpNeg muK cSum : Rat}
    (hdLo : dLo ≤ lhs - ch) (hLhs : lhs ≤ fit + fb) (hFb : fb ≤ fl + bn)
    (hfl : fl ≤ lam1) (hbn : bn ≤ mpNeg) (hch : muK + cSum ≤ ch) :
    dLo ≤ fit - muK + lam1 + mpNeg - cSum := by
  have h1 : lhs ≤ fit + (lam1 + mpNeg) :=
    pwq_r_tr hLhs (pwq_r_al (pwq_r_tr hFb (pwq_r_add_le hfl hbn)))
  have h2 := pwq_r_tr hdLo (pwq_r_sub_le h1 hch)
  have heq : fit + (lam1 + mpNeg) - (muK + cSum) = fit - muK + lam1 + mpNeg - cSum := by
    simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl
  rwa [heq] at h2

/-! ### Sliced Phase 5 (`ev_final_wp`) & Phase 4 (`ev_mp_wp`) for `pwq1_eval_dual_top` -/

private theorem ev_final_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec) (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    {probPtr stPtr topPtr muB fixLam0 conjHi bonusLo : BitVec 64}
    {ps : BwenPwqProbStruct} {pb : PwqProbBufs} {P : UnifiedProb} {ch : PwqChannels P.n}
    {lam0 : RVec P.p} {compId : Fin P.p → Nat} {nd : PwqNode P.p}
    {thWs cnHi clg mmax mcnt cj dhp : List (BitVec 64)} {topR cnOk : List (BitVec 8)}
    {st0 st1 : BwenPwqStateStruct} {Rest : Mem 64 → Prop} {m : Mem 64}
    (hPt1 : PwqPtEq st1 st0) (hPl1 : st1.poolLen = st0.poolLen) (hSp1 : st1.sp = st0.sp)
    (hPos1 : st1.curPos = st0.curPos) (hLv1 : st1.leavesChecked = st0.leavesChecked)
    (hMin1 : st1.minDLo = st0.minDLo)
    (hL1 : cnHi.length = P.p) (hL2 : cnOk.length = bwenAlign8 P.p) (hL3 : clg.length = P.p)
    (hL4 : mmax.length = 64) (hL5 : mcnt.length = 64) (hL6 : cj.length = P.p)
    (hL7 : dhp.length = P.p)
    (hMuF : f64IsFinite muB = true) (hMuNN : 0 ≤ f64ValRat muB)
    (hFitF : f64IsFinite st1.curDualFit = true)
    (hThOk : ∀ i : Fin P.n, f64IsFinite (thWs.getD i.val 0#64) = true ∧
      pwqDualFeas (ch.dLo i) (ch.dHi i) (f64ValRat (thWs.getD i.val 0#64)))
    (hFitLe : f64ValRat st1.curDualFit ≤
      pwqDataFitDual P.y ch (fun i => f64ValRat (thWs.getD i.val 0#64)))
    (hk1Le : finCount (fun k : Fin P.p => nd.raw k == 2#8) ≤ st0.cardK.toNat)
    (hCok : ∀ j : Fin P.p, nd.raw j ≠ 1#8 →
      f64IsFinite (cj.getD j.val 0#64) = true ∧
      ∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z → z ≠ 0 →
        (pwq1HasMinEff st0.flags = true → f64ValRat st0.deltaMin ≤ z.abs) →
        P.xtVec (fun i => f64ValRat (thWs.getD i.val 0#64)) j * z ≤
          P.penCoord j z + f64ValRat (cj.getD j.val 0#64))
    (hDok : ∀ j : Fin P.p, nd.raw j = 0#8 →
      f64IsFinite (dhp.getD j.val 0#64) = true ∧ 0 ≤ f64ValRat (dhp.getD j.val 0#64) ∧
      f64ValRat (cj.getD j.val 0#64) - lam0 j - f64ValRat muB ≤ f64ValRat (dhp.getD j.val 0#64))
    (hMpok : ∀ g : Fin 64, (((nd.mm >>> g.val) &&& 1#64) == 1#64) = true →
      0 < (mcnt.getD g.val 0#64).toNat ∧ f64IsFinite (mmax.getD g.val 0#64) = true ∧
      ∀ j : Fin P.p, nd.raw j = BitVec.ofNat 8 (3 + g.val) →
        f64ValRat (cj.getD j.val 0#64) - lam0 j ≤ f64ValRat (mmax.getD g.val 0#64))
    (hClok : pwq1HasCompDist st0.flags = true → ∀ c : Nat, c < st0.nComps.toNat →
      f64IsFinite (clg.getD c 0#64) = true ∧ 0 ≤ f64ValRat (clg.getD c 0#64) ∧
      ∀ j : Fin P.p, compId j = c → nd.raw j = 0#8 →
        f64ValRat (dhp.getD j.val 0#64) ≤ f64ValRat (clg.getD c 0#64))
    (hFlLe : f64ValRat fixLam0 ≤ finSum (fun j : Fin P.p => if nd.raw j = 2#8 then lam0 j else 0))
    (hBnLe : f64IsFinite bonusLo = true →
      f64ValRat bonusLo ≤ finSum (fun g : Fin 64 =>
        if (((nd.mm >>> g.val) &&& 1#64) == 1#64) then
          max 0 (f64ValRat muB - f64ValRat (mmax.getD g.val 0#64)) else 0))
    (hChGe : f64IsFinite conjHi = true →
      ((st0.cardK.toNat - finCount (fun k : Fin P.p => nd.raw k == 2#8) : Nat) : Rat) *
          f64ValRat muB +
        (if pwq1HasCompDist st0.flags then
          finSum (fun j : Fin P.p => if nd.raw j = 2#8 then f64ValRat (cj.getD j.val 0#64) else 0) +
          finSum (fun c : Fin st0.nComps.toNat => f64ValRat (clg.getD c.val 0#64)) +
          finSum (fun g : Fin 64 =>
            if (((nd.mm >>> g.val) &&& 1#64) == 1#64) then
              max 0 (f64ValRat (mmax.getD g.val 0#64) - f64ValRat muB) else 0)
        else
          finSum (fun j : Fin P.p =>
            if nd.raw j = 1#8 then 0
            else if nd.raw j = 2#8 then f64ValRat (cj.getD j.val 0#64)
            else if nd.raw j = 0#8 then f64ValRat (dhp.getD j.val 0#64)
            else max 0 (f64ValRat (cj.getD j.val 0#64) - lam0 j - f64ValRat muB))) ≤
        f64ValRat conjHi)
    (hm : EvMem probPtr stPtr topPtr ps pb st0 st1 topR cnOk cnHi clg mmax mcnt cj dhp Rest m)
    (hErr : EvErrQ P probPtr stPtr topPtr ps pb st0 topR Rest Q)
    (hOk : ∀ (dLoBit : BitVec 64) (m' : Mem 64),
      EvMem probPtr stPtr topPtr ps pb st0
        { st1 with cert := { st1.cert with D_lo := dLoBit } }
        topR cnOk cnHi clg mmax mcnt cj dhp Rest m' →
      PwqEvalDualTopPost P ch lam0 st0.flags st0.nComps.toNat st0.cardK.toNat
        (f64ValRat st0.deltaMin) compId nd thWs muB st1.curDualFit dLoBit clg mmax mcnt cj dhp →
      Q (true, ()) m') :
    wp Γ Q X (evFinalSlice stPtr fixLam0 conjHi bonusLo) m := by
  unfold evFinalSlice
  fsteps_straight
  refine wp_st_ld_f64 36 st1.curDualFit (sep_ev2.mp hm) rfl (by decide) rfl ?_
  refine head_wp_call rfl (hAddLo (fixLam0, bonusLo, ()) m _ X fun fb hFb => ?_)
  refine head_wp_call rfl (hAddLo (st1.curDualFit, fb, ()) m _ X fun lhs hLhs => ?_)
  refine head_wp_call rfl (hSubLo (lhs, conjHi, ()) m _ X fun dLo hDlo => ?_)
  fsteps_straight
  refine pwq_wp_jnz_split (fun hDloFinB => ?_) (fun _ =>
    ev_err_ret 5#64 hPt1 hPl1 hSp1 hPos1 hLv1 hMin1 hL1 hL2 hL3 hL4 hL5 hL6 hL7 hm hErr)
  have hDloF : f64IsFinite dLo = true :=
    (f64IsFinite_iff_expMask dLo).mpr (bne_iff_ne.mp hDloFinB)
  obtain ⟨hLhsF, hChF, hDloLe⟩ := hDlo hDloF
  obtain ⟨_, hFbF, hLhsLe⟩ := hLhs hLhsF
  obtain ⟨_, hBnF, hFbLe⟩ := hFb hFbF
  fsteps_straight
  have hm2 := sep_ev2.mp hm
  have hs := pwqSt_st_f64 1 dLo hm2 (by decide)
    { st1 with cert := { st1.cert with D_lo := dLo } } rfl
  refine head_wp_store (val := dLo) (addr := stPtr + 8#64) rfl rfl hs fun m' hm' => ?_
  refine head_wp_ret rfl (hOk dLo m' (sep_ev2.mpr hm') ?_)
  exact ⟨hMuF, hMuNN, hFitF, hDloF, hThOk, hFitLe, hk1Le, hCok, hDok, hMpok, hClok,
    ev_dlo_combine hDloLe hLhsLe hFbLe hFlLe (hBnLe hBnF) (hChGe hChF)⟩

private def evMpBnSum (mm : BitVec 64) (mu : Rat) (mmax : List (BitVec 64)) (lim : Nat) : Rat :=
  finSum (fun g : Fin 64 => if g.val < lim then
    (if (((mm >>> g.val) &&& 1#64) == 1#64) then
      max 0 (mu - f64ValRat (mmax.getD g.val 0#64)) else 0) else 0)

private def evMpChSum (mm : BitVec 64) (mu : Rat) (mmax : List (BitVec 64)) (lim : Nat) : Rat :=
  finSum (fun g : Fin 64 => if g.val < lim then
    (if (((mm >>> g.val) &&& 1#64) == 1#64) then
      max 0 (f64ValRat (mmax.getD g.val 0#64) - mu) else 0) else 0)

private theorem evMpBnSum_zero (mm : BitVec 64) (mu : Rat) (mmax : List (BitVec 64)) :
    evMpBnSum mm mu mmax 0 = 0 := pwq_finSum_lt_zero _

private theorem evMpChSum_zero (mm : BitVec 64) (mu : Rat) (mmax : List (BitVec 64)) :
    evMpChSum mm mu mmax 0 = 0 := pwq_finSum_lt_zero _

private theorem evMpBnSum_step {mm : BitVec 64} {mu : Rat} {mmax : List (BitVec 64)} {k : Nat}
    (hk : k < 64) :
    evMpBnSum mm mu mmax (k + 1) = evMpBnSum mm mu mmax k +
      (if (((mm >>> k) &&& 1#64) == 1#64) then
        max 0 (mu - f64ValRat (mmax.getD k 0#64)) else 0) :=
  pwq_finSum_lt_step hk _

private theorem evMpChSum_step {mm : BitVec 64} {mu : Rat} {mmax : List (BitVec 64)} {k : Nat}
    (hk : k < 64) :
    evMpChSum mm mu mmax (k + 1) = evMpChSum mm mu mmax k +
      (if (((mm >>> k) &&& 1#64) == 1#64) then
        max 0 (f64ValRat (mmax.getD k 0#64) - mu) else 0) :=
  pwq_finSum_lt_step hk _

private theorem evMpBnSum_full (mm : BitVec 64) (mu : Rat) (mmax : List (BitVec 64)) :
    evMpBnSum mm mu mmax 64 = finSum (fun g : Fin 64 =>
      if (((mm >>> g.val) &&& 1#64) == 1#64) then
        max 0 (mu - f64ValRat (mmax.getD g.val 0#64)) else 0) :=
  pwq_finSum_lt_full _

private theorem evMpChSum_full (mm : BitVec 64) (mu : Rat) (mmax : List (BitVec 64)) :
    evMpChSum mm mu mmax 64 = finSum (fun g : Fin 64 =>
      if (((mm >>> g.val) &&& 1#64) == 1#64) then
        max 0 (f64ValRat (mmax.getD g.val 0#64) - mu) else 0) :=
  pwq_finSum_lt_full _

private theorem ev_mp_active_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec) (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec) (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    {probPtr stPtr topPtr muB chB bnB gBV : BitVec 64} {compDB : Bool}
    {ps : BwenPwqProbStruct} {pb : PwqProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {nd : PwqNode P.p} {cnHi clg mmax mcnt cj dhp : List (BitVec 64)} {topR cnOk : List (BitVec 8)}
    {st0 st1 : BwenPwqStateStruct} {Rest : Mem 64 → Prop} {m : Mem 64} {Jstep : Cont [f64, f64]}
    (hPt1 : PwqPtEq st1 st0) (hPl1 : st1.poolLen = st0.poolLen) (hSp1 : st1.sp = st0.sp)
    (hPos1 : st1.curPos = st0.curPos) (hLv1 : st1.leavesChecked = st0.leavesChecked)
    (hMin1 : st1.minDLo = st0.minDLo)
    (hL1 : cnHi.length = P.p) (hL2 : cnOk.length = bwenAlign8 P.p) (hL3 : clg.length = P.p)
    (hL4 : mmax.length = 64) (hL5 : mcnt.length = 64) (hL6 : cj.length = P.p)
    (hL7 : dhp.length = P.p) (hCompD : compDB = pwq1HasCompDist st0.flags)
    (hMuF : f64IsFinite muB = true) (hgLt : gBV.toNat < 64)
    (hBit1 : (((nd.mm >>> gBV.toNat) &&& 1#64) == 1#64) = true)
    (hMpScanG : 0 < (mcnt.getD gBV.toNat 0#64).toNat →
      f64IsFinite (mmax.getD gBV.toNat 0#64) = true ∧
      ∀ j : Fin P.p, nd.raw j = BitVec.ofNat 8 (3 + gBV.toNat) →
        f64ValRat (cj.getD j.val 0#64) - lam0 j ≤ f64ValRat (mmax.getD gBV.toNat 0#64))
    (hBaseCh : Rat)
    (hBnSo : f64IsFinite bnB = true →
        f64ValRat bnB ≤ evMpBnSum nd.mm (f64ValRat muB) mmax gBV.toNat)
    (hChSo : f64IsFinite chB = true →
      hBaseCh + (if pwq1HasCompDist st0.flags then
        evMpChSum nd.mm (f64ValRat muB) mmax gBV.toNat else 0) ≤ f64ValRat chB)
    (hm : EvMem probPtr stPtr topPtr ps pb st0 st1 topR cnOk cnHi clg mmax mcnt cj dhp Rest m)
    (hErr : EvErrQ P probPtr stPtr topPtr ps pb st0 topR Rest Q)
    (hJstep : ∀ (chN bnN : BitVec 64),
      0 < (mcnt.getD gBV.toNat 0#64).toNat → f64IsFinite (mmax.getD gBV.toNat 0#64) = true →
      (∀ j : Fin P.p, nd.raw j = BitVec.ofNat 8 (3 + gBV.toNat) →
        f64ValRat (cj.getD j.val 0#64) - lam0 j ≤ f64ValRat (mmax.getD gBV.toNat 0#64)) →
      (f64IsFinite bnN = true →
        f64ValRat bnN ≤ evMpBnSum nd.mm (f64ValRat muB) mmax (gBV.toNat + 1)) →
      (f64IsFinite chN = true →
        hBaseCh + (if pwq1HasCompDist st0.flags then
          evMpChSum nd.mm (f64ValRat muB) mmax (gBV.toNat + 1) else 0) ≤ f64ValRat chN) →
      Jstep (chN, bnN, ()) m) :
    wp Γ Q X (evMpActiveSlice muB stPtr compDB chB bnB gBV (Jstep, ())) m := by
  unfold evMpActiveSlice
  fsteps_straight
  refine wp_st_ld_i64 16 st1.pMpCnt (sep_ev2.mp hm) rfl (by decide) rfl ?_
  rw [hPt1.2.2.2.2.2.2.2.2.2.1]
  fsteps_straight
  refine head_wp_load rfl (pwq_loadVal_u64_bv (hL5.symm ▸ hgLt) (sep_ev8.mp hm)) ?_
  fsteps_straight
  refine pwq_wp_jnz_split (fun _ =>
    ev_err_ret 8#64 hPt1 hPl1 hSp1 hPos1 hLv1 hMin1 hL1 hL2 hL3 hL4 hL5 hL6 hL7 hm hErr)
    (fun hCntNe0 => ?_)
  have hCntPos : 0 < (mcnt.getD gBV.toNat 0#64).toNat := by
    rw [← getElem_eq_getD mcnt 0#64 (hL5.symm ▸ hgLt) rfl]
    exact pwq_bv_pos_of_ne0 (fun hz => by simp [hz] at hCntNe0)
  obtain ⟨hMgF, hMgBd⟩ := hMpScanG hCntPos
  fsteps_straight
  refine wp_st_ld_i64 15 st1.pMpMax (sep_ev2.mp hm) rfl (by decide) rfl ?_
  rw [hPt1.2.2.2.2.2.2.2.2.1]
  fsteps_straight
  refine head_wp_load rfl (pwq_loadVal_f64_bv (hL4.symm ▸ hgLt) (sep_ev7.mp hm)) ?_
  let mgB := mmax[gBV.toNat]'(hL4.symm ▸ hgLt)
  have hmgEq : mgB = mmax.getD gBV.toNat 0#64 := getElem_eq_getD mmax 0#64 (hL4.symm ▸ hgLt) rfl
  fsteps_straight
  refine pwq_wp_jnz_split (fun _ => ?_) (fun _ =>
    ev_err_ret 5#64 hPt1 hPl1 hSp1 hPos1 hLv1 hMin1 hL1 hL2 hL3 hL4 hL5 hL6 hL7 hm hErr)
  refine pwq_wp_group_t (ts := [f64, f64]) fun Jmg hJmg => ?_
  have hStepMg : ∀ (chN bnN : BitVec 64),
      (f64IsFinite bnN = true →
        f64ValRat bnN ≤ evMpBnSum nd.mm (f64ValRat muB) mmax (gBV.toNat + 1)) →
      (f64IsFinite chN = true →
        hBaseCh + (if pwq1HasCompDist st0.flags then
          evMpChSum nd.mm (f64ValRat muB) mmax (gBV.toNat + 1) else 0) ≤ f64ValRat chN) →
      Jmg (chN, bnN, ()) m := fun chN bnN hB hC =>
    hJmg (chN, bnN, ()) m (hJstep chN bnN hCntPos hMgF hMgBd hB hC)
  fsteps_straight
  refine pwq_wp_jnz_split (fun hMgLtMu => ?_) (fun hMgGeMu => ?_)
  · have hLtR : f64ValRat mgB < f64ValRat muB :=
      (fcmpLeaf_eq_rat_lt (hmgEq ▸ hMgF) hMuF).mp hMgLtMu
    refine head_wp_call rfl (hSubLo (muB, mgB, ()) m _ X fun bg hBg => ?_)
    fsteps_straight
    refine pwq_wp_jnz_split (fun hBgFinB => ?_) (fun _ =>
      ev_err_ret 5#64 hPt1 hPl1 hSp1 hPos1 hLv1 hMin1 hL1 hL2 hL3 hL4 hL5 hL6 hL7 hm hErr)
    have hBgF : f64IsFinite bg = true := (f64IsFinite_iff_expMask bg).mpr (bne_iff_ne.mp hBgFinB)
    have hChSame : f64IsFinite chB = true →
        hBaseCh + (if pwq1HasCompDist st0.flags then
          evMpChSum nd.mm (f64ValRat muB) mmax (gBV.toNat + 1) else 0) ≤ f64ValRat chB :=
      fun hF => by
        by_cases hcd : pwq1HasCompDist st0.flags = true
        · have h0 := hChSo hF; rw [ite_eq_left hcd] at h0 ⊢
          rw [evMpChSum_step hgLt, ite_eq_left hBit1, ← hmgEq,
            pwq_r_max0_eq_zero (pwq_r_sub_np (Rat.le_of_lt hLtR)), Rat.add_zero]
          exact h0
        · have h0 := hChSo hF; rw [ite_eq_right hcd] at h0 ⊢; exact h0
    refine pwq_wp_group_t (ts := [f64]) fun Jbg hJbg => ?_
    fsteps_straight
    refine pwq_wp_jnz_split (fun _ => ?_) (fun _ => ?_)
    · refine head_wp_call rfl (hAddLo (bnB, bg, ()) m _ X fun bnN hBnAdd => ?_)
      refine hJbg (bnN, ()) m (hStepMg chB bnN (fun hBnNF => ?_) hChSame)
      obtain ⟨hBnF, _, hAddLe⟩ := hBnAdd hBnNF
      rw [evMpBnSum_step hgLt, ite_eq_left hBit1, ← hmgEq]
      exact pwq_r_tr hAddLe (pwq_r_add_le (hBnSo hBnF)
        (pwq_r_tr (hBg hBgF).2.2 (pwq_r_max0_ge_r _)))
    · refine hJbg (bnB, ()) m (hStepMg chB bnB (fun hBnF => ?_) hChSame)
      rw [evMpBnSum_step hgLt, ite_eq_left hBit1]
      exact pwq_r_tr (by rw [Rat.add_zero]; exact hBnSo hBnF) (pwq_r_al (pwq_r_max0_ge_l _))
  · have hGeR : f64ValRat muB ≤ f64ValRat mgB :=
      pwq_fcmp_lt_false_ge (hmgEq ▸ hMgF) hMuF hMgGeMu
    have hBnSame : f64IsFinite bnB = true →
        f64ValRat bnB ≤ evMpBnSum nd.mm (f64ValRat muB) mmax (gBV.toNat + 1) := fun hF => by
      rw [evMpBnSum_step hgLt, ite_eq_left hBit1, ← hmgEq,
        pwq_r_max0_eq_zero (pwq_r_sub_np hGeR), Rat.add_zero]
      exact hBnSo hF
    refine pwq_wp_group_t (ts := [f64]) fun Jeg0 hJeg0 => ?_
    refine pwq_wp_jnz_split (fun hCdT => ?_) (fun hCdF => ?_)
    · have hcd : pwq1HasCompDist st0.flags = true := hCompD ▸ hCdT
      fsteps_straight
      refine pwq_wp_jnz_split (fun hMgGtMu => ?_) (fun hMgLeMu => ?_)
      · have hGtR : f64ValRat muB < f64ValRat mgB :=
          (fcmpLeaf_eq_rat_gt (hmgEq ▸ hMgF) hMuF).mp hMgGtMu
        refine head_wp_call rfl (hSubHi (mgB, muB, ()) m _ X fun eg hEg => ?_)
        fsteps_straight
        refine pwq_wp_jnz_split (fun hEgFinB => ?_) (fun _ =>
          ev_err_ret 5#64 hPt1 hPl1 hSp1 hPos1 hLv1 hMin1 hL1 hL2 hL3 hL4 hL5 hL6 hL7 hm hErr)
        have hEgF : f64IsFinite eg = true :=
          (f64IsFinite_iff_expMask eg).mpr (bne_iff_ne.mp hEgFinB)
        have hEgGe : f64ValRat mgB - f64ValRat muB ≤ f64ValRat eg := (hEg hEgF).2.2
        have hEgPos : 0 < f64ValRat eg := by
          have hpos : (0 : Rat) < f64ValRat mgB - f64ValRat muB := by
            have h := Rat.add_lt_add_right (c := -f64ValRat muB).mpr hGtR
            rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h
          exact pwq_r_lt_le hpos hEgGe
        refine pwq_wp_group_t (ts := [f64]) fun Jeg1 hJeg1 => ?_
        fsteps_straight
        refine pwq_wp_jnz_split (fun _ => ?_) (fun hEgNotGt0 => ?_)
        · refine head_wp_call rfl (hAddHi (chB, eg, ()) m _ X fun chN hChAdd => ?_)
          refine hJeg1 (chN, ()) m (hJeg0 (chN, ()) m (hStepMg chN bnB hBnSame fun hChNF => ?_))
          obtain ⟨hChF, _, hAddLe⟩ := hChAdd hChNF
          have h0 := hChSo hChF; rw [ite_eq_left hcd] at h0 ⊢
          rw [evMpChSum_step hgLt, ite_eq_left hBit1, ← hmgEq,
            pwq_r_max0_eq_of_le (pwq_r_sub_nn (Rat.le_of_lt hGtR)), ← Rat.add_assoc]
          exact pwq_r_tr (pwq_r_add_le h0 hEgGe) hAddLe
        · exact False.elim (Rat.not_lt.mpr (pwq_f64_gt_zero_false_le hEgF hEgNotGt0) hEgPos)
      · have hLeR : f64ValRat mgB ≤ f64ValRat muB :=
          pwq_fcmp_gt_false_le (hmgEq ▸ hMgF) hMuF hMgLeMu
        refine hJeg0 (chB, ()) m (hStepMg chB bnB hBnSame fun hChF => ?_)
        have h0 := hChSo hChF; rw [ite_eq_left hcd] at h0 ⊢
        rw [evMpChSum_step hgLt, ite_eq_left hBit1, ← hmgEq,
          pwq_r_max0_eq_zero (pwq_r_sub_np hLeR), Rat.add_zero]
        exact h0
    · have hcd : pwq1HasCompDist st0.flags = false := hCompD ▸ hCdF
      refine hJeg0 (chB, ()) m (hStepMg chB bnB hBnSame fun hChF => ?_)
      have h0 := hChSo hChF; rw [hcd] at h0 ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at h0 ⊢; exact h0

private theorem ev_mp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec) (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec) (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    {probPtr stPtr topPtr muB conjHi0 : BitVec 64} {compDB : Bool}
    {ps : BwenPwqProbStruct} {pb : PwqProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {nd : PwqNode P.p} {cnHi clg mmax mcnt cj dhp : List (BitVec 64)} {topR cnOk : List (BitVec 8)}
    {st0 st1 : BwenPwqStateStruct} {Rest : Mem 64 → Prop} {m : Mem 64}
    {kFinal : Val f64 → Val f64 → Expr Val Cont [.bool]}
    (hPt1 : PwqPtEq st1 st0) (hPl1 : st1.poolLen = st0.poolLen) (hSp1 : st1.sp = st0.sp)
    (hPos1 : st1.curPos = st0.curPos) (hLv1 : st1.leavesChecked = st0.leavesChecked)
    (hMin1 : st1.minDLo = st0.minDLo)
    (hL1 : cnHi.length = P.p) (hL2 : cnOk.length = bwenAlign8 P.p) (hL3 : clg.length = P.p)
    (hL4 : mmax.length = 64) (hL5 : mcnt.length = 64) (hL6 : cj.length = P.p)
    (hL7 : dhp.length = P.p)
    (hCompD : compDB = pwq1HasCompDist st0.flags) (hMuF : f64IsFinite muB = true)
    (hMpScan : nd.mm ≠ 0#64 → ∀ g : Fin 64,
      0 < (mcnt.getD g.val 0#64).toNat →
        f64IsFinite (mmax.getD g.val 0#64) = true ∧
        ∀ j : Fin P.p, nd.raw j = BitVec.ofNat 8 (3 + g.val) →
          f64ValRat (cj.getD j.val 0#64) - lam0 j ≤ f64ValRat (mmax.getD g.val 0#64))
    (hBaseCh : Rat) (hCh0 : f64IsFinite conjHi0 = true → hBaseCh ≤ f64ValRat conjHi0)
    (hm : EvMem probPtr stPtr topPtr ps pb st0 st1 topR cnOk cnHi clg mmax mcnt cj dhp Rest m)
    (hErr : EvErrQ P probPtr stPtr topPtr ps pb st0 topR Rest Q)
    (hkFinal : ∀ (conjHi3 bonusLo : BitVec 64),
      (∀ g : Fin 64, (((nd.mm >>> g.val) &&& 1#64) == 1#64) = true →
        0 < (mcnt.getD g.val 0#64).toNat ∧ f64IsFinite (mmax.getD g.val 0#64) = true ∧
        ∀ j : Fin P.p, nd.raw j = BitVec.ofNat 8 (3 + g.val) →
          f64ValRat (cj.getD j.val 0#64) - lam0 j ≤ f64ValRat (mmax.getD g.val 0#64)) →
      (f64IsFinite bonusLo = true →
        f64ValRat bonusLo ≤ finSum (fun g : Fin 64 =>
          if (((nd.mm >>> g.val) &&& 1#64) == 1#64) then
            max 0 (f64ValRat muB - f64ValRat (mmax.getD g.val 0#64)) else 0)) →
      (f64IsFinite conjHi3 = true →
        hBaseCh + (if pwq1HasCompDist st0.flags then
          finSum (fun g : Fin 64 =>
            if (((nd.mm >>> g.val) &&& 1#64) == 1#64) then
              max 0 (f64ValRat (mmax.getD g.val 0#64) - f64ValRat muB) else 0) else 0) ≤
          f64ValRat conjHi3) →
      wp Γ Q X (kFinal conjHi3 bonusLo) m) :
    wp Γ Q X (evMpSlice nd.mm conjHi0 kFinal
      (fun chB bnB gBV Js => evMpActiveSlice muB stPtr compDB chB bnB gBV Js)) m := by
  unfold evMpSlice
  have hMm0NoAct : nd.mm = 0#64 → ∀ g : Fin 64, ¬((((nd.mm >>> g.val) &&& 1#64) == 1#64) = true) :=
    fun h0 g hg => by rw [h0] at hg; simp at hg
  refine pwq_wp_group_t (ts := [f64, f64]) fun Jfin hJfin => ?_
  fsteps_straight
  refine pwq_wp_jnz_split (fun hmmNe0 => ?_) (fun hmmEq0 => ?_)
  · have hmmNe : nd.mm ≠ 0#64 := bne_iff_ne.mp hmmNe0
    refine wp_loop_inv (ts := [f64, f64, i64])
      (fun (chB, bnB, gBV, ()) mG => mG = m ∧ gBV.toNat ≤ 64 ∧
        (∀ g : Fin 64, g.val < gBV.toNat → (((nd.mm >>> g.val) &&& 1#64) == 1#64) = true →
          0 < (mcnt.getD g.val 0#64).toNat ∧ f64IsFinite (mmax.getD g.val 0#64) = true ∧
          ∀ j : Fin P.p, nd.raw j = BitVec.ofNat 8 (3 + g.val) →
            f64ValRat (cj.getD j.val 0#64) - lam0 j ≤ f64ValRat (mmax.getD g.val 0#64)) ∧
        (f64IsFinite bnB = true → f64ValRat bnB ≤ evMpBnSum nd.mm (f64ValRat muB) mmax gBV.toNat) ∧
        (f64IsFinite chB = true →
          hBaseCh + (if pwq1HasCompDist st0.flags then
            evMpChSum nd.mm (f64ValRat muB) mmax gBV.toNat else 0) ≤ f64ValRat chB))
      (fun (_, _, gBV, ()) _ => 64 - gBV.toNat)
      (fun Jg hJg => by
        fsteps_straight
        refine hJg (conjHi0, 0#64, 0#64, ()) m ⟨rfl, Nat.zero_le _,
          fun _ h => absurd h (Nat.not_lt_zero _),
          fun _ => by
            change f64ValRat 0#64 ≤ evMpBnSum nd.mm (f64ValRat muB) mmax 0
            rw [f64ValRat_zero, evMpBnSum_zero]; exact Rat.le_refl,
          fun hF => by
            change hBaseCh + (if pwq1HasCompDist st0.flags then
              evMpChSum nd.mm (f64ValRat muB) mmax 0 else 0) ≤ _
            rw [evMpChSum_zero, ite_self, Rat.add_zero]; exact hCh0 hF⟩)
      (fun Jg (chB, bnB, gBV, ()) mG ⟨hmG, hgLe, hMpSo, hBnSo, hChSo⟩ ihg => ?_)
    subst mG
    fsteps_straight
    refine pwq_wp_jnz_split (fun hgUlt => ?_) (fun hgNot => ?_)
    · have hgLt : gBV.toNat < 64 := pwq_ult_true_lt hgUlt
      let gF : Fin 64 := ⟨gBV.toNat, hgLt⟩
      have hg1 : (gBV + 1#64).toNat = gBV.toNat + 1 :=
        pwq_bv64_add1 (Nat.lt_trans (Nat.add_lt_add_right hgLt 1) (by decide))
      refine pwq_wp_group_t (ts := [f64, f64]) fun Jstep hJstep => ?_
      have hStepG : ∀ (chN bnN : BitVec 64),
          ((((nd.mm >>> gF.val) &&& 1#64) == 1#64) = true →
            0 < (mcnt.getD gF.val 0#64).toNat ∧ f64IsFinite (mmax.getD gF.val 0#64) = true ∧
            ∀ j : Fin P.p, nd.raw j = BitVec.ofNat 8 (3 + gF.val) →
              f64ValRat (cj.getD j.val 0#64) - lam0 j ≤ f64ValRat (mmax.getD gF.val 0#64)) →
          (f64IsFinite bnN = true →
            f64ValRat bnN ≤ evMpBnSum nd.mm (f64ValRat muB) mmax (gBV.toNat + 1)) →
          (f64IsFinite chN = true →
            hBaseCh + (if pwq1HasCompDist st0.flags then
              evMpChSum nd.mm (f64ValRat muB) mmax (gBV.toNat + 1) else 0) ≤ f64ValRat chN) →
          Jstep (chN, bnN, ()) m := fun chN bnN hMpCur hBnCur hChCur => hJstep (chN, bnN, ()) m (by
        fsteps_straight
        refine ihg (chN, bnN, gBV + 1#64, ()) m
          (by dsimp only; rw [hg1]; exact pwq_n_sub_succ_lt hgLt)
          ⟨rfl, hg1 ▸ hgLt, fun g hg hact => ?_, hg1 ▸ hBnCur, hg1 ▸ hChCur⟩
        rw [hg1] at hg
        by_cases hgg : g.val = gBV.toNat
        · have hgf : g = gF := Fin.ext hgg; subst hgf; exact hMpCur hact
        · exact hMpSo g (pwq_n_lt_succ_ne hg hgg) hact)
      fsteps_straight
      have hsh : gBV.toNat % 64 = gBV.toNat := Nat.mod_eq_of_lt hgLt
      refine pwq_wp_jnz_split (fun hBitNe0 => ?_) (fun hBitEq0 => ?_)
      · have hBit1 : (((nd.mm >>> gBV.toNat) &&& 1#64) == 1#64) = true := by
          have h1 := bne_iff_ne.mp hBitNe0
          change ((nd.mm >>> (gBV.toNat % 64)) &&& 1#64) ≠ 0#64 at h1
          rw [hsh] at h1; exact beq_iff_eq.mpr (pwq_bit_test_ne_zero_iff.mp h1)
        exact ev_mp_active_wp hAddLo hAddHi hSubLo hSubHi hPt1 hPl1 hSp1 hPos1 hLv1 hMin1
          hL1 hL2 hL3 hL4 hL5 hL6 hL7 hCompD hMuF hgLt hBit1 (hMpScan hmmNe gF) hBaseCh
          hBnSo hChSo hm hErr fun chN bnN hC hF hBd hB hCh =>
            hStepG chN bnN (fun _ => ⟨hC, hF, hBd⟩) hB hCh
      · have hBit0 : (((nd.mm >>> gF.val) &&& 1#64) == 1#64) = false := by
          have hz : ((nd.mm >>> gF.val) &&& 1#64) = 0#64 := by
            have := pwq_bv64_eq_of_bne_false hBitEq0; rwa [hsh] at this
          rw [hz]; rfl
        refine hStepG chB bnB (fun h => by rw [hBit0] at h; cases h)
          (fun hF => by
            rw [evMpBnSum_step hgLt, hBit0, ite_eq_right Bool.false_ne_true, Rat.add_zero]
            exact hBnSo hF)
          (fun hF => by
            by_cases hcd : pwq1HasCompDist st0.flags = true
            · have h0 := hChSo hF; rw [ite_eq_left hcd] at h0 ⊢
              rw [evMpChSum_step hgLt, hBit0, ite_eq_right Bool.false_ne_true, Rat.add_zero]
              exact h0
            · have h0 := hChSo hF; rw [ite_eq_right hcd] at h0 ⊢; exact h0)
    · have hgEq : gBV.toNat = 64 :=
        Nat.le_antisymm hgLe (Nat.le_of_not_lt (pwq_ult_false_not_lt hgNot))
      rw [hgEq, evMpBnSum_full] at hBnSo
      rw [hgEq] at hMpSo hChSo
      refine hJfin (chB, bnB, ()) m (hkFinal chB bnB (fun g => hMpSo g g.isLt) hBnSo fun hF => ?_)
      have h0 := hChSo hF
      by_cases hcd : pwq1HasCompDist st0.flags = true
      · rw [ite_eq_left hcd] at h0 ⊢; rwa [evMpChSum_full] at h0
      · rw [ite_eq_right hcd] at h0 ⊢; exact h0
  · have hmm0 : nd.mm = 0#64 := pwq_bv64_eq_of_bne_false hmmEq0
    refine hJfin (conjHi0, 0#64, ()) m (hkFinal conjHi0 0#64
      (fun g hg => absurd hg (hMm0NoAct hmm0 g))
      (fun _ => by
        rw [f64ValRat_zero, finSum_congr (g := fun _ => (0 : Rat)) (fun g => by
          rw [ite_eq_right (hMm0NoAct hmm0 g)]), finSum_zero]
        exact Rat.le_refl)
      (fun hF => by
        by_cases hcd : pwq1HasCompDist st0.flags = true
        · rw [ite_eq_left hcd, finSum_congr (g := fun _ => (0 : Rat)) (fun g => by
            rw [ite_eq_right (hMm0NoAct hmm0 g)]), finSum_zero, Rat.add_zero]
          exact hCh0 hF
        · rw [ite_eq_right hcd, Rat.add_zero]; exact hCh0 hF))

/-- Function 11: `pwq1_eval_dual_top` WP soundness (`pwq1EvalDualTopSpec`). -/
public theorem pwq1_eval_dual_top_wp (Γ : Env)
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec) (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec) (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec) (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hNorm : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64Spec)
    (hDotNorm : Γ.Has "iv_dot_norm_f64" pwqIvDotNormF64FinSpec)
    (hConj : Γ.Has "pwq1_coord_conj_hi" pwq1CoordConjHiSpec)
    (hDualFit : Γ.Has "pwq1_dual_fit_lo" pwq1DualFitLoSpec) :
    ∀ xs m Q X, pwq1EvalDualTopSpec xs m Q X →
      Func.wp Γ pwq1_eval_dual_top_body xs m Q X := by
  rintro ⟨probPtr, lam0Ptr, compPtr, muB, thPtr, stPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, ch, lam0Ws, compWs, thWs, st0, sb0, R, hm, hRo, hVal, hlam0L, hcompL, hthL,
     hsbWf, hStrEq, hKLe, hspPos, hspLe, hmdLe, hCs, hCnOk0, hMinEff,
     ⟨hValid, _hlam0F, hwfTop⟩, hQ⟩
  unfold Func.wp; rw [ev_decomp]; unfold evInitSlice
  have hPtSelf := pwqPtEq_refl st0; have hpM := hVal.hpM
  have hStrGe : P.p ≤ bwenAlign8 P.p := pwq_n_le_align8 P.p
  have hspm1 : (st0.sp - 1#64).toNat = st0.sp.toNat - 1 := pwq_bv64_sub1 hspPos
  have hspM1Lt : st0.sp.toNat - 1 < st0.maxDepth.toNat :=
    Nat.lt_of_lt_of_le (pwq_n_sub1_lt hspPos) hspLe
  have hProdLt : st0.maxDepth.toNat * bwenAlign8 P.p < 2 ^ 40 := pwq_prod_lt hpM hmdLe
  -- Check `iv_is_finite(mu) && mu >= 0.0`
  refine pwq_wp_group_unit fun Jerr5 hJerr5 => ?_
  have hE5 : Jerr5 () mem := hJerr5 mem (pwqState_st_err_full 5#64 hm fun m' hm' =>
    hQ false { st0 with cert := { st0.cert with err_code := 5#64 } } sb0 m'
      hPtSelf rfl rfl rfl rfl rfl rfl rfl rfl rfl hsbWf hm' (fun h => nomatch h))
  fsteps_straight
  refine pwq_wp_jnz_split (fun hMuFinB => ?_) (fun _ => hE5)
  fsteps_straight
  refine pwq_wp_jnz_split (fun hMuGe0 => ?_) (fun _ => hE5)
  have hMuF : f64IsFinite muB = true := (f64IsFinite_iff_expMask muB).mpr (bne_iff_ne.mp hMuFinB)
  have hMuNN : 0 ≤ f64ValRat muB := pwq_f64_ge_zero_of_cmp hMuF hMuGe0
  -- Call `pwq1_dual_fit_lo(prob, th, st)`
  let sbArrays : Mem 64 → Prop :=
    array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
    array64 st0.pWork2n sb0.w2nWs ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
    array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
    array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
    array64 st0.pClG sb0.clGWs ⋆ array64 st0.pMpMax sb0.mpMaxWs ⋆ array64 st0.pMpCnt sb0.mpCntWs ⋆
    array64 st0.pCjBuf sb0.cjWs ⋆ array64 st0.pDhpBuf sb0.dhpWs ⋆ array64 st0.pTmpBeta sb0.tmpBetaWs
  have hmDf : (PwqProbMem probPtr ps pb ⋆ BwenPwqStateMem stPtr st0 ⋆ (sbArrays ⋆ R)) mem := by
    unfold PwqStateMem at hm; dsimp only [sbArrays]; simp only [sep_assoc] at hm ⊢; exact hm
  refine head_wp_call rfl (hDualFit (probPtr, thPtr, stPtr, ()) mem _ X ?_)
  refine ⟨ps, pb, P, ch, thWs, st0, sbArrays ⋆ R, hmDf,
    (fun mR hR => pwq_lift_ro hR (fun m0 h0 => (hRo m0 h0).2.2)),
    hVal, hthL, hCs, fun okDf st1 m1 hPt1 hPl1 hSp1 hPos1 hLv1 hMin1 _ _ hm1Df hDfOk => ?_⟩
  have hm1Full : (PwqProbMem probPtr ps pb ⋆ PwqStateMem stPtr st1 sb0 ⋆ R) m1 := by
    unfold PwqStateMem
    rw [hPt1.1, hPt1.2.1, hPt1.2.2.1, hPt1.2.2.2.1, hPt1.2.2.2.2.1, hPt1.2.2.2.2.2.1,
      hPt1.2.2.2.2.2.2.1, hPt1.2.2.2.2.2.2.2.1, hPt1.2.2.2.2.2.2.2.2.1, hPt1.2.2.2.2.2.2.2.2.2.1,
      hPt1.2.2.2.2.2.2.2.2.2.2.1, hPt1.2.2.2.2.2.2.2.2.2.2.2.1, hPt1.2.2.2.2.2.2.2.2.2.2.2.2.1]
    dsimp only [sbArrays] at hm1Df; simp only [sep_assoc] at hm1Df ⊢; exact hm1Df
  refine pwq_wp_jnz_split (fun hokDf => ?_) (fun _ =>
    head_wp_ret rfl (hQ false st1 sb0 m1 hPt1 hPl1 hSp1 hPos1 hLv1 hMin1
      rfl rfl rfl rfl hsbWf hm1Full (fun h => nomatch h)))
  obtain ⟨hFitF, _, _, hThOk, hFitLe, tauHi, hTauF, hTauNN, hTauNorm, hCtLe⟩ := hDfOk hokDf
  -- Unpack `hm1Full` into `EvMem`
  let topPtr := st0.pStackAssign + (st0.sp - 1#64) * st0.stride
  let topR := (sb0.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 P.p)).take (bwenAlign8 P.p)
  let ShRest : Mem 64 → Prop :=
    Shield (array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
      array64 st0.pWork2n sb0.w2nWs ⋆
      (array (t := i8) st0.pStackAssign (sb0.stackAssignBs.take ((st0.sp.toNat -
          1) * bwenAlign8 P.p)) ⋆
       array (t := i8) (st0.pStackAssign + BitVec.ofNat 64 ((st0.sp.toNat - 1) * bwenAlign8 P.p +
         bwenAlign8 P.p))
         (sb0.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 P.p + bwenAlign8 P.p))) ⋆
      array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTmpBeta sb0.tmpBetaWs) ⋆ R
  have hm1Ev : EvMem probPtr stPtr topPtr ps pb st0 st1 topR sb0.colNormOkBs sb0.colNormHiWs
      sb0.clGWs sb0.mpMaxWs sb0.mpCntWs sb0.cjWs sb0.dhpWs ShRest m1 :=
    ev_unpack_state hPt1 hsbWf.2.2.2.2.2.1 hspm1 hspM1Lt hStrEq hProdLt rfl hm1Full
  have hRoRest : ∀ mR, ShRest mR →
      (∃ Rl, (array64 lam0Ptr lam0Ws ⋆ Rl) mR) ∧
      (pwq1HasCompDist st0.flags = true → ∃ Rc, (array64 compPtr compWs ⋆ Rc) mR) ∧
      (∃ Rt, (array64 thPtr thWs ⋆ Rt) mR) := fun mR hR => pwq_certRo_lift hR hRo
  have hErrEv : EvErrQ P probPtr stPtr topPtr ps pb st0 topR ShRest Q :=
    fun stF cnOkF cnHiF clgF mmaxF mcntF cjF dhpF mF hPtF hPlF hSpF hPosF hLvF hMinF
      h1 h2 h3 h4 h5 h6 h7 hmF =>
      hQ false stF { sb0 with colNormHiWs := cnHiF, colNormOkBs := cnOkF, clGWs := clgF,
                              mpMaxWs := mmaxF, mpCntWs := mcntF, cjWs := cjF, dhpWs := dhpF } mF
        hPtF hPlF hSpF hPosF hLvF hMinF rfl rfl rfl rfl
        ⟨hsbWf.1, hsbWf.2.1, hsbWf.2.2.1, h1, h2, hsbWf.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.1,
         h3, h4, h5, h6, h7, hsbWf.2.2.2.2.2.2.2.2.2.2.2.2⟩
        (ev_pack_state hPtF hsbWf.2.2.2.2.2.1 hspm1 hspM1Lt hStrEq hProdLt rfl hmF)
        (fun h => nomatch h)
  -- Load `n, p, K, top, mm, comp_d, dmin`
  fsteps_straight
  refine wp_prob_ld_i64 0 ps.n (sep_ev1.mp hm1Ev) (BitVec.add_zero probPtr).symm (by decide) rfl ?_
  fsteps_straight
  refine wp_prob_ld_i64 1 ps.p (sep_ev1.mp hm1Ev) rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_st_ld_i64 22 st1.cardK (sep_ev2.mp hm1Ev) rfl (by decide) rfl ?_
  rw [hPt1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  fsteps_straight
  refine wp_st_ld_i64 12 st1.pStackAssign (sep_ev2.mp hm1Ev) rfl (by decide) rfl ?_
  rw [hPt1.2.2.2.2.2.1]
  fsteps_straight
  refine wp_st_ld_i64 29 st1.sp (sep_ev2.mp hm1Ev) rfl (by decide) rfl ?_
  rw [hSp1]
  fsteps_straight
  refine wp_st_ld_i64 27 st1.stride (sep_ev2.mp hm1Ev) rfl (by decide) rfl ?_
  rw [hPt1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  fsteps_straight
  refine wp_st_ld_i64 13 st1.pStackMm (sep_ev2.mp hm1Ev) rfl (by decide) rfl ?_
  rw [hPt1.2.2.2.2.2.2.1]
  fsteps_straight
  refine wp_st_ld_i64 29 st1.sp (sep_ev2.mp hm1Ev) rfl (by decide) rfl ?_
  rw [hSp1]
  fsteps_straight
  obtain ⟨Rmm, hmMm⟩ := pwqState_pull_stackMm hm1Full
  rw [hPt1.2.2.2.2.2.2.1] at hmMm
  have hspM1Mm : (st0.sp - 1#64).toNat < sb0.stackMmWs.length :=
    hsbWf.2.2.2.2.2.2.1.symm ▸ hspm1 ▸ hspM1Lt
  refine head_wp_load rfl (pwq_loadVal_u64_bv hspM1Mm hmMm) ?_
  let ndTop := decodePwqNode P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)
  have hmmEq : sb0.stackMmWs[(st0.sp - 1#64).toNat]'hspM1Mm = ndTop.mm := by
    dsimp only [ndTop, decodePwqNode]; rw [getElem_eq_getD _ 0#64 hspM1Mm rfl, hspm1]
  rw [hmmEq]
  fsteps_straight
  refine wp_st_ld_i64 21 st1.flags (sep_ev2.mp hm1Ev) rfl (by decide) rfl ?_
  rw [hPt1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  fsteps_straight
  -- Join for `dmin = has_min_eff ? st->delta_min : 0.0`
  refine pwq_wp_group_t (ts := [f64]) fun Jdmin hJdmin => ?_
  have hAfterDmin : ∀ dminB : BitVec 64,
      dminB = (if pwq1HasMinEff st0.flags then st0.deltaMin else 0#64) →
      f64IsFinite dminB = true → 0 ≤ f64ValRat dminB →
      Jdmin (dminB, ()) m1 := fun dminB hDminEq hDminF hDminNN => hJdmin (dminB, ()) m1 (by
    -- Init loop 1: `if (comp_d) { while (c < n_comps) cl_g[c] = 0.0; }`
    refine pwq_wp_group_unit fun Jcl0 hJcl0 => ?_
    have hAfterCl0 : ∀ (clg1 : List (BitVec 64)) (m2 : Mem 64), clg1.length = P.p →
        (pwq1HasCompDist st0.flags = true → ∀ c < st0.nComps.toNat,
          f64IsFinite (clg1.getD c 0#64) = true ∧ f64ValRat (clg1.getD c 0#64) = 0) →
        EvMem probPtr stPtr topPtr ps pb st0 st1 topR sb0.colNormOkBs sb0.colNormHiWs
          clg1 sb0.mpMaxWs sb0.mpCntWs sb0.cjWs sb0.dhpWs ShRest m2 →
        Jcl0 () m2 := fun clg1 m2 hclg1L hCl1Ok hm2 => hJcl0 m2 (by
      -- Init loop 2: `if (mm != 0) { while (g < 64) { mp_max[g] = -inf; mp_cnt[g] = 0; } }`
      refine pwq_wp_group_unit fun Jmp0 hJmp0 => ?_
      have hAfterMp0 : ∀ (mmax1 mcnt1 : List (BitVec 64)) (m3 : Mem 64),
          mmax1.length = 64 → mcnt1.length = 64 →
          (ndTop.mm ≠ 0#64 → ∀ g : Fin 64, (mcnt1.getD g.val 0#64).toNat = 0) →
          EvMem probPtr stPtr topPtr ps pb st0 st1 topR sb0.colNormOkBs sb0.colNormHiWs
            clg1 mmax1 mcnt1 sb0.cjWs sb0.dhpWs ShRest m3 →
          Jmp0 () m3 := fun mmax1 mcnt1 m3 hmm1L hmc1L hMp1Ok hm3 => hJmp0 m3 (by
        let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
        let compId : Fin P.p → Nat := fun k =>
          if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
        have htopRL : topR.length = bwenAlign8 P.p := pwq_i8_row_take_len hsbWf.2.2.2.2.2.1 hspM1Lt
        have hTopEq : ∀ j : Fin P.p, topR.getD j.val 0#8 = ndTop.raw j := fun j =>
          pwq_i8_row_take_getD (Nat.lt_of_lt_of_le j.isLt hStrGe)
        refine ev_col_loop_wp hAddLo hAddHi hSubHi hMulHi hSqrtHi hNorm hDotNorm hConj
          hVal hPt1 hPl1 hSp1 hPos1 hLv1 hMin1 hsbWf.2.2.2.1 hsbWf.2.2.2.2.1 hclg1L hmm1L hmc1L
          hsbWf.2.2.2.2.2.2.2.2.2.2.1 hsbWf.2.2.2.2.2.2.2.2.2.2.2.1 htopRL hlam0L hcompL hthL
          rfl hDminEq hDminF hDminNN hCs hTauNN hTauNorm hCtLe hCnOk0 hValid
          (by dsimp only [ndTop]; rwa [← hStrEq]) hTopEq hCl1Ok hMp1Ok hm3 hRoRest hErrEv
          fun k1 fl ch stF cnOkF cnHiF clgF mmaxF mcntF cjF dhpF mF
            hPtF hPlF hSpF hPosF hLvF hMinF hDfF h1 h2 h3 h4 h5 h6 h7 hCnF hScanF hmF => ?_
        rcases hScanF with ⟨hk1Eq, _, _, hCF, hDF, hFlLe, hModeF, hMpF⟩
        rw [pwq_finCount_lt_full] at hk1Eq
        rw [pwq_finSum_lt_full] at hFlLe
        let hBase : Rat :=
          if pwq1HasCompDist st0.flags then
            finSum (fun j : Fin P.p => if ndTop.raw j =
                2#8 then f64ValRat (cjF.getD j.val 0#64) else 0)
          else
            finSum (fun j : Fin P.p =>
              if ndTop.raw j = 1#8 then 0
              else if ndTop.raw j = 2#8 then f64ValRat (cjF.getD j.val 0#64)
              else if ndTop.raw j = 0#8 then f64ValRat (dhpF.getD j.val 0#64)
              else max 0 (f64ValRat (cjF.getD j.val 0#64) - lam0 j - f64ValRat muB))
        have hCh0 : hBase ≤ f64ValRat ch := by
          dsimp only [hBase]
          by_cases hcd : pwq1HasCompDist st0.flags = true
          · rw [ite_eq_left hcd] at hModeF ⊢; have h := hModeF.1; rwa [pwq_finSum_lt_full] at h
          · rw [ite_eq_right hcd] at hModeF ⊢; rwa [pwq_finSum_lt_full] at hModeF
        have hClF : pwq1HasCompDist st0.flags = true → ∀ c < st0.nComps.toNat,
            f64IsFinite (clgF.getD c 0#64) = true ∧ 0 ≤ f64ValRat (clgF.getD c 0#64) ∧
            ∀ j : Fin P.p, compId j = c → ndTop.raw j = 0#8 →
              f64ValRat (dhpF.getD j.val 0#64) ≤ f64ValRat (clgF.getD c 0#64) := fun hcd c hc => by
          rw [ite_eq_left hcd] at hModeF
          exact ⟨(hModeF.2 c hc).1, (hModeF.2 c hc).2.1, fun j hcj h0 =>
            (hModeF.2 c hc).2.2 j j.isLt hcj h0⟩
        refine ev_post_col_wp hAddHi hMulHi hPtF hPlF hSpF hPosF hLvF hMinF h1 h2 h3 h4 h5 h6 h7
          hValid hKLe rfl hMuF hMuNN hk1Eq (fun hcd c hc => ⟨(hClF hcd c hc).1,
            (hClF hcd c hc).2.1⟩)
          hBase hCh0 hmF hErrEv fun conjHi2 hk1LeK hCh2 => ?_
        refine ev_mp_wp hAddLo hAddHi hSubLo hSubHi hPtF hPlF hSpF hPosF hLvF hMinF h1 h2 h3 h4 h5
          h6 h7
          rfl hMuF (fun hmm g hpos => ⟨((hMpF hmm g).2 hpos).1,
            fun j hmj => ((hMpF hmm g).2 hpos).2 j j.isLt hmj⟩)
          (((st0.cardK.toNat - finCount (fun k : Fin P.p => ndTop.raw k == 2#8) : Nat) : Rat) *
              f64ValRat muB + hBase +
            (if pwq1HasCompDist st0.flags then
              finSum (fun c : Fin st0.nComps.toNat => f64ValRat (clgF.getD c.val 0#64)) else 0))
          hCh2 hmF hErrEv fun conjHi3 bonusLo hMpFin hBnFin hCh3 => ?_
        refine ev_final_wp hAddLo hSubLo hPtF hPlF hSpF hPosF hLvF hMinF h1 h2 h3 h4 h5 h6 h7
          hMuF hMuNN (hDfF ▸ hFitF) hThOk (hDfF ▸ hFitLe) hk1LeK
          (fun j hne => hCF j j.isLt hne) (fun j h0 => hDF j j.isLt h0) hMpFin hClF hFlLe hBnFin
          (fun hF => by
            have h := hCh3 hF; dsimp only [hBase] at h
            by_cases hcd : pwq1HasCompDist st0.flags = true
            · simp only [hcd, ↓reduceIte] at h ⊢
              rw [show ∀ a b c d : Rat, a + b + c + d = a + ((b + c) + d) from
                fun a b c d => by ac_rfl] at h
              exact h
            · simp only [hcd, Bool.false_eq_true, ↓reduceIte, Rat.add_zero] at h ⊢
              exact h)
          hmF hErrEv fun dLoBit mDone hmDone hPostDone =>
          hQ true { stF with cert := { stF.cert with D_lo := dLoBit } }
            { sb0 with colNormHiWs := cnHiF, colNormOkBs := cnOkF, clGWs := clgF,
                       mpMaxWs := mmaxF, mpCntWs := mcntF, cjWs := cjF, dhpWs := dhpF } mDone
            hPtF hPlF hSpF hPosF hLvF hMinF rfl rfl rfl rfl
            ⟨hsbWf.1, hsbWf.2.1, hsbWf.2.2.1, h1, h2, hsbWf.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.1,
             h3, h4, h5, h6, h7, hsbWf.2.2.2.2.2.2.2.2.2.2.2.2⟩
            (ev_pack_state hPtF hsbWf.2.2.2.2.2.1 hspm1 hspM1Lt hStrEq hProdLt rfl hmDone)
            fun _ => ⟨hCnF, by simpa only [ndTop, hStrEq] using hPostDone⟩)
      fsteps_straight
      refine pwq_wp_jnz_split (fun _ => ?_) (fun hmmEq0 =>
        hAfterMp0 sb0.mpMaxWs sb0.mpCntWs m2 hsbWf.2.2.2.2.2.2.2.2.1 hsbWf.2.2.2.2.2.2.2.2.2.1
          (fun hne => absurd (pwq_bv64_eq_of_bne_false hmmEq0) hne) hm2)
      refine wp_loop_inv (ts := [i64])
        (fun (gBV, ()) mG =>
          ∃ mmaxG mcntG : List (BitVec 64),
            mmaxG.length = 64 ∧ mcntG.length = 64 ∧ gBV.toNat ≤ 64 ∧
            (∀ g : Fin 64, g.val < gBV.toNat → (mcntG.getD g.val 0#64).toNat = 0) ∧
            EvMem probPtr stPtr topPtr ps pb st0 st1 topR sb0.colNormOkBs sb0.colNormHiWs
              clg1 mmaxG mcntG sb0.cjWs sb0.dhpWs ShRest mG)
        (fun (gBV, ()) _ => 64 - gBV.toNat)
        (fun Jg hJg => by
          fsteps_straight
          exact hJg (0#64, ()) m2 ⟨sb0.mpMaxWs, sb0.mpCntWs, hsbWf.2.2.2.2.2.2.2.2.1,
            hsbWf.2.2.2.2.2.2.2.2.2.1, Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _), hm2⟩)
        (fun Jg (gBV, ()) mG ⟨mmaxG, mcntG, hmmGL, hmcGL, hgLe, hZeroSo, hmG⟩ ihg => ?_)
      fsteps_straight
      refine pwq_wp_jnz_split (fun hgUlt => ?_) (fun hgNot => ?_)
      · have hgLt : gBV.toNat < 64 := pwq_ult_true_lt hgUlt
        have hg1 : (gBV + 1#64).toNat = gBV.toNat + 1 :=
          pwq_bv64_add1 (Nat.lt_trans (Nat.add_lt_add_right hgLt 1) (by decide))
        fsteps_straight
        refine wp_st_ld_i64 15 st1.pMpMax (sep_ev2.mp hmG) rfl (by decide) rfl ?_
        rw [hPt1.2.2.2.2.2.2.2.2.1]
        fsteps_straight
        have hs1 := pwq_store_f64_bv (i := gBV) ivNInfBits (hmmGL.symm ▸ hgLt) (sep_ev7.mp hmG)
        refine head_wp_store (val := ivNInfBits) (addr := st0.pMpMax + gBV * 8#64) rfl rfl hs1
          fun mG1 hmG1Raw => ?_
        have hmG1 : EvMem probPtr stPtr topPtr ps pb st0 st1 topR sb0.colNormOkBs sb0.colNormHiWs
            clg1 (mmaxG.set gBV.toNat ivNInfBits) mcntG sb0.cjWs sb0.dhpWs ShRest mG1 :=
          sep_ev7.mpr hmG1Raw
        fsteps_straight
        refine wp_st_ld_i64 16 st1.pMpCnt (sep_ev2.mp hmG1) rfl (by decide) rfl ?_
        rw [hPt1.2.2.2.2.2.2.2.2.2.1]
        fsteps_straight
        have hs2 := pwq_store_u64_bv (i := gBV) 0#64 (hmcGL.symm ▸ hgLt) (sep_ev8.mp hmG1)
        refine head_wp_store (val := 0#64) (addr := st0.pMpCnt + gBV * 8#64) rfl rfl hs2
          fun mG2 hmG2Raw => ?_
        fsteps_straight
        refine ihg (gBV + 1#64, ()) mG2 (by dsimp only; rw [hg1]; exact pwq_n_sub_succ_lt hgLt)
          ⟨mmaxG.set gBV.toNat ivNInfBits, mcntG.set gBV.toNat 0#64,
           by simp [hmmGL], by simp [hmcGL], hg1 ▸ hgLt, fun g hg => ?_, sep_ev8.mpr hmG2Raw⟩
        rw [hg1] at hg; rw [list_set_getD_eq _ _ _ _ _ (hmcGL.symm ▸ hgLt)]
        by_cases hgg : g.val = gBV.toNat
        · simp [hgg]
        · simp [hgg]; exact hZeroSo g (pwq_n_lt_succ_ne hg hgg)
      · have hgDone : gBV.toNat = 64 :=
          Nat.le_antisymm hgLe (Nat.le_of_not_lt (pwq_ult_false_not_lt hgNot))
        exact hAfterMp0 mmaxG mcntG mG hmmGL hmcGL
          (fun _ g => hZeroSo g (by rw [hgDone]; exact g.isLt)) hmG)
    refine pwq_wp_jnz_split (fun hCdT => ?_) (fun hCdF =>
      hAfterCl0 sb0.clGWs m1 hsbWf.2.2.2.2.2.2.2.1
        (fun h => by rw [show pwq1HasCompDist st0.flags = false from hCdF] at h; cases h) hm1Ev)
    have hcd : pwq1HasCompDist st0.flags = true := hCdT
    have hVcd := hValid.2.2.2.2.2; rw [ite_eq_left hcd] at hVcd
    have hncLe : st0.nComps.toNat ≤ P.p := hVcd.2.1
    refine wp_loop_inv (ts := [i64])
      (fun (cBV, ()) mC =>
        ∃ clgC : List (BitVec 64), clgC.length = P.p ∧ cBV.toNat ≤ st0.nComps.toNat ∧
          (∀ c < cBV.toNat, f64IsFinite (clgC.getD c 0#64) = true ∧
            f64ValRat (clgC.getD c 0#64) = 0) ∧
          EvMem probPtr stPtr topPtr ps pb st0 st1 topR sb0.colNormOkBs sb0.colNormHiWs
            clgC sb0.mpMaxWs sb0.mpCntWs sb0.cjWs sb0.dhpWs ShRest mC)
      (fun (cBV, ()) _ => st0.nComps.toNat - cBV.toNat)
      (fun Jc hJc => by
        fsteps_straight
        exact hJc (0#64, ()) m1 ⟨sb0.clGWs, hsbWf.2.2.2.2.2.2.2.1, Nat.zero_le _,
          fun _ h => absurd h (Nat.not_lt_zero _), hm1Ev⟩)
      (fun Jc (cBV, ()) mC ⟨clgC, hclgCL, hcLe, hClSo, hmC⟩ ihc => ?_)
    fsteps_straight
    refine wp_st_ld_i64 25 st1.nComps (sep_ev2.mp hmC) rfl (by decide) rfl ?_
    rw [hPt1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    fsteps_straight
    refine pwq_wp_jnz_split (fun hcUlt => ?_) (fun hcNot => ?_)
    · have hcLt : cBV.toNat < st0.nComps.toNat := pwq_ult_true_lt hcUlt
      have hcLtP : cBV.toNat < P.p := Nat.lt_of_lt_of_le hcLt hncLe
      have hc1 : (cBV + 1#64).toNat = cBV.toNat + 1 :=
        pwq_bv64_add1 (Nat.lt_of_lt_of_le (Nat.add_lt_add_right hcLtP 1)
          (Nat.le_trans (Nat.add_le_add_right hpM 1) (by decide)))
      fsteps_straight
      refine wp_st_ld_i64 14 st1.pClG (sep_ev2.mp hmC) rfl (by decide) rfl ?_
      rw [hPt1.2.2.2.2.2.2.2.1]
      fsteps_straight
      have hsCl := pwq_store_f64_bv (i := cBV) 0#64 (hclgCL.symm ▸ hcLtP) (sep_ev6.mp hmC)
      refine head_wp_store (val := 0#64) (addr := st0.pClG + cBV * 8#64) rfl rfl hsCl
        fun mC1 hmC1Raw => ?_
      fsteps_straight
      refine ihc (cBV + 1#64, ()) mC1 (by dsimp only; rw [hc1]; exact pwq_n_sub_succ_lt hcLt)
        ⟨clgC.set cBV.toNat 0#64, by simp [hclgCL], hc1 ▸ hcLt, fun c hc => ?_, sep_ev6.mpr hmC1Raw⟩
      rw [hc1] at hc; rw [list_set_getD_eq _ _ _ _ _ (hclgCL.symm ▸ hcLtP)]
      by_cases hcc : c = cBV.toNat
      · simp [hcc, f64IsFinite_zero, f64ValRat_zero]
      · simp [hcc]; exact hClSo c (pwq_n_lt_succ_ne hc hcc)
    · have hcDone : cBV.toNat = st0.nComps.toNat :=
        Nat.le_antisymm hcLe (Nat.le_of_not_lt (pwq_ult_false_not_lt hcNot))
      exact hAfterCl0 clgC mC hclgCL (fun _ c hc => hClSo c (hcDone ▸ hc)) hmC)
  fsteps_straight
  refine wp_st_ld_i64 21 st1.flags (sep_ev2.mp hm1Ev) rfl (by decide) rfl ?_
  rw [hPt1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  fsteps_straight
  refine pwq_wp_jnz_split (fun hMeT => ?_) (fun hMeF => ?_)
  · have hme : pwq1HasMinEff st0.flags = true := hMeT
    fsteps_straight
    refine wp_st_ld_f64 32 st1.deltaMin (sep_ev2.mp hm1Ev) rfl (by decide) rfl ?_
    rw [hPt1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact hAfterDmin st0.deltaMin (by rw [ite_eq_left hme]) (hMinEff hme).1
      (Rat.le_of_lt (hMinEff hme).2)
  · have hme : pwq1HasMinEff st0.flags = false := hMeF
    exact hAfterDmin 0#64 (by rw [hme]; rfl) f64IsFinite_zero
      (by rw [f64ValRat_zero]; exact Rat.le_refl)

/-! ## 3. Function 12: `pwq1_step_dual_leaf_wp` -/

private c0_subexpr_slice! leafHeadSlice from pwq1_step_dual_leaf_body at [] cut
  [kCutJoin at [to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
                to_group 1, entry, to_jnz 1, jnzT, to_jnz 1, jnzT, to_group 1]]

private c0_subexpr_slice! leafCutJoinSlice from pwq1_step_dual_leaf_body at
  [to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, entry, to_jnz 1, jnzT, to_jnz 1, jnzT, to_group 1] cut
  [kTag9 at [entry, to_jnz 1, jnzT],
   kTag10 at [entry, to_jnz 1, jnzF],
   kTail at [body 0]]

private c0_subexpr_slice! leafTag9Slice from pwq1_step_dual_leaf_body at
  [to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, entry, to_jnz 1, jnzT, to_jnz 1, jnzT, to_group 1, entry, to_jnz 1, jnzT] cut []

private c0_subexpr_slice! leafTag10Slice from pwq1_step_dual_leaf_body at
  [to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, entry, to_jnz 1, jnzT, to_jnz 1, jnzT, to_group 1, entry, to_jnz 1, jnzF] cut []

private c0_subexpr_slice! leafEvalTailSlice from pwq1_step_dual_leaf_body at
  [to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, entry, to_jnz 1, jnzT, to_jnz 1, jnzT, to_group 1, body 0] cut []

private theorem leaf_decomp (probPtr lam0Ptr compPtr certWPtr clenW stPtr : BitVec 64) :
    pwq1_step_dual_leaf_body Val Cont
      (probPtr, lam0Ptr, compPtr, certWPtr, clenW, stPtr, ()) =
      leafHeadSlice probPtr certWPtr clenW stPtr (fun pos n p tag mu th top mm =>
        leafCutJoinSlice tag
          (fun Js => leafTag9Slice stPtr mu Js)
          (fun Js => leafTag10Slice stPtr p top mm Js)
          (fun cut muUse =>
            leafEvalTailSlice probPtr lam0Ptr compPtr certWPtr stPtr pos n th cut muUse)) :=
  rfl

private theorem leaf_tag10_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr stPtr topPtr : BitVec 64} {ps : BwenPwqProbStruct} {pb : PwqProbBufs}
    {P : UnifiedProb} {ch : PwqChannels P.n} {st0 : BwenPwqStateStruct} {sb0 : PwqBufs}
    {R : Mem 64 → Prop} {m : Mem 64} {Jcut : Cont [f64, f64]}
    (hm : (PwqProbMem probPtr ps pb ⋆ PwqStateMem stPtr st0 sb0 ⋆ R) m)
    (hVal : ValidatedPwqProb ps pb P ch)
    (hsbWf : PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0)
    (hStrEq : st0.stride.toNat = bwenAlign8 P.p)
    (hM1 : 1 ≤ st0.poolM.toNat) (hMM : st0.poolM.toNat ≤ pwq1MaxM)
    (hPlLe : st0.poolLen.toNat ≤ st0.poolM.toNat)
    (hspPos : 0 < st0.sp.toNat) (hspLe : st0.sp.toNat ≤ st0.maxDepth.toNat)
    (hmdLe : st0.maxDepth.toNat ≤ P.p + 2)
    (hPoolFin : PoolWordsFinite P.p st0.poolLen.toNat sb0.poolPHiWs sb0.poolBetaWs)
    (htopPtr : topPtr = st0.pStackAssign + (st0.sp - 1#64) * st0.stride)
    (hErr : ∀ errC m', (PwqProbMem probPtr ps pb ⋆
      PwqStateMem stPtr { st0 with cert := { st0.cert with err_code := errC } } sb0 ⋆ R) m' →
      Q (false, ()) m')
    (hJcut : ∀ (cutB muUseB : BitVec 64),
      muUseB = 0#64 →
      let ndTop := decodePwqNode P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs
        (st0.sp.toNat - 1)
      let pool := decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat
      ((∃ hitA : Nat, hitA < pool.len ∧
          (∀ j : Fin P.p, ndTop.raw j = 1#8 ∨ ndTop.raw j = 2#8) ∧
          (∀ j : Fin P.p, (ndTop.raw j = 1#8 → pool.beta hitA j = 0) ∧
            (ndTop.raw j = 2#8 → pool.beta hitA j ≠ 0)) ∧
          f64ValRat cutB = pool.pHi hitA ∧ f64IsFinite cutB = true) ∨
       (pool.len = st0.poolM.toNat ∧ f64ValRat cutB = pool.pHi (st0.poolM.toNat - 1) ∧
          f64IsFinite cutB = true)) →
      Jcut (cutB, muUseB, ()) m) :
    wp Γ Q X (leafTag10Slice stPtr ps.p topPtr
      (sb0.stackMmWs.getD (st0.sp.toNat - 1) 0#64) (Jcut, ())) m := by
  unfold leafTag10Slice
  let ndTop := decodePwqNode P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)
  let pool := decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat
  have hpEq := hVal.hp; have hpM := hVal.hpM
  have hStrGe : P.p ≤ bwenAlign8 P.p := pwq_n_le_align8 P.p
  have hspm1 : (st0.sp - 1#64).toNat = st0.sp.toNat - 1 := pwq_bv64_sub1 hspPos
  have hspM1Lt : st0.sp.toNat - 1 < st0.maxDepth.toNat :=
    Nat.lt_of_lt_of_le (pwq_n_sub1_lt hspPos) hspLe
  obtain ⟨Rst, hmSt⟩ := pwqState_pull_st hm
  obtain ⟨Rsa, hmSa⟩ := pwqState_pull_stackAssign hm
  obtain ⟨Rphi, hmPhi⟩ := pwqState_pull_poolPHi hm
  obtain ⟨Rbeta, hmBeta⟩ := pwqState_pull_poolBeta hm
  rw [pwq_array_i8_row_split (rBV := st0.sp - 1#64) (sBV := st0.stride)
    hsbWf.2.2.2.2.2.1 (hspm1.symm ▸ hspM1Lt) hStrEq (pwq_prod_lt hpM hmdLe), hspm1, ← htopPtr]
    at hmSa
  simp only [sep_assoc] at hmSa
  let topR := (sb0.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 P.p)).take (bwenAlign8 P.p)
  have htopRL : topR.length = bwenAlign8 P.p := pwq_i8_row_take_len hsbWf.2.2.2.2.2.1 hspM1Lt
  have hTopEq : ∀ j : Fin P.p, topR.getD j.val 0#8 = ndTop.raw j := fun j =>
    pwq_i8_row_take_getD (Nat.lt_of_lt_of_le j.isLt hStrGe)
  refine pwq_wp_group_unit fun Jerr8 hJerr8 => ?_
  have hE8 : Jerr8 () m := hJerr8 m (pwqState_st_err_full 8#64 hm (hErr 8#64))
  fsteps_straight
  refine pwq_wp_jnz_split (fun _ => hE8) (fun _ => ?_)
  fsteps_straight
  refine wp_st_ld_i64 28 st0.poolLen hmSt rfl (by decide) rfl ?_
  fsteps_straight
  refine pwq_wp_jnz_split (fun _ => hE8) (fun _ => ?_)
  refine wp_loop_inv (ts := [i64])
    (fun (jBV, ()) m1 => m1 = m ∧ jBV.toNat ≤ P.p ∧
      ∀ k : Fin P.p, k.val < jBV.toNat → ndTop.raw k = 1#8 ∨ ndTop.raw k = 2#8)
    (fun (jBV, ()) _ => P.p - jBV.toNat)
    (fun J1 hJ1 => by
      fsteps_straight; exact hJ1 (0#64, ()) m ⟨rfl, Nat.zero_le _,
        fun _ hk => absurd hk (Nat.not_lt_zero _)⟩)
    (fun J1 (jBV, ()) m1 ⟨hm1, hjLe, hFixSo⟩ ih1 => ?_)
  subst m1
  fsteps_straight
  refine pwq_wp_jnz_split (fun hjUlt => ?_) (fun hjNot => ?_)
  · have hjLt : jBV.toNat < P.p := hpEq ▸ pwq_ult_true_lt hjUlt
    have hjTop : jBV.toNat < topR.length := htopRL.symm ▸ Nat.lt_of_lt_of_le hjLt hStrGe
    have hj1 : (jBV + 1#64).toNat = jBV.toNat + 1 :=
      pwq_bv64_add1 (Nat.lt_of_lt_of_le (Nat.add_lt_add_right hjLt 1)
        (Nat.le_trans (Nat.add_le_add_right hpM 1) (by decide)))
    refine pwq_wp_group_unit fun Jnext1 hJnext1 => ?_
    fsteps_straight
    refine head_wp_load rfl (pwq_loadVal_i8_bv hjTop hmSa) ?_
    let tj := topR[jBV.toNat]'hjTop
    have htEq : tj = ndTop.raw ⟨jBV.toNat, hjLt⟩ := by
      dsimp only [tj]; rw [getElem_eq_getD topR 0#8 hjTop rfl]; exact hTopEq ⟨jBV.toNat, hjLt⟩
    have hStep1 : (tj = 1#8 ∨ tj = 2#8) → Jnext1 () m := fun h12 => hJnext1 m (by
      fsteps_straight
      refine ih1 (jBV + 1#64, ()) m (by dsimp only; rw [hj1]; exact pwq_n_sub_succ_lt hjLt)
        ⟨rfl, hj1 ▸ hjLt, fun k hk => ?_⟩
      rw [hj1] at hk
      by_cases hkj : k.val = jBV.toNat
      · have hkf : k = ⟨jBV.toNat, hjLt⟩ := Fin.ext hkj; subst hkf; rwa [← htEq]
      · exact hFixSo k (pwq_n_lt_succ_ne hk hkj))
    fsteps_straight
    refine pwq_wp_jnz_split (fun _ => ?_) (fun hEq1 => ?_)
    · fsteps_straight
      refine head_wp_load rfl (pwq_loadVal_i8_bv hjTop hmSa) ?_
      fsteps_straight
      refine pwq_wp_jnz_split (fun _ => pwqState_st_err_full 8#64 hm (hErr 8#64)) (fun hEq2 => ?_)
      exact hStep1 (Or.inr (pwq_bv8_eq_of_w32_eq (Classical.byContradiction fun hne =>
        Bool.noConfusion ((bne_iff_ne.mpr hne).symm.trans hEq2))))
    · exact hStep1 (Or.inl (pwq_bv8_eq_of_w32_eq (Classical.byContradiction fun hne =>
        Bool.noConfusion ((bne_iff_ne.mpr hne).symm.trans hEq1))))
  · have hjDone : jBV.toNat = P.p :=
      Nat.le_antisymm hjLe (Nat.le_of_not_lt (hpEq ▸ pwq_ult_false_not_lt hjNot))
    have hAllFix : ∀ k : Fin P.p, ndTop.raw k = 1#8 ∨ ndTop.raw k = 2#8 :=
      fun k => hFixSo k (by rw [hjDone]; exact k.isLt)
    fsteps_straight
    refine wp_st_ld_i64 28 st0.poolLen hmSt rfl (by decide) rfl ?_
    refine wp_loop_inv (ts := [i64, i64, i64])
      (fun (_, hitA, aBV, ()) m2 => m2 = m ∧ aBV.toNat ≤ st0.poolLen.toNat ∧
        (hitA = st0.poolLen ∨
          (hitA.toNat < st0.poolLen.toNat ∧
           ∀ j : Fin P.p, (ndTop.raw j = 1#8 → pool.beta hitA.toNat j = 0) ∧
             (ndTop.raw j = 2#8 → pool.beta hitA.toNat j ≠ 0))))
      (fun (_, _, aBV, ()) _ => st0.poolLen.toNat - aBV.toNat)
      (fun J2 hJ2 => by
        fsteps_straight
        exact hJ2 (jBV, st0.poolLen, 0#64, ()) m ⟨rfl, Nat.zero_le _, Or.inl rfl⟩)
      (fun J2 (_, hitA, aBV, ()) m2 ⟨hm2, haLe, hHitOk⟩ ih2 => ?_)
    subst m2
    fsteps_straight
    refine wp_st_ld_i64 28 st0.poolLen hmSt rfl (by decide) rfl ?_
    fsteps_straight
    refine pwq_wp_jnz_split (fun haUlt => ?_) (fun _ => ?_)
    · have haLt : aBV.toNat < st0.poolLen.toNat := pwq_ult_true_lt haUlt
      have haLtM : aBV.toNat < st0.poolM.toNat := Nat.lt_of_lt_of_le haLt hPlLe
      have ha1 : (aBV + 1#64).toNat = aBV.toNat + 1 :=
        pwq_bv64_add1 (Nat.lt_of_lt_of_le (Nat.add_lt_add_right haLtM 1)
          (Nat.le_trans (Nat.add_le_add_right hMM 1) (by decide)))
      fsteps_straight
      refine wp_st_ld_i64 8 st0.pPoolBeta hmSt rfl (by decide) rfl ?_
      fsteps_straight
      let pbPtr := st0.pPoolBeta + aBV * ps.p * 8#64
      have hpbAddr : ∀ jBV : BitVec 64, jBV.toNat < P.p →
          pbPtr + jBV * 8#64 = st0.pPoolBeta +
            BitVec.ofNat 64 (8 * (aBV.toNat * P.p + jBV.toNat)) := by
        intro jBV hjLt
        have hlt1 : aBV.toNat * P.p < 2 ^ 30 :=
          Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt haLtM) hMM) hpM)
            (by decide : pwq1MaxM * pwq1MaxP < 2 ^ 30)
        have hlt2 : aBV.toNat * P.p + jBV.toNat < 2 ^ 31 :=
          Nat.lt_of_le_of_lt
            (Nat.add_le_add (Nat.le_of_lt hlt1) (Nat.le_trans (Nat.le_of_lt hjLt) hpM))
            (by decide : 2 ^ 30 + pwq1MaxP < 2 ^ 31)
        dsimp only [pbPtr]; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hpEq]
        have h8 : (8 : Nat) % 2 ^ 64 = 8 := rfl
        rw [h8, Nat.mod_eq_of_lt (Nat.lt_trans hlt1 (by decide : 2 ^ 30 < 2 ^ 64)),
          Nat.mul_comm (aBV.toNat * P.p) 8,
          Nat.mod_eq_of_lt (pwq_n_mul8_lt64 (Nat.lt_trans hlt1 (by decide : 2 ^ 30 < 2 ^ 58))),
          Nat.mul_comm jBV.toNat 8,
          Nat.mod_eq_of_lt (pwq_n_mul8_lt64
            (Nat.lt_of_lt_of_le hjLt (Nat.le_trans hpM (by decide : pwq1MaxP ≤ 2 ^ 58)))),
          ← Nat.mul_add,
          Nat.mod_eq_of_lt (pwq_n_mul8_lt64 (Nat.lt_trans hlt2 (by decide : 2 ^ 31 < 2 ^ 58)))]
      refine wp_loop_inv (ts := [i64, .bool])
        (fun (jBV, consB, ()) m3 => m3 = m ∧ jBV.toNat ≤ P.p ∧
          (consB = true → ∀ k : Fin P.p, k.val < jBV.toNat →
            (ndTop.raw k = 1#8 → pool.beta aBV.toNat k = 0) ∧
            (ndTop.raw k = 2#8 → pool.beta aBV.toNat k ≠ 0)))
        (fun (jBV, _, ()) _ => P.p - jBV.toNat)
        (fun J3 hJ3 => by
          fsteps_straight
          exact hJ3 (0#64, true, ()) m ⟨rfl, Nat.zero_le _,
            fun _ _ hk => absurd hk (Nat.not_lt_zero _)⟩)
        (fun J3 (jBV, consB, ()) m3 ⟨hm3, hjLe3, hConsSo⟩ ih3 => ?_)
      subst m3
      fsteps_straight
      refine pwq_wp_jnz_split (fun hjUlt3 => ?_) (fun hjNot3 => ?_)
      · have hjLt3 : jBV.toNat < P.p := hpEq ▸ pwq_ult_true_lt hjUlt3
        let jF : Fin P.p := ⟨jBV.toNat, hjLt3⟩
        have hjTop3 : jBV.toNat < topR.length := htopRL.symm ▸ Nat.lt_of_lt_of_le hjLt3 hStrGe
        have hjBeta3 : aBV.toNat * P.p + jBV.toNat < sb0.poolBetaWs.length :=
          hsbWf.2.1.symm ▸ pwq_n_mul_add_lt haLtM hjLt3
        have hj13 : (jBV + 1#64).toNat = jBV.toNat + 1 :=
          pwq_bv64_add1 (Nat.lt_of_lt_of_le (Nat.add_lt_add_right hjLt3 1)
            (Nat.le_trans (Nat.add_le_add_right hpM 1) (by decide)))
        let tj := topR[jBV.toNat]'hjTop3
        let pbj := sb0.poolBetaWs[aBV.toNat * P.p + jBV.toNat]'hjBeta3
        have htEq : tj = ndTop.raw jF := by
          dsimp only [tj]; rw [getElem_eq_getD topR 0#8 hjTop3 rfl]; exact hTopEq jF
        have hpbEq : pbj = sb0.poolBetaWs.getD (aBV.toNat * P.p + jF.val) 0#64 :=
          getElem_eq_getD _ 0#64 hjBeta3 rfl
        have hpbFin : f64IsFinite pbj = true := hpbEq ▸ (hPoolFin aBV.toNat haLt).2 jF
        have hpbVal : pool.beta aBV.toNat jF = f64ValRat pbj := by
          dsimp only [pool]; rw [decodePool_beta haLt, hpbEq]
        refine pwq_wp_group_t (ts := [.bool]) fun Jc1 hJc1 => ?_
        have hAfter1 : ∀ c1 : Bool,
            (c1 = true → consB = true ∧ (ndTop.raw jF = 1#8 → pool.beta aBV.toNat jF = 0)) →
            Jc1 (c1, ()) m := fun c1 hc1 => hJc1 (c1, ()) m (by
          refine pwq_wp_group_t (ts := [.bool]) fun Jc2 hJc2 => ?_
          have hAfter2 : ∀ c2 : Bool,
              (c2 = true → consB = true ∧
                (ndTop.raw jF = 1#8 → pool.beta aBV.toNat jF = 0) ∧
                (ndTop.raw jF = 2#8 → pool.beta aBV.toNat jF ≠ 0)) →
              Jc2 (c2, ()) m := fun c2 hc2 => hJc2 (c2, ()) m (by
            fsteps_straight
            refine ih3 (jBV +
                1#64, c2, ()) m (by dsimp only; rw [hj13]; exact pwq_n_sub_succ_lt hjLt3)
              ⟨rfl, hj13 ▸ hjLt3, fun h2t k hk => ?_⟩
            obtain ⟨hcb, h1ok, h2ok⟩ := hc2 h2t
            rw [hj13] at hk
            by_cases hkj : k.val = jBV.toNat
            · have hkf : k = jF := Fin.ext hkj; subst hkf; exact ⟨h1ok, h2ok⟩
            · exact hConsSo hcb k (pwq_n_lt_succ_ne hk hkj))
          fsteps_straight
          refine head_wp_load rfl (pwq_loadVal_i8_bv hjTop3 hmSa) ?_
          fsteps_straight
          refine pwq_wp_jnz_split (fun _ => ?_) (fun hNe2 => ?_)
          · fsteps_straight
            refine head_wp_load (hpbAddr jBV hjLt3) (pwq_loadVal_f64_array64 hjBeta3 hmBeta) ?_
            fsteps_straight
            refine pwq_wp_jnz_split (fun _ => hAfter2 false (fun h => nomatch h)) (fun hNe0 => ?_)
            refine hAfter2 c1 fun hc1t => ⟨(hc1 hc1t).1, (hc1 hc1t).2, fun _ hz => ?_⟩
            rw [hpbVal] at hz
            have hcmp := (fcmpLeaf_eq_zero_iff hpbFin).mpr hz
            dsimp only [pbj] at hcmp; change fcmpLeaf .eq .d _ 0#64 = false at hNe0
            rw [hcmp] at hNe0; cases hNe0
          · refine hAfter2 c1 fun hc1t => ⟨(hc1 hc1t).1, (hc1 hc1t).2, fun h2 => ?_⟩
            have h2' : BitVec.setWidth 32 tj = 2#32 := by rw [htEq, h2]; rfl
            exact absurd h2' (by simpa [tj] using hNe2))
        fsteps_straight
        refine head_wp_load rfl (pwq_loadVal_i8_bv hjTop3 hmSa) ?_
        fsteps_straight
        refine pwq_wp_jnz_split (fun _ => ?_) (fun hNe1 => ?_)
        · fsteps_straight
          refine head_wp_load (hpbAddr jBV hjLt3) (pwq_loadVal_f64_array64 hjBeta3 hmBeta) ?_
          fsteps_straight
          refine pwq_wp_jnz_split (fun _ => hAfter1 false (fun h => nomatch h)) (fun hEq0 => ?_)
          refine hAfter1 consB fun hct => ⟨hct, fun _ => ?_⟩
          rw [hpbVal]
          refine Classical.byContradiction fun hnz => ?_
          have hne : fcmpLeaf .ne .d pbj 0#64 = true :=
            (fcmpLeaf_eq_rat_ne hpbFin f64IsFinite_zero).mpr (by rw [f64ValRat_zero]; exact hnz)
          dsimp only [pbj] at hne; change fcmpLeaf .ne .d _ 0#64 = false at hEq0
          rw [hne] at hEq0; cases hEq0
        · refine hAfter1 consB fun hct => ⟨hct, fun h1 => ?_⟩
          have h1' : BitVec.setWidth 32 tj = 1#32 := by rw [htEq, h1]; rfl
          exact absurd h1' (by simpa [tj] using hNe1)
      · have hjDone3 : jBV.toNat = P.p :=
          Nat.le_antisymm hjLe3 (Nat.le_of_not_lt (hpEq ▸ pwq_ult_false_not_lt hjNot3))
        refine pwq_wp_group_t (ts := [i64]) fun Jha hJha => ?_
        have hNextA : ∀ hitNew : BitVec 64,
            (hitNew = st0.poolLen ∨
              (hitNew.toNat < st0.poolLen.toNat ∧
               ∀ j : Fin P.p, (ndTop.raw j = 1#8 → pool.beta hitNew.toNat j = 0) ∧
                 (ndTop.raw j = 2#8 → pool.beta hitNew.toNat j ≠ 0))) →
            Jha (hitNew, ()) m := fun hitNew hOkNew => hJha (hitNew, ()) m (by
          fsteps_straight
          exact ih2 (jBV, hitNew, aBV + 1#64, ()) m
            (by dsimp only; rw [ha1]; exact pwq_n_sub_succ_lt haLt) ⟨rfl, ha1 ▸ haLt, hOkNew⟩)
        refine pwq_wp_jnz_split (fun hConsT => ?_) (fun _ => hNextA hitA hHitOk)
        fsteps_straight
        refine wp_st_ld_i64 28 st0.poolLen hmSt rfl (by decide) rfl ?_
        fsteps_straight
        refine pwq_wp_jnz_split (fun _ => hNextA aBV (Or.inr ⟨haLt,
          fun j => hConsSo hConsT j (by rw [hjDone3]; exact j.isLt)⟩))
          (fun _ => hNextA hitA hHitOk)
    · refine pwq_wp_group_t (ts := [f64]) fun Jc10 hJc10 => ?_
      have hCut10 : ∀ cutB : BitVec 64,
          ((∃ hitA : Nat, hitA < pool.len ∧
              (∀ j : Fin P.p, ndTop.raw j = 1#8 ∨ ndTop.raw j = 2#8) ∧
              (∀ j : Fin P.p, (ndTop.raw j = 1#8 → pool.beta hitA j = 0) ∧
                (ndTop.raw j = 2#8 → pool.beta hitA j ≠ 0)) ∧
              f64ValRat cutB = pool.pHi hitA ∧ f64IsFinite cutB = true) ∨
           (pool.len = st0.poolM.toNat ∧ f64ValRat cutB = pool.pHi (st0.poolM.toNat - 1) ∧
              f64IsFinite cutB = true)) →
          Jc10 (cutB, ()) m := fun cutB hcase => hJc10 (cutB, ()) m (hJcut cutB 0#64 rfl hcase)
      fsteps_straight
      refine wp_st_ld_i64 28 st0.poolLen hmSt rfl (by decide) rfl ?_
      fsteps_straight
      refine pwq_wp_jnz_split (fun hHitUlt => ?_) (fun _ => ?_)
      · have hHitLt : hitA.toNat < st0.poolLen.toNat := pwq_ult_true_lt hHitUlt
        have hHitCons : ∀ j : Fin P.p, (ndTop.raw j = 1#8 → pool.beta hitA.toNat j = 0) ∧
            (ndTop.raw j = 2#8 → pool.beta hitA.toNat j ≠ 0) := by
          rcases hHitOk with rfl | ⟨_, hc⟩
          · exact absurd hHitLt (Nat.lt_irrefl _)
          · exact hc
        have hHitM : hitA.toNat < sb0.poolPHiWs.length :=
          hsbWf.1.symm ▸ Nat.lt_of_lt_of_le hHitLt hPlLe
        fsteps_straight
        refine wp_st_ld_i64 7 st0.pPoolPHi hmSt rfl (by decide) rfl ?_
        fsteps_straight
        refine head_wp_load rfl (pwq_loadVal_f64_bv hHitM hmPhi) ?_
        let cutB := sb0.poolPHiWs[hitA.toNat]'hHitM
        have hcutEq : cutB = sb0.poolPHiWs.getD hitA.toNat 0#64 := getElem_eq_getD _ 0#64 hHitM rfl
        exact hCut10 cutB (Or.inl ⟨hitA.toNat, by rw [decodePool_len]; exact hHitLt,
          hAllFix, hHitCons, by dsimp only [pool]; rw [decodePool_pHi hHitLt, hcutEq],
          hcutEq ▸ (hPoolFin hitA.toNat hHitLt).1⟩)
      · fsteps_straight
        refine wp_st_ld_i64 28 st0.poolLen hmSt rfl (by decide) rfl ?_
        fsteps_straight
        refine wp_st_ld_i64 23 st0.poolM hmSt rfl (by decide) rfl ?_
        fsteps_straight
        refine pwq_wp_jnz_split (fun hFullB => ?_)
          (fun _ => pwqState_st_err_full 8#64 hm (hErr 8#64))
        have hFull : st0.poolLen = st0.poolM := beq_iff_eq.mp hFullB
        have hMm1 : (st0.poolM - 1#64).toNat = st0.poolM.toNat - 1 := pwq_bv64_sub1 hM1
        have hMm1L : (st0.poolM - 1#64).toNat < sb0.poolPHiWs.length :=
          hsbWf.1.symm ▸ hMm1 ▸ pwq_n_sub1_lt hM1
        fsteps_straight
        refine wp_st_ld_i64 7 st0.pPoolPHi hmSt rfl (by decide) rfl ?_
        fsteps_straight
        refine wp_st_ld_i64 23 st0.poolM hmSt rfl (by decide) rfl ?_
        fsteps_straight
        refine head_wp_load rfl (pwq_loadVal_f64_bv hMm1L hmPhi) ?_
        let cutB := sb0.poolPHiWs[(st0.poolM - 1#64).toNat]'hMm1L
        have hcutEq : cutB = sb0.poolPHiWs.getD (st0.poolM.toNat - 1) 0#64 := by
          dsimp only [cutB]; rw [getElem_eq_getD _ 0#64 hMm1L rfl, hMm1]
        have hFullLen : pool.len = st0.poolM.toNat := by
          dsimp only [pool]; rw [decodePool_len, hFull]
        have hMm1Pl : st0.poolM.toNat - 1 < st0.poolLen.toNat := by
          rw [hFull]; exact pwq_n_sub1_lt hM1
        exact hCut10 cutB (Or.inr ⟨hFullLen,
          by dsimp only [pool]; rw [decodePool_pHi hMm1Pl, hcutEq],
          hcutEq ▸ (hPoolFin (st0.poolM.toNat - 1) hMm1Pl).1⟩)

/-- Function 12: `pwq1_step_dual_leaf` WP soundness (`pwq1StepDualLeafSpec`). -/
public theorem pwq1_step_dual_leaf_wp (Γ : Env)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hEvalTop : Γ.Has "pwq1_eval_dual_top" pwq1EvalDualTopSpec) :
    ∀ xs m Q X, pwq1StepDualLeafSpec xs m Q X →
      Func.wp Γ pwq1_step_dual_leaf_body xs m Q X := by
  rintro ⟨probPtr, lam0Ptr, compPtr, certWPtr, clenW, stPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, ch, lam0Ws, compWs, certWs, st0, sb0, R, hm, hRo, hVal, hlam0L, hcompL, hclenEq,
     hclenHdr, hclen58, hpos1, hposLe, _hTag910, hTolF, _hTolNN, hsbWf, hStrEq, hKLe, hM1, hMM,
     hPlLe, hspLe, hmdLe, hLv60, hLvMinF, hCs, hCnOk, hPoolFin, hMinEff,
     ⟨hValid, hlam0F, hInv0⟩, hQ⟩
  unfold Func.wp; rw [leaf_decomp]; unfold leafHeadSlice
  have hnEq := hVal.hn; have hPtSelf := pwqPtEq_refl st0
  have hErr : ∀ errC m', (PwqProbMem probPtr ps pb ⋆
      PwqStateMem stPtr { st0 with cert := { st0.cert with err_code := errC } } sb0 ⋆ R) m' →
      Q (false, ()) m' := fun errC m' hm' =>
    hQ false { st0 with cert := { st0.cert with err_code := errC } } sb0 m' hPtSelf rfl hspLe
      rfl rfl rfl rfl hsbWf hm' (fun h => nomatch h)
  obtain ⟨Rst, hmSt⟩ := pwqState_pull_st hm
  obtain ⟨_, _, ⟨Rw, hRw⟩⟩ := pwq_certRo_lift
    (P := PwqProbMem probPtr ps pb ⋆ PwqStateMem stPtr st0 sb0)
    (by simp only [sep_assoc] at hm ⊢; exact hm) hRo
  fsteps_straight
  refine wp_st_ld_i64 30 st0.curPos hmSt rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_prob_ld_i64 0 ps.n (by simp only [sep_assoc] at hm; exact hm)
    (BitVec.add_zero probPtr).symm (by decide) rfl ?_
  fsteps_straight
  refine wp_prob_ld_i64 1 ps.p (by simp only [sep_assoc] at hm; exact hm) rfl (by decide) rfl ?_
  refine pwq_wp_group_unit fun Jerr8 hJerr8 => ?_
  have hE8 : Jerr8 () mem := hJerr8 mem (pwqState_st_err_full 8#64 hm (hErr 8#64))
  fsteps_straight
  refine wp_st_ld_i64 29 st0.sp hmSt rfl (by decide) rfl ?_
  fsteps_straight
  refine pwq_wp_jnz_split (fun _ => hE8) (fun hspNe0 => ?_)
  have hspPos : 0 < st0.sp.toNat := pwq_bv_pos_of_ne0 (fun hz => by simp [hz] at hspNe0)
  fsteps_straight
  refine pwq_wp_jnz_split (fun _ => hE8) (fun _ => ?_)
  have hpos1Lt : st0.curPos.toNat + 1 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (hclenEq ▸ hposLe) 1)
      (Nat.lt_trans (Nat.add_lt_add_right hclen58 1) (by decide))
  have hpos1Eq : (st0.curPos + 1#64).toNat = st0.curPos.toNat + 1 := pwq_bv64_add1 hpos1Lt
  have hpos1nLt : st0.curPos.toNat + 1 + P.n < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add_right (hclenEq ▸ hposLe) 1) hVal.hnM)
      (Nat.lt_trans (Nat.add_lt_add_right (Nat.add_lt_add_right hclen58 1) pwq1MaxDim) (by decide))
  have hpos1nEq : (st0.curPos + 1#64 + ps.n).toNat = st0.curPos.toNat + 1 + P.n := by
    rw [pwq_bv64_add_toNat (by rw [hpos1Eq, hnEq]; exact hpos1nLt), hpos1Eq, hnEq]
  fsteps_straight
  refine pwq_wp_jnz_split (fun _ => hE8) (fun hFitNotGt => ?_)
  have hFit : st0.curPos.toNat + 1 + P.n ≤ certWs.length := by
    have hnot := pwq_ult_false_not_lt hFitNotGt
    change ¬ clenW.toNat < (st0.curPos + 1#64 + ps.n).toNat at hnot
    rw [hclenEq, hpos1nEq] at hnot; exact Nat.le_of_not_lt hnot
  have hposM1 : (st0.curPos - 1#64).toNat = st0.curPos.toNat - 1 := pwq_bv64_sub1 hpos1
  have hposM1Lt : (st0.curPos - 1#64).toNat < certWs.length :=
    hposM1 ▸ Nat.lt_of_lt_of_le (pwq_n_sub1_lt hpos1) (hclenEq ▸ hposLe)
  have hposLtC : st0.curPos.toNat < certWs.length :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ P.n)) hFit
  fsteps_straight
  refine head_wp_load rfl (pwq_loadVal_u64_bv hposM1Lt hRw) ?_
  fsteps_straight
  refine head_wp_load rfl (pwq_loadVal_u64_bv hposLtC hRw) ?_
  let muB := certWs[st0.curPos.toNat]'hposLtC
  refine pwq_wp_group_unit fun Jerr5 hJerr5 => ?_
  have hE5 : Jerr5 () mem := hJerr5 mem (pwqState_st_err_full 5#64 hm (hErr 5#64))
  fsteps_straight
  refine pwq_wp_jnz_split (fun _ => ?_) (fun _ => hE5)
  fsteps_straight
  refine pwq_wp_jnz_split (fun _ => ?_) (fun _ => hE5)
  fsteps_straight
  refine wp_st_ld_i64 12 st0.pStackAssign hmSt rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_st_ld_i64 29 st0.sp hmSt rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_st_ld_i64 27 st0.stride hmSt rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_st_ld_i64 13 st0.pStackMm hmSt rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_st_ld_i64 29 st0.sp hmSt rfl (by decide) rfl ?_
  fsteps_straight
  have hspm1 : (st0.sp - 1#64).toNat = st0.sp.toNat - 1 := pwq_bv64_sub1 hspPos
  have hspM1Lt : (st0.sp - 1#64).toNat < sb0.stackMmWs.length :=
    hsbWf.2.2.2.2.2.2.1.symm ▸ hspm1 ▸ Nat.lt_of_lt_of_le (pwq_n_sub1_lt hspPos) hspLe
  obtain ⟨Rmm, hmMm⟩ := pwqState_pull_stackMm hm
  refine head_wp_load rfl (pwq_loadVal_u64_bv hspM1Lt hmMm) ?_
  have hmmEq : sb0.stackMmWs[(st0.sp - 1#64).toNat]'hspM1Lt =
      sb0.stackMmWs.getD (st0.sp.toNat - 1) 0#64 := by
    rw [getElem_eq_getD _ 0#64 hspM1Lt rfl, hspm1]
  rw [hmmEq]
  unfold leafCutJoinSlice
  let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
  let compId : Fin P.p → Nat := fun k =>
    if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  let ndTop := decodePwqNode P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)
  let restStack :=
    decodePwqStack P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)
  let pool := decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat
  have hStackCons : decodePwqStack P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs
    st0.sp.toNat =
      ndTop :: restStack := by rw [hStrEq]; exact pwq_decodeStack_cons hspPos
  have hInvCons : PwqPoolInv P ch lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
      st0.poolM.toNat pool (f64ValRat (certWs.getD 2 0#64)) (ndTop :: restStack) := by
    rw [← hStackCons]; exact hInv0
  refine pwq_wp_group_t (ts := [f64, f64]) fun Jcut hJcut => ?_
  have hCutPost : ∀ (cutB muUseB : BitVec 64),
      ((∃ hitA : Nat, hitA < pool.len ∧
          (∀ j : Fin P.p, ndTop.raw j = 1#8 ∨ ndTop.raw j = 2#8) ∧
          (∀ j : Fin P.p, (ndTop.raw j = 1#8 → pool.beta hitA j = 0) ∧
            (ndTop.raw j = 2#8 → pool.beta hitA j ≠ 0)) ∧
          f64ValRat cutB = pool.pHi hitA ∧ f64IsFinite cutB = true) ∨
       (pool.len = st0.poolM.toNat ∧ f64ValRat cutB = pool.pHi (st0.poolM.toNat - 1) ∧
          f64IsFinite cutB = true)) →
      Jcut (cutB, muUseB, ()) mem := fun cutB muUseB hCutCase => hJcut (cutB, muUseB, ()) mem (by
    unfold leafEvalTailSlice
    have hthPtr : certWPtr + st0.curPos * 8#64 + 8#64 =
        certWPtr + BitVec.ofNat 64 (8 * (st0.curPos.toNat + 1)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      have hp58 : st0.curPos.toNat < 2 ^ 58 := Nat.lt_of_lt_of_le hposLtC (Nat.le_of_lt hclen58)
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
      have h8 : (8 : Nat) % 2 ^ 64 = 8 := rfl
      rw [h8, Nat.mul_comm st0.curPos.toNat 8, Nat.mod_eq_of_lt (pwq_n_mul8_lt64 hp58),
        Nat.mul_add, Nat.mul_one]
    let thWs := (certWs.drop (st0.curPos.toNat + 1)).take P.n
    have hthL : thWs.length = P.n := by
      dsimp only [thWs]; rw [List.length_take, List.length_drop]
      exact Nat.min_eq_left (Nat.le_sub_of_add_le' hFit)
    have hRoSlice : PwqCertRo st0.flags lam0Ptr compPtr (certWPtr + st0.curPos * 8#64 + 8#64)
        lam0Ws compWs thWs R := hthPtr ▸ pwq_certRo_slice_cert hRo hFit
    refine head_wp_call rfl (hEvalTop (probPtr, lam0Ptr, compPtr, muUseB,
      certWPtr + st0.curPos * 8#64 + 8#64, stPtr, ()) mem _ X ?_)
    refine ⟨ps, pb, P, ch, lam0Ws, compWs, thWs, st0, sb0, R, hm, hRoSlice, hVal, hlam0L, hcompL,
      hthL, hsbWf, hStrEq, hKLe, hspPos, hspLe, hmdLe, hCs, hCnOk, hMinEff,
      ⟨hValid, hlam0F, hStrEq ▸ hInvCons.2.1 ndTop List.mem_cons_self⟩,
      fun ok1 st1 sb1 m1 hPt1 hPl1 hSp1 _ hLv1 hMin1 hPhi1 hBeta1 hSa1 hMm1 hWf1 hm1 hEvOk => ?_⟩
    refine pwq_wp_jnz_split (fun hok1 => ?_)
      (fun _ => head_wp_ret rfl (hQ false st1 sb1 m1 hPt1 hPl1
      (hSp1 ▸ hspLe) hPhi1 hBeta1 hSa1 hMm1 hWf1 hm1 (fun h => nomatch h)))
    obtain ⟨hCn1, hEvalPost⟩ := hEvOk hok1
    have hEvalPost' : PwqEvalDualTopPost P ch lam0 st0.flags st0.nComps.toNat st0.cardK.toNat
        (f64ValRat st0.deltaMin) compId ndTop thWs muUseB st1.curDualFit st1.cert.D_lo
        sb1.clGWs sb1.mpMaxWs sb1.mpCntWs sb1.cjWs sb1.dhpWs := by
      simpa only [ndTop, hStrEq] using hEvalPost
    have hDloF : f64IsFinite st1.cert.D_lo = true := hEvalPost'.2.2.2.1
    fsteps_straight
    obtain ⟨Rst1, hmSt1⟩ := pwqState_pull_st hm1
    refine wp_st_ld_f64 1 st1.cert.D_lo hmSt1 rfl (by decide) rfl ?_
    fsteps_straight
    obtain ⟨_, _, ⟨Rw1, hRw1⟩⟩ := pwq_certRo_lift
      (P := PwqProbMem probPtr ps pb ⋆ PwqStateMem stPtr st1 sb1)
      (by simp only [sep_assoc] at hm1 ⊢; exact hm1) hRo
    have h2LtC : (2#64 : BitVec 64).toNat < certWs.length :=
      Nat.lt_of_lt_of_le (by decide : 2 < pwc1HdrWords) hclenHdr
    refine head_wp_load rfl (pwq_loadVal_u64_bv (i := 2#64) h2LtC hRw1) ?_
    let tolB := certWs[2]'h2LtC
    have htolEq : tolB = certWs.getD 2 0#64 := getElem_eq_getD certWs 0#64 h2LtC rfl
    fsteps_straight
    refine head_wp_call rfl (hSubHi (cutB, st1.cert.D_lo, ()) m1 _ X fun gapHi hGapHi => ?_)
    refine pwq_wp_group_unit fun Jerr6 hJerr6 => ?_
    have hE6 : Jerr6 () m1 := hJerr6 m1 (pwqState_st_err_full 6#64 hm1 fun m2 hm2 =>
      hQ false { st1 with cert := { st1.cert with err_code := 6#64 } } sb1 m2
        hPt1 hPl1 (hSp1 ▸ hspLe) hPhi1 hBeta1 hSa1 hMm1 hWf1 hm2 (fun h => nomatch h))
    fsteps_straight
    refine pwq_wp_jnz_split (fun hGapFinB => ?_) (fun _ => hE6)
    fsteps_straight
    refine pwq_wp_jnz_split (fun hGapLeTol => ?_) (fun _ => hE6)
    have hGapF : f64IsFinite gapHi = true :=
      (f64IsFinite_iff_expMask gapHi).mpr (bne_iff_ne.mp hGapFinB)
    have hGapLe : f64ValRat cutB - f64ValRat st1.cert.D_lo ≤ f64ValRat (certWs.getD 2 0#64) :=
      pwq_r_tr (hGapHi hGapF).2.2
        (htolEq ▸ (fcmpLeaf_eq_rat_le hGapF (htolEq ▸ hTolF)).mp hGapLeTol)
    refine pwq_wp_group_t (ts := []) fun Jmin hJmin => ?_
    have hAfterMin : ∀ (minNew : BitVec 64) (m2 : Mem 64),
        f64IsFinite minNew = true →
        (PwqProbMem probPtr ps pb ⋆
          PwqStateMem stPtr { st1 with minDLo := minNew } sb1 ⋆ R) m2 →
        Jmin () m2 := fun minNew m2 hMinNewF hm2 => hJmin () m2 (by
      let st2 := { st1 with minDLo := minNew }
      have hm2S : (BwenPwqStateMem stPtr st2 ⋆
          (PwqProbMem probPtr ps pb ⋆
            (array64 st1.pPoolPHi sb1.poolPHiWs ⋆ array64 st1.pPoolBeta sb1.poolBetaWs ⋆
             array64 st1.pWork2n sb1.w2nWs ⋆ array64 st1.pColNormHi sb1.colNormHiWs ⋆
             array (t := i8) st1.pColNormOk sb1.colNormOkBs ⋆
             array (t := i8) st1.pStackAssign sb1.stackAssignBs ⋆
               array64 st1.pStackMm sb1.stackMmWs ⋆
             array64 st1.pClG sb1.clGWs ⋆ array64 st1.pMpMax sb1.mpMaxWs ⋆
               array64 st1.pMpCnt sb1.mpCntWs ⋆
             array64 st1.pCjBuf sb1.cjWs ⋆ array64 st1.pDhpBuf sb1.dhpWs ⋆
             array64 st1.pTmpBeta sb1.tmpBetaWs ⋆ R))) m2 := by
        unfold PwqStateMem at hm2; simp only [sep_assoc] at hm2 ⊢
        rw [pwq_sep_lc (PwqProbMem probPtr ps pb)] at hm2; exact hm2
      fsteps_straight
      refine wp_st_ld_i64 31 st2.leavesChecked hm2S rfl (by decide) rfl ?_
      change wp Γ Q X _ m2; rw [show st2.leavesChecked = st0.leavesChecked from hLv1]
      fsteps_straight
      let st3 := { st2 with leavesChecked := st0.leavesChecked + 1#64 }
      have hs3 := pwqSt_st_i64 31 (st0.leavesChecked + 1#64) hm2S (by decide) st3 rfl
      refine head_wp_store (val := st0.leavesChecked + 1#64) (addr := stPtr + 248#64) rfl rfl hs3
        fun m3 hm3S => ?_
      fsteps_straight
      refine wp_st_ld_i64 29 st3.sp hm3S rfl (by decide) rfl ?_
      change wp Γ Q X _ m3; rw [show st3.sp = st0.sp from hSp1]
      fsteps_straight
      let st4 := { st3 with sp := st0.sp - 1#64 }
      have hs4 := pwqSt_st_i64 29 (st0.sp - 1#64) hm3S (by decide) st4 rfl
      refine head_wp_store (val := st0.sp - 1#64) (addr := stPtr + 232#64) rfl rfl hs4
        fun m4 hm4S => ?_
      fsteps_straight
      let st5 := { st4 with curPos := st0.curPos + 1#64 + ps.n }
      have hs5 := pwqSt_st_i64 30 (st0.curPos + 1#64 + ps.n) hm4S (by decide) st5 rfl
      refine head_wp_store (val := st0.curPos + 1#64 + ps.n) (addr := stPtr + 240#64) rfl rfl hs5
        fun m5 hm5S => ?_
      have hm5 : (PwqProbMem probPtr ps pb ⋆ PwqStateMem stPtr st5 sb1 ⋆ R) m5 := by
        unfold PwqStateMem; simp only [sep_assoc] at hm5S ⊢
        rw [pwq_sep_lc (BwenPwqStateMem stPtr st5)] at hm5S; exact hm5S
      have hLvInc : (st0.leavesChecked + 1#64).toNat = st0.leavesChecked.toNat + 1 :=
        pwq_bv64_add1 (Nat.lt_trans hLv60 (by decide))
      refine head_wp_ret rfl (hQ true st5 sb1 m5 hPt1 hPl1
        (by dsimp only [st5, st4]; rw [hspm1]; exact Nat.le_trans (Nat.sub_le _ 1) hspLe)
        hPhi1 hBeta1 hSa1 hMm1 hWf1 hm5 fun _ => ?_)
      refine ⟨by
          dsimp only [st5]; rw [hpos1nEq]
          exact Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _),
        by dsimp only [st5]; rw [hpos1nEq, hclenEq]; exact hFit,
        by dsimp only [st5, st4, st3]; exact hLvInc,
        by dsimp only [st5, st4, st3, st2]; exact hMinNewF, hCn1, ?_⟩
      have hWd : ∀ β : RVec P.p,
        PwqFeas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId β →
          PwqNodeConsistentRaw ndTop β → f64ValRat st1.cert.D_lo ≤ pwqL0Obj P ch lam0 β :=
        fun β hβ hcons => pwq_eval_dual_top_weak_duality hValid
          (hInvCons.2.1 ndTop List.mem_cons_self) hEvalPost' hβ hcons
      have hSt5 : decodePwqStack P.p st5.stride.toNat sb1.stackAssignBs sb1.stackMmWs st5.sp.toNat =
          restStack := by
        dsimp only [st5, st4, st3, st2]; rw [hPt1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hStrEq,
          hspm1, hSa1, hMm1]
      have hPl5 : decodePool P.p sb1.poolPHiWs sb1.poolBetaWs st5.poolLen.toNat = pool := by
        dsimp only [st5, st4, st3, st2]; rw [hPhi1, hBeta1, hPl1]
      rw [hSt5, hPl5]
      rcases hCutCase with ⟨hitA, hHitLt, hAllFix, hHitCons, hCutEq, _⟩ | ⟨hFull, hCutEq, _⟩
      · exact pwq_poolInv_close_leaf_hit hInvCons hHitLt hAllFix hHitCons hWd (hCutEq ▸ hGapLe)
      · exact pwq_poolInv_dual_prune hInvCons hFull hM1 hWd (hCutEq ▸ hGapLe))
    have hm1S : (BwenPwqStateMem stPtr st1 ⋆
        (PwqProbMem probPtr ps pb ⋆
          (array64 st1.pPoolPHi sb1.poolPHiWs ⋆ array64 st1.pPoolBeta sb1.poolBetaWs ⋆
           array64 st1.pWork2n sb1.w2nWs ⋆ array64 st1.pColNormHi sb1.colNormHiWs ⋆
           array (t := i8) st1.pColNormOk sb1.colNormOkBs ⋆
           array (t := i8) st1.pStackAssign sb1.stackAssignBs ⋆ array64 st1.pStackMm sb1.stackMmWs ⋆
           array64 st1.pClG sb1.clGWs ⋆ array64 st1.pMpMax sb1.mpMaxWs ⋆
             array64 st1.pMpCnt sb1.mpCntWs ⋆
           array64 st1.pCjBuf sb1.cjWs ⋆ array64 st1.pDhpBuf sb1.dhpWs ⋆
           array64 st1.pTmpBeta sb1.tmpBetaWs ⋆ R))) m1 := by
      unfold PwqStateMem at hm1; simp only [sep_assoc] at hm1 ⊢
      rw [pwq_sep_lc (PwqProbMem probPtr ps pb)] at hm1; exact hm1
    have hWrMin : wp Γ Q X (.let_ ⟨.add i64, (.var stPtr, .imm 280, ())⟩ fun a =>
        .store (t := f64) (.var st1.cert.D_lo) (.var a.1) (.jump Jmin ())) m1 := by
      fsteps_straight
      have hsM := pwqSt_st_f64 35 st1.cert.D_lo hm1S (by decide)
        { st1 with minDLo := st1.cert.D_lo } rfl
      refine head_wp_store (val := st1.cert.D_lo) (addr := stPtr +
          280#64) rfl rfl hsM fun m2 hm2S => ?_
      refine hAfterMin st1.cert.D_lo m2 hDloF ?_
      unfold PwqStateMem; simp only [sep_assoc] at hm2S ⊢
      rw [pwq_sep_lc (BwenPwqStateMem stPtr _)] at hm2S; exact hm2S
    refine pwq_wp_group_unit fun Jwr hJwr => ?_
    have hWr : Jwr () m1 := hJwr m1 hWrMin
    fsteps_straight
    refine wp_st_ld_i64 31 st1.leavesChecked hm1S rfl (by decide) rfl ?_
    rw [hLv1]
    fsteps_straight
    refine pwq_wp_jnz_split (fun _ => hWr) (fun hLvNe0 => ?_)
    have hLvPos : 0 < st0.leavesChecked.toNat :=
      pwq_bv_pos_of_ne0 (fun hz => by simp [hz] at hLvNe0)
    fsteps_straight
    refine wp_st_ld_f64 35 st1.minDLo hm1S rfl (by decide) rfl ?_
    fsteps_straight
    refine pwq_wp_jnz_split (fun _ => hWr)
      (fun _ => hAfterMin st1.minDLo m1 (hMin1 ▸ hLvMinF hLvPos)
      hm1))
  fsteps_straight
  refine pwq_wp_jnz_split (fun _ => ?_) (fun _ => ?_)
  · unfold leafTag9Slice
    fsteps_straight
    refine wp_st_ld_i64 28 st0.poolLen hmSt rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_st_ld_i64 23 st0.poolM hmSt rfl (by decide) rfl ?_
    fsteps_straight
    refine pwq_wp_jnz_split (fun _ => pwqState_st_err_full 8#64 hm (hErr 8#64)) (fun hEqM => ?_)
    have hFull : st0.poolLen = st0.poolM := pwq_bv64_eq_of_bne_false hEqM
    have hMm1 : (st0.poolM - 1#64).toNat = st0.poolM.toNat - 1 := pwq_bv64_sub1 hM1
    have hMm1L : (st0.poolM - 1#64).toNat < sb0.poolPHiWs.length :=
      hsbWf.1.symm ▸ hMm1 ▸ pwq_n_sub1_lt hM1
    fsteps_straight
    refine wp_st_ld_i64 7 st0.pPoolPHi hmSt rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_st_ld_i64 23 st0.poolM hmSt rfl (by decide) rfl ?_
    fsteps_straight
    obtain ⟨Rphi, hmPhi⟩ := pwqState_pull_poolPHi hm
    refine head_wp_load rfl (pwq_loadVal_f64_bv hMm1L hmPhi) ?_
    let cutB := sb0.poolPHiWs[(st0.poolM - 1#64).toNat]'hMm1L
    have hcutEq : cutB = sb0.poolPHiWs.getD (st0.poolM.toNat - 1) 0#64 := by
      dsimp only [cutB]; rw [getElem_eq_getD _ 0#64 hMm1L rfl, hMm1]
    have hFullLen : pool.len = st0.poolM.toNat := by dsimp only [pool]; rw [decodePool_len, hFull]
    have hMm1Pl : st0.poolM.toNat - 1 < st0.poolLen.toNat := by
      rw [hFull]; exact pwq_n_sub1_lt hM1
    exact hCutPost cutB muB (Or.inr ⟨hFullLen,
      by dsimp only [pool]; rw [decodePool_pHi hMm1Pl, hcutEq],
      hcutEq ▸ (hPoolFin (st0.poolM.toNat - 1) hMm1Pl).1⟩)
  · exact leaf_tag10_wp hm hVal hsbWf hStrEq hM1 hMM hPlLe hspPos hspLe hmdLe hPoolFin rfl hErr
      (fun cutB muUseB _ hcase => hCutPost cutB muUseB hcase)

#assert_std3 pwq1_dual_fit_lo_wp
#assert_std3 pwq1_eval_dual_top_wp
#assert_std3 pwq1_step_dual_leaf_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Dual
