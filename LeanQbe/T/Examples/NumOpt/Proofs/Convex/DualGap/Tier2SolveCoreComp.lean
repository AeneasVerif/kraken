/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2IdentMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2Math
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.CoreMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2BlockRate
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2SolveCore
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualGap.Tier2SolveCoreComp`: Guaranteed `return true` for `bwen_vsolv_solve_core`

Proves `bwen_vsolv_solve_core_t2_dual_gap_wp` (`bwenVsolvSolveCoreT2DualGapSpec`, `<= std3`,
zero `maxHeartbeats` overrides): under `T2.BudgetOk s0 H0 cfg.tol maxItersEff`,
`bwen_vsolv_solve_core` UNCONDITIONALLY returns `true` with `st'.cert.certified = 1#64`,
`st'.cert.errCode = 0#64`, and `UnifiedCertWitness` for `ELITIST_L12`, `GROUP_SGL`, `BWEN`,
and heterogeneous Tier-2 block mixes!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2SolveCoreComp

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.VerifiedSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.VerifiedSolveCore
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2PreNormRate
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2RateHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2BlockRate
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SolveCore
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Math
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2IdentMath
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

private structure BoxP (P : Prop) : Prop where
  unbox : P

private c0_subexpr! solveCorePostPreNormSubT2DG from bwen_vsolv_solve_core_body at
  [to_group 1, entry,
   to_call "bwen_validate_prob", callSkip 1, to_jnz 1, jnzT,
   to_jnz 2, jnzF,
   to_group 1, entry,
   to_jnz 1, jnzT, to_jnz 1, jnzT,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_jnz 1, jnzF, to_group 1, body 0,
   to_call "bwen_vsolv_precompute_norms", callSkip 1, to_jnz 1, jnzT]

private c0_subexpr! solveCoreExitSubT2DG from solveCorePostPreNormSubT2DG at
  [to_group, body 0, to_group, body 0, to_jnz, jnzF, to_call "bwen_vsolv_refresh_residual"]

private c0_subexpr! solveCoreAfterBlkSubT2DG from solveCorePostPreNormSubT2DG at
  [to_group, body 0, to_group, body 0, to_jnz, jnzT, to_call "bwen_vsolv_monotone_block_cycle",
    callSkip 1]

public section

/-! ## 1. Pure Tier-2 Dual-Gap Loop Invariant & Post-Loop Refresh Math -/

private def T2DgLoopInv {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (H0 tolVal : Rat) (K k : Nat) (betaWs : List (BitVec 64)) : Prop :=
  let βk : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  (∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true) ∧
  P.BoxFeas βk ∧
  (if k < K then
    ∃ sk : Fin P.effNg → Rat,
      P.NormBounds βk sk ∧
      P.unifiedObj βk sk - P.unifiedObj T2.βstar T2.sStar ≤
        ratPow T2.R.q_blk k * H0 + T2.R.E_cyc / (1 - T2.R.q_blk)
   else
    Tier2InactiveIdentified P T2.βstar T2.sStar βk ∧
    ∃ sk : Fin P.effNg → Rat,
      P.NormBounds βk sk ∧
      P.unifiedObj βk sk - P.unifiedObj T2.βstar T2.sStar ≤
        2 * T2.primalTargetPreFinal tolVal)

private theorem t2Dg_headroom_of_gap {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {H0 : Rat} {β : RVec P.p} {s : Fin P.effNg → Rat}
    (hHead : P.unifiedObj T2.βstar T2.sStar + H0 + T2.R.E_cyc / (1 - T2.R.q_blk) +
      (P.p : Rat) * T2.R.E_step_blk + T2.R.E_virt ≤ (T2.R.ρMin / 2) * ratSq T2.R.M_β)
    (hBox : P.BoxFeas β) (hs : P.NormBounds β s)
    (hGap : P.unifiedObj β s - P.unifiedObj T2.βstar T2.sStar ≤
      H0 + T2.R.E_cyc / (1 - T2.R.q_blk)) :
    Tier2Headroom T2.R P.p P.effNg β s := by
  refine ⟨hBox, hs, ?_⟩
  have hEffLe : (P.effNg : Rat) ≤ (P.p : Rat) := by
    apply Rat.natCast_le_natCast.mpr; unfold UnifiedProb.effNg
    have := P.hp.1; have := P.hng; split <;> omega
  have hvNN : 0 ≤ 2 * T2.R.M_w * (T2.R.T0_sgl / pow2Nat 100) :=
    Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) T2.R.hMw)
      (rat_div_nonneg (Rat.le_of_lt T2.R.T0_sgl_pos) (pow2Nat_pos 100))
  have hEffVirt : (P.effNg : Rat) * (2 * T2.R.M_w * (T2.R.T0_sgl / pow2Nat 100)) ≤ T2.R.E_virt := by
    unfold Tier2BlockRegime.E_virt; exact Rat.mul_le_mul_of_nonneg_right hEffLe hvNN
  grind

private theorem t2Dg_loopInv_init {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {s0 : Fin P.effNg → Rat} {H0 tolVal : Rat} {K : Nat} {betaWs0 : List (BitVec 64)}
    (hs0 : P.NormBounds (optZeroClamp P) s0)
    (hH0 : P.unifiedObj (optZeroClamp P) s0 - P.unifiedObj T2.βstar T2.sStar ≤ H0)
    (hKpos : 0 < K) (hStart : Tier2StartOk P betaWs0) :
    T2DgLoopInv T2 H0 tolVal K 0 betaWs0 := by
  obtain ⟨sβ0, hsβ0, hle⟩ := hStart.2.2 s0 hs0
  have hFlNN : 0 ≤ T2.R.E_cyc / (1 - T2.R.q_blk) :=
    rat_div_nonneg T2.R.E_cyc_nonneg (by have := T2.R.q_blk_bounds.2; grind)
  refine ⟨hStart.1, hStart.2.1, ?_⟩
  simp only [hKpos, ↓reduceIte]
  refine ⟨sβ0, hsβ0, ?_⟩; rw [ratPow_zero]; grind

private theorem t2Dg_loopInv_step_pre {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {H0 tolVal : Rat} {K k : Nat} {cn2Ws gfrobWs betaWs betaWs' : List (BitVec 64)}
    (hk1 : k + 1 < K) (hH0nn : 0 ≤ H0)
    (hHead : P.unifiedObj T2.βstar T2.sStar + H0 + T2.R.E_cyc / (1 - T2.R.q_blk) +
      (P.p : Rat) * T2.R.E_step_blk + T2.R.E_virt ≤ (T2.R.ρMin / 2) * ratSq T2.R.M_β)
    (hcn2 : ColNorm2Tier2Ok P cn2Ws) (hgfrob : GrpFrobOk P T2.R.M_X gfrobWs)
    (hInv : T2DgLoopInv T2 H0 tolVal K k betaWs)
    (hStep : P.ng > 0 → Tier2CycleProgress P cn2Ws gfrobWs betaWs betaWs') :
    T2DgLoopInv T2 H0 tolVal K (k + 1) betaWs' := by
  have hkLt : k < K := by omega
  rcases hInv with ⟨hβkFin, hBoxK, hIf⟩
  simp only [hkLt, ↓reduceIte] at hIf
  rcases hIf with ⟨sk, hsk, hGapK⟩
  have ⟨hq0, hq1⟩ := T2.R.q_blk_bounds
  have hqLe1 := ratPow_le_one hq0 (Rat.le_of_lt hq1) k
  have hGap0 : P.unifiedObj (fun j => f64ValRat (betaWs.getD j.val 0#64)) sk -
      P.unifiedObj T2.βstar T2.sStar ≤ H0 + T2.R.E_cyc / (1 - T2.R.q_blk) := by
    have hm := Rat.mul_le_mul_of_nonneg_right hqLe1 hH0nn; grind
  have hHeadK := t2Dg_headroom_of_gap T2 hHead hBoxK hsk hGap0
  obtain ⟨hβ'Fin, hBox', s', hs', hContract⟩ := hStep T2.hngPos T2.R sk hcn2 hgfrob hβkFin hHeadK
  refine ⟨hβ'Fin, hBox', ?_⟩
  simp only [hk1, ↓reduceIte]
  exact ⟨s', hs',
    contractive_floor_step hq0 hq1 hGapK (hContract T2.βstar T2.sStar T2.hsc.2.1 T2.hsc.2.2.1)⟩

private theorem t2Dg_preFinal_ready {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {H0 tolVal : Rat} {K k : Nat} {betaWs : List (BitVec 64)}
    (hkLast : k + 1 = K) (hH0nn : 0 ≤ H0)
    (hHead : P.unifiedObj T2.βstar T2.sStar + H0 + T2.R.E_cyc / (1 - T2.R.q_blk) +
      (P.p : Rat) * T2.R.E_step_blk + T2.R.E_virt ≤ (T2.R.ρMin / 2) * ratSq T2.R.M_β)
    (hFloor : T2.R.E_cyc / (1 - T2.R.q_blk) < T2.primalTargetPreFinal tolVal)
    (hEfin : T2.E_final_cyc ≤ T2.primalTargetPreFinal tolVal)
    (hIter : T2.iterBound H0 tolVal ≤ K)
    (hInv : T2DgLoopInv T2 H0 tolVal K k betaWs) :
    let βk : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
    (∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true) ∧
    ∃ sk : Fin P.effNg → Rat,
      Tier2Headroom T2.R P.p P.effNg βk sk ∧
      0 ≤ T2.primalTargetPreFinal tolVal ∧
      P.unifiedObj βk sk - P.unifiedObj T2.βstar T2.sStar ≤ T2.primalTargetPreFinal tolVal ∧
      T2.primalTargetPreFinal tolVal + T2.E_final_cyc ≤ T2.ε_ident := by
  have hkLt : k < K := by omega
  rcases hInv with ⟨hβkFin, hBoxK, hIf⟩
  simp only [hkLt, ↓reduceIte] at hIf
  rcases hIf with ⟨sk, hsk, hGapK⟩
  have ⟨hq0, hq1⟩ := T2.R.q_blk_bounds
  have hqLe1 := ratPow_le_one hq0 (Rat.le_of_lt hq1) k
  have hGap0 : P.unifiedObj (fun j => f64ValRat (betaWs.getD j.val 0#64)) sk -
      P.unifiedObj T2.βstar T2.sStar ≤ H0 + T2.R.E_cyc / (1 - T2.R.q_blk) := by
    have hm := Rat.mul_le_mul_of_nonneg_right hqLe1 hH0nn; grind
  have hHeadK := t2Dg_headroom_of_gap T2 hHead hBoxK hsk hGap0
  have hFlNN : 0 ≤ T2.R.E_cyc / (1 - T2.R.q_blk) :=
    rat_div_nonneg T2.R.E_cyc_nonneg (by grind)
  have hHit : ratPow T2.R.q_blk k * H0 + T2.R.E_cyc / (1 - T2.R.q_blk) ≤
      T2.primalTargetPreFinal tolVal :=
    T2.R.codeIterBound_hit hH0nn hFloor (by unfold Tier2DualGapRegime.iterBound at hIter; omega)
  have h2Pre : 2 * T2.primalTargetPreFinal tolVal ≤ T2.ε_ident := by
    unfold Tier2DualGapRegime.primalTargetPreFinal
    have hmin : min ((tolVal - T2.E_cert_t2) / ((1 + 4 * u64) * T2.C_dual_t2)) T2.ε_ident ≤
      T2.ε_ident := by
      change (if _ then _ else _) ≤ _; split <;> grind
    grind
  exact ⟨hβkFin, sk, hHeadK, by grind, Rat.le_trans hGapK hHit, by grind⟩

private theorem t2Dg_refresh_bounds {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {betaWs rWsF : List (BitVec 64)}
    (hBetaFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hBox : P.BoxFeas (fun c => f64ValRat (betaWs.getD c.val 0#64)))
    (hRefBd : ∀ M_r : Rat, 0 ≤ M_r →
      (∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true) →
      (∀ i : Fin P.n, (P.y i).abs + finSum (fun c : Fin P.p =>
        (P.X i c * f64ValRat (betaWs.getD c.val 0#64)).abs) ≤ M_r) →
      2 * M_r + 2 * (P.p : Rat) * eta64 < pow2Z 900 →
      ∀ i : Fin P.n, f64IsFinite (rWsF.getD i.val 0#64) = true ∧
        (f64ValRat (rWsF.getD i.val 0#64) - P.res (fun c =>
          f64ValRat (betaWs.getD c.val 0#64)) i).abs ≤
          2 * (P.p : Rat) * u64 * M_r + 2 * (P.p : Rat) * eta64) :
    let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
    ∀ i : Fin P.n,
      f64IsFinite (rWsF.getD i.val 0#64) = true ∧
      (f64ValRat (rWsF.getD i.val 0#64)).abs ≤ T2.boxReg.M_rHat ∧
      (f64ValRat (rWsF.getD i.val 0#64) - P.res β i).abs ≤ T2.R.δ_r0 := by
  intro β i
  have hβBd : ∀ c : Fin P.p, (β c).abs ≤ T2.R.M_β := fun c => by
    have ⟨hloC, hhiC⟩ := hBox c; rw [T2.hlo c] at hloC; rw [T2.hhi c] at hhiC
    unfold loSat at hloC; unfold hiSat at hhiC
    have ⟨hbLo, hbHi⟩ := T2.hboxBd c
    rw [rat_abs_le_iff] at hbLo hbHi ⊢; exact ⟨by grind, by grind⟩
  have htr := tier2_refresh_residual_drift T2.R hβBd
  have hr := hRefBd T2.R.M_r htr.1 hBetaFin htr.2.1 htr.2.2.1 i
  have hδ0 : (f64ValRat (rWsF.getD i.val 0#64) - P.res β i).abs ≤ T2.R.δ_r0 := by
    unfold Tier2BlockRegime.δ_r0; exact hr.2
  have hresMr : (P.res β i).abs ≤ T2.R.M_r := by
    have h1 := htr.2.1 i
    have h2 : (P.res β i).abs ≤ (P.y i).abs + finSum (fun c : Fin P.p => (P.X i c * β c).abs) := by
      unfold UnifiedProb.res vecSub UnifiedProb.matVec
      have htri := rat_abs_add_le (P.y i) (-finSum (fun c : Fin P.p => P.X i c * β c))
      rw [show P.y i + -finSum (fun c : Fin P.p =>
        P.X i c * β c) = P.y i - finSum (fun c : Fin P.p => P.X i c * β c) by grind,
        rat_abs_neg] at htri
      have habs := finSum_abs_le_l1 (fun c : Fin P.p => P.X i c * β c); unfold l1Norm at habs; grind
    exact Rat.le_trans h2 h1
  have htri := rat_abs_add_le (f64ValRat (rWsF.getD i.val 0#64) - P.res β i) (P.res β i)
  rw [show f64ValRat (rWsF.getD i.val 0#64) - P.res β i + P.res β i =
    f64ValRat (rWsF.getD i.val 0#64) by grind] at htri
  have hδLe : T2.R.δ_r0 ≤ T2.boxReg.δ_rMax := by
    unfold Tier2BlockRegime.δ_r0 BwenBoxRegime.δ_rMax
    change 2 * (P.p : Rat) * u64 * T2.R.M_r + 2 * (P.p : Rat) * eta64 ≤
      12 * (P.p : Rat) * u64 * T2.R.M_r + 6 * (P.p : Rat) * eta64
    have :=
      Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt u64_pos)) htr.1
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt eta64_pos); grind
  have hMrEq : T2.boxReg.M_r = T2.R.M_r := rfl
  have hMrHat : (f64ValRat (rWsF.getD i.val 0#64)).abs ≤ T2.boxReg.M_rHat := by
    unfold BwenBoxRegime.M_rHat; rw [hMrEq]; grind
  exact ⟨hr.1, hMrHat, hδ0⟩

/-! ## 2. Post-PreNorm Loop + Final Certification WP (`t2_dg_post_prenorm_wp`) -/

private theorem t2_dg_post_loop_exit_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hRefr : Γ.Has "bwen_vsolv_refresh_residual" bwenVsolvRefreshResidualSpec)
    (hRescaleT2 : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaT2CompSpec)
    (hCheckValT2 : Γ.Has "bwen_check_cert_validated" bwenCheckCertValidatedT2CompSpec)
    {probPtr cfgPtr stPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {H0 : Rat} {K : Nat} {cfg : BwenVsolvCfgStruct}
    {st stL : BwenVsolvStateStruct} {sbL : VsolvBufs} {Rm : Mem 64 → Prop} {ml : Mem 64}
    (hVal : ValidatedProb ps pb P) (htolF : f64IsFinite cfg.tol = true) (htolNN : 0 ≤
      f64ValRat cfg.tol)
    (hIdentFp : T2.E_ident_fp ≤ T2.δ_sc / 4) (hEcertLt : T2.E_cert_t2 < f64ValRat cfg.tol)
    (hpBetaNe : st.pBeta ≠ 0#64) (hpThetaNe : st.pTheta ≠ 0#64) (hpW2nNe : st.pWork2n ≠ 0#64)
    (hPtrsL : VsolvPtrsEq stL st) (hWfL : VsolvBufsWf P.n P.p P.ng stL sbL)
    (hmL : FullMem probPtr ps pb cfgPtr cfg stPtr stL sbL Rm ml)
    (hInvK : T2DgLoopInv T2 H0 (f64ValRat cfg.tol) K K sbL.betaWs)
    (hQP : BoxP (∀ (st' : BwenVsolvStateStruct) (sb' : VsolvBufs) (m' : Mem 64),
      VsolvPtrsEq st' st → VsolvBufsWf P.n P.p P.ng st' sb' →
      FullMem probPtr ps pb cfgPtr cfg stPtr st' sb' Rm m' →
      st'.cert.certified = 1#64 → st'.cert.errCode = 0#64 →
      UnifiedCertWitness P sb'.betaWs cfg.tol st'.cert.D_lo st'.cert.P_hi st'.cert.gap_hi →
      Q (true, ()) m')) :
    wp Γ Q X (solveCoreExitSubT2DG probPtr cfgPtr stPtr stL.pBeta stL.pR) ml := by
  unfold solveCoreExitSubT2DG
  rcases hInvK with ⟨hBetaFinL, hBoxL, hIfK⟩
  simp only [Nat.lt_irrefl, ↓reduceIte] at hIfK
  rcases hIfK with ⟨hIdentL, sL, hsL, hObjL⟩
  have hTargetL : P.unifiedObj (fun c => f64ValRat (sbL.betaWs.getD c.val 0#64)) sL -
      P.unifiedObj T2.βstar T2.sStar ≤
      min ((f64ValRat cfg.tol - T2.E_cert_t2) / ((1 + 4 * u64) * T2.C_dual_t2)) T2.ε_ident := by
    unfold Tier2DualGapRegime.primalTargetPreFinal at hObjL; grind
  have hObjIdent : P.unifiedObj (fun c => f64ValRat (sbL.betaWs.getD c.val 0#64)) sL -
      P.unifiedObj T2.βstar T2.sStar ≤ T2.ε_ident := by
    have hmin : min ((f64ValRat cfg.tol -
      T2.E_cert_t2) / ((1 + 4 * u64) * T2.C_dual_t2)) T2.ε_ident ≤ T2.ε_ident := by
      change (if _ then _ else _) ≤ _; split <;> grind
    exact Rat.le_trans hTargetL hmin
  have hβNearL := t2_near_of_obj_le_ident T2 hBoxL hsL hObjIdent
  let Rref : Mem 64 → Prop :=
    BwenVsolvCfgMem cfgPtr cfg ⋆ BwenVsolvStateMem stPtr stL ⋆
    array64 stL.pTheta sbL.thetaWs ⋆ array (t := i8) stL.pScreen sbL.scrBs ⋆
    array64 stL.pColNorm2 sbL.cn2Ws ⋆ array64 stL.pColNormHi sbL.cnhWs ⋆
    array64 stL.pGrpFrob sbL.gfrobWs ⋆ array64 stL.pWork2n sbL.w2nWs ⋆
    array64 stL.pBetaPrev sbL.betaPrevWs ⋆ array64 stL.pBetaTmp sbL.betaTmpWs ⋆
    array64 stL.pRTmp sbL.rTmpWs ⋆ Rm
  refine head_wp_call (vs := (probPtr, stL.pBeta, stL.pR, ())) rfl
    (hRefr (probPtr, stL.pBeta, stL.pR, ()) ml _ X
      ⟨ps, pb, P, sbL.betaWs, sbL.rWs, Rref,
        by unfold FullMem VsolvStateMem at hmL; dsimp only [Rref]; exact sep_cast hmL (by sep_perm),
        hVal, hWfL.1, hWfL.2.2.2.2.2.2.1, fun rWsF mF1 hrFL hmF1 hRefBd => ?_⟩)
  have hRefδ := t2Dg_refresh_bounds T2 hBetaFinL hBoxL hRefBd
  let sbF1 : VsolvBufs := { sbL with rWs := rWsF }
  have hWfF1 : VsolvBufsWf P.n P.p P.ng stL sbF1 :=
    ⟨hWfL.1, hWfL.2.1, hWfL.2.2.1, hWfL.2.2.2.1, hWfL.2.2.2.2.1,
     hWfL.2.2.2.2.2.1, hrFL, hWfL.2.2.2.2.2.2.2⟩
  have hmF1' : FullMem probPtr ps pb cfgPtr cfg stPtr stL sbF1 Rm mF1 := by
    unfold FullMem VsolvStateMem; dsimp only [Rref] at hmF1; exact sep_cast hmF1 (by sep_perm)
  have hmF1V := fullMem_view.mp hmF1'
  have hstLBetaNe : stL.pBeta ≠ 0#64 := hPtrsL.1.symm ▸ hpBetaNe
  have hstLThetaNe : stL.pTheta ≠ 0#64 := hPtrsL.2.1.symm ▸ hpThetaNe
  have hstLW2nNe : stL.pWork2n ≠ 0#64 := hPtrsL.2.2.2.2.2.2.2.1.symm ▸ hpW2nNe
  sym =>
    fsteps_nogrp
    ftactic =>
      let Rres : Mem 64 → Prop :=
        BwenVsolvCfgMem cfgPtr cfg ⋆ VsolvStateRest stPtr stL ⋆
        array (t := i8) stL.pScreen sbF1.scrBs ⋆ array64 stL.pColNorm2 sbF1.cn2Ws ⋆
        array64 stL.pColNormHi sbF1.cnhWs ⋆ array64 stL.pGrpFrob sbF1.gfrobWs ⋆
        array64 stL.pWork2n sbF1.w2nWs ⋆ array64 stL.pBetaPrev sbF1.betaPrevWs ⋆
        array64 stL.pBetaTmp sbF1.betaTmpWs ⋆ array64 stL.pRTmp sbF1.rTmpWs ⋆ Rm
      refine head_wp_call (vs := (probPtr, stL.pBeta, stL.pR, stL.pTheta, stPtr, ())) rfl
        (hRescaleT2 (probPtr, stL.pBeta, stL.pR, stL.pTheta, stPtr, ()) mF1 _ X
          ⟨ps, pb, P, T2, sbF1.betaWs, sbF1.rWs, sbF1.thetaWs, stL.cert, Rres,
            by unfold FullMem at hmF1'; rw [vsolvStateMem_split_cert] at hmF1'
               dsimp only [Rres]; exact sep_cast hmF1' (by sep_perm),
            hVal, hstLBetaNe, hWfF1.1, hrFL, hWfF1.2.1, hBetaFinL, hBoxL, hIdentL, hβNearL,
              hIdentFp,
            hRefδ, fun thWsF certF mF2 hthL hmF2 hThEq => ?_⟩)
      let stF2 : BwenVsolvStateStruct := { stL with cert := certF }
      let sbF2 : VsolvBufs := { sbF1 with thetaWs := thWsF }
      have hWfF2 : VsolvBufsWf P.n P.p P.ng stF2 sbF2 := ⟨hWfF1.1, hthL, hWfF1.2.2⟩
      have hmF2' : FullMem probPtr ps pb cfgPtr cfg stPtr stF2 sbF2 Rm mF2 := by
        unfold FullMem; rw [vsolvStateMem_split_cert]
        dsimp only [VsolvStateRest, Rres] at hmF2 ⊢; exact sep_cast hmF2 (by sep_perm)
      have hmF2V := fullMem_view.mp hmF2'
      dsimp only
      sym =>
        fsteps_nogrp
        ftactic =>
          let Rcc : Mem 64 → Prop :=
            BwenVsolvCfgMem cfgPtr cfg ⋆ VsolvStateRest stPtr stF2 ⋆
            array (t := i8) stF2.pScreen sbF2.scrBs ⋆ array64 stF2.pColNorm2 sbF2.cn2Ws ⋆
            array64 stF2.pColNormHi sbF2.cnhWs ⋆ array64 stF2.pGrpFrob sbF2.gfrobWs ⋆
            array64 stF2.pR sbF2.rWs ⋆ array64 stF2.pBetaPrev sbF2.betaPrevWs ⋆
            array64 stF2.pBetaTmp sbF2.betaTmpWs ⋆ array64 stF2.pRTmp sbF2.rTmpWs ⋆ Rm
          refine head_wp_call
            (vs := (probPtr, stF2.pBeta, stF2.pTheta, cfg.tol, stF2.pWork2n, stPtr, ())) rfl
            (hCheckValT2 (probPtr, stF2.pBeta, stF2.pTheta, cfg.tol, stF2.pWork2n, stPtr,
              ()) mF2 _ X
              ⟨ps, pb, P, T2, sL, sbF2.betaWs, sbF2.thetaWs, sbF2.w2nWs, stF2.cert, Rcc,
                by unfold FullMem at hmF2'; rw [vsolvStateMem_split_cert] at hmF2'
                   dsimp only [Rcc]; exact sep_cast hmF2' (by sep_perm),
                hVal, hstLBetaNe, hstLThetaNe, hstLW2nNe, hWfF2.1, hthL, hWfF2.2.2.2.2.2.2.2.1,
                htolF, htolNN, hBetaFinL, hBoxL, hsL, hIdentL, hIdentFp, hEcertLt, hTargetL,
                fun i => ⟨(hThEq i).1, by dsimp only [sbF2]; rw [(hThEq i).2]; exact (hRefδ i).2.1,
                  by dsimp only [sbF2]; rw [(hThEq i).2]; exact (hRefδ i).2.2⟩,
                fun w2nF certF3 mF3 hw2nL hmF3 hcert3 herr3 hw3 => ?_⟩)
          let stF3 : BwenVsolvStateStruct := { stF2 with cert := certF3 }
          let sbF3 : VsolvBufs := { sbF2 with w2nWs := w2nF }
          have hWfF3 : VsolvBufsWf P.n P.p P.ng stF3 sbF3 :=
            ⟨hWfF2.1, hWfF2.2.1, hWfF2.2.2.1, hWfF2.2.2.2.1, hWfF2.2.2.2.2.1,
             hWfF2.2.2.2.2.2.1, hWfF2.2.2.2.2.2.2.1, hw2nL, hWfF2.2.2.2.2.2.2.2.2⟩
          have hmF3' : FullMem probPtr ps pb cfgPtr cfg stPtr stF3 sbF3 Rm mF3 := by
            unfold FullMem; rw [vsolvStateMem_split_cert]
            dsimp only [VsolvStateRest, Rcc] at hmF3 ⊢; exact sep_cast hmF3 (by sep_perm)
          dsimp only
          sym =>
            fsteps
            tactic => exact hQP.unbox stF3 sbF3 mF3 hPtrsL hWfF3 hmF3' hcert3 herr3 hw3

private theorem t2_dg_after_blk_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hRescale : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaSpec)
    (hCheckVal : Γ.Has "bwen_check_cert_validated" bwenCheckCertValidatedSpec)
    (hRefr : Γ.Has "bwen_vsolv_refresh_residual" bwenVsolvRefreshResidualSpec)
    {probPtr cfgPtr stPtr maxIters checkEveryW sc md : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {H0 : Rat} {K : Nat} {cfg : BwenVsolvCfgStruct}
    {st stL : BwenVsolvStateStruct} {sb1 sbL1 : VsolvBufs}
    {Rm : Mem 64 → Prop} {Jw : Cont [i64]} {mL1 : Mem 64}
    (hVal : ValidatedProb ps pb P) (hMaxEq : maxIters.toNat = K)
    (hPtrsL : VsolvPtrsEq stL st) (hItLt : stL.iters.toNat < K)
    (hCn2_1 : sbL1.cn2Ws = sb1.cn2Ws) (hGf_1 : sbL1.gfrobWs = sb1.gfrobWs)
    (hWfL1 : VsolvBufsWf P.n P.p P.ng stL sbL1)
    (hmL1' : FullMem probPtr ps pb cfgPtr cfg stPtr stL sbL1 Rm mL1)
    (hInv1 : T2DgLoopInv T2 H0 (f64ValRat cfg.tol) K (stL.iters.toNat + 1) sbL1.betaWs)
    (ihW : ∀ (n' : Nat) (xs : Tup Val [i64]) (mN : Mem 64), n' < K - stL.iters.toNat →
      (∃ (stN : BwenVsolvStateStruct) (sbN : VsolvBufs),
        VsolvPtrsEq stN st ∧ stN.iters.toNat ≤ K ∧ n' = K - stN.iters.toNat ∧
        sbN.cn2Ws = sb1.cn2Ws ∧ sbN.gfrobWs = sb1.gfrobWs ∧
        VsolvBufsWf P.n P.p P.ng stN sbN ∧
        FullMem probPtr ps pb cfgPtr cfg stPtr stN sbN Rm mN ∧
        T2DgLoopInv T2 H0 (f64ValRat cfg.tol) K stN.iters.toNat sbN.betaWs) → Jw xs mN)
    (hQP : BoxP (∀ (st' : BwenVsolvStateStruct) (sb' : VsolvBufs) (m' : Mem 64),
      VsolvPtrsEq st' st → VsolvBufsWf P.n P.p P.ng st' sb' →
      FullMem probPtr ps pb cfgPtr cfg stPtr st' sb' Rm m' →
      st'.cert.certified = 1#64 → st'.cert.errCode = 0#64 →
      UnifiedCertWitness P sb'.betaWs cfg.tol st'.cert.D_lo st'.cert.P_hi st'.cert.gap_hi →
      Q (true, ()) m')) :
    wp Γ Q X (solveCoreAfterBlkSubT2DG probPtr cfgPtr stPtr checkEveryW (Jw, ()) sc md) mL1 := by
  unfold solveCoreAfterBlkSubT2DG
  have hmL1V := fullMem_view.mp hmL1'
  let stL1 : BwenVsolvStateStruct := { stL with iters := stL.iters + 1#64 }
  have hItAdd : stL1.iters.toNat = stL.iters.toNat + 1 :=
    bv64_add1_toNat stL.iters (by have := maxIters.isLt; omega)
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_bind_mem_fresh
        (P := FullMem probPtr ps pb cfgPtr cfg stPtr stL1 sbL1 Rm)
        (by apply fullMem_view.mpr; dsimp only [stL1]; framecalc)
        fun mL1' hmL1'' => ?_
      have hWfL1' : VsolvBufsWf P.n P.p P.ng stL1 sbL1 := hWfL1
      refine wp_join_group (ts := [i64])
        (fun _ mN =>
          ∃ (stN : BwenVsolvStateStruct) (sbN : VsolvBufs),
            VsolvPtrsEq stN st ∧ stN.iters = stL1.iters ∧
            sbN.betaWs = sbL1.betaWs ∧ sbN.cn2Ws = sb1.cn2Ws ∧ sbN.gfrobWs = sb1.gfrobWs ∧
            VsolvBufsWf P.n P.p P.ng stN sbN ∧
            FullMem probPtr ps pb cfgPtr cfg stPtr stN sbN Rm mN)
        (fun _ (scN, ()) mN ⟨stN, sbN, hPtrsN, hItN, hBN, hCn2N, hGfN, hWfN, hmN⟩ => ?_)
        (fun Jnx hJnx => ?_)
      · sym =>
          fsteps_nogrp
          tactic =>
            refine ihW (K - stN.iters.toNat) (scN, ()) mN
              (by rw [hItN, hItAdd]; omega)
              ⟨stN, sbN, hPtrsN, by rw [hItN, hItAdd]; omega, rfl, hCn2N, hGfN, hWfN, hmN,
                hItN ▸ hBN ▸ (hItAdd.symm ▸ hInv1)⟩
      refine wp_join0_same_unit (fun _ => ?_) (fun Jck hJck => ?_)
      rotate_left 1
      · sym =>
          fsteps_nogrp
          all_goals tactic =>
            first | exact hJck | exact ⟨stL1, sbL1, hPtrsL, rfl, rfl, hCn2_1, hGf_1, hWfL1', hmL1''⟩
      have hmL1'V := fullMem_view.mp hmL1''
      sym =>
        fsteps_nogrp
        ftactic =>
          refine head_wp_call (vs := (probPtr, stL1.pBeta, stL1.pR, ())) rfl
            (hRefr _ _ _ X (mk_refresh_spec hVal hWfL1' hmL1'' fun rWsC mC hWfC hmC => ?_))
          let sbC1 : VsolvBufs := { sbL1 with rWs := rWsC }
          have hmCV := fullMem_view.mp hmC
          sym =>
            fsteps_nogrp
            ftactic =>
              refine head_wp_call (vs := (probPtr, stL1.pBeta, stL1.pR, stL1.pTheta, stPtr, ())) rfl
                (hRescale _ _ _ X (mk_rescale_spec hVal hWfC hmC fun okR thWsC certC mC2 hWfC2
                  hmC2 => ?_))
              let stC2 : BwenVsolvStateStruct := { stL1 with cert := certC }
              let sbC2 : VsolvBufs := { sbC1 with thetaWs := thWsC }
              cases okR
              · sym =>
                  fsteps_nogrp;
                  tactic => exact ⟨stC2, sbC2, hPtrsL, rfl, rfl, hCn2_1, hGf_1, hWfC2, hmC2⟩
              have hmC2V := fullMem_view.mp hmC2
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine head_wp_call
                    (vs := (probPtr, stL1.pBeta, stL1.pTheta, cfg.tol, stL1.pWork2n, stPtr, ())) rfl
                    (hCheckVal _ _ _ X (mk_checkVal_spec hVal hWfC2 hmC2 fun okC w2nC certC3 mC3
                      hWfC3 hmC3 hokC => ?_))
                  let stC3 : BwenVsolvStateStruct := { stC2 with cert := certC3 }
                  let sbC3 : VsolvBufs := { sbC2 with w2nWs := w2nC }
                  cases okC
                  · sym =>
                      fsteps_nogrp;
                      tactic => exact ⟨stC3, sbC3, hPtrsL, rfl, rfl, hCn2_1, hGf_1, hWfC3, hmC3⟩
                  · sym =>
                      fsteps_nogrp
                      tactic =>
                        obtain ⟨hcert, herr, _, _, _, hw⟩ := hokC rfl
                        exact hQP.unbox stC3 sbC3 mC3 hPtrsL hWfC3 hmC3 hcert herr hw

private theorem t2_dg_post_prenorm_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hRescale : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaSpec)
    (hRescaleT2 : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaT2CompSpec)
    (hCheckVal : Γ.Has "bwen_check_cert_validated" bwenCheckCertValidatedSpec)
    (hCheckValT2 : Γ.Has "bwen_check_cert_validated" bwenCheckCertValidatedT2CompSpec)
    (hRefr : Γ.Has "bwen_vsolv_refresh_residual" bwenVsolvRefreshResidualSpec)
    (hSafeStart : Γ.Has "bwen_vsolv_safeguarded_start" bwenVsolvSafeguardedStartTier2Spec)
    (hMonoBlk : Γ.Has "bwen_vsolv_monotone_block_cycle" bwenVsolvMonotoneBlockCycleTier2Spec)
    (hMonoIdent : Γ.Has "bwen_vsolv_monotone_block_cycle" bwenVsolvMonotoneBlockCycleT2IdentSpec)
    {probPtr cfgPtr stPtr maxIters checkEveryW : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {s0 : Fin P.effNg → Rat} {H0 : Rat}
    {cfg : BwenVsolvCfgStruct} {st st1 : BwenVsolvStateStruct} {sb1 : VsolvBufs}
    {Rm : Mem 64 → Prop} {m1 : Mem 64}
    (hVal : ValidatedProb ps pb P)
    (hMaxEq : maxIters.toNat = bwenVsolvMaxItersEff cfg)
    (hBud : T2.BudgetOk s0 H0 cfg.tol (bwenVsolvMaxItersEff cfg))
    (hpBetaNe : st.pBeta ≠ 0#64) (hpThetaNe : st.pTheta ≠ 0#64) (hpW2nNe : st.pWork2n ≠ 0#64)
    (hPtrs1 : VsolvPtrsEq st1 st) (hIt1Z : st1.iters = 0#64)
    (hWf1 : VsolvBufsWf P.n P.p P.ng st1 sb1)
    (hm1 : FullMem probPtr ps pb cfgPtr cfg stPtr st1 sb1 Rm m1)
    (hCn2 : ColNorm2Tier2Ok P sb1.cn2Ws) (hGf : GrpFrobOk P T2.R.M_X sb1.gfrobWs)
    (hColdB : cfg.warmStart = 0#32 →
      ∀ j : Fin P.p, sb1.betaWs.getD j.val 0#64 =
        ivClamp0 (pb.loWs.getD j.val 0#64) (pb.hiWs.getD j.val 0#64))
    (hQP : BoxP (∀ (st' : BwenVsolvStateStruct) (sb' : VsolvBufs) (m' : Mem 64),
      VsolvPtrsEq st' st → VsolvBufsWf P.n P.p P.ng st' sb' →
      FullMem probPtr ps pb cfgPtr cfg stPtr st' sb' Rm m' →
      st'.cert.certified = 1#64 → st'.cert.errCode = 0#64 →
      UnifiedCertWitness P sb'.betaWs cfg.tol st'.cert.D_lo st'.cert.P_hi st'.cert.gap_hi →
      Q (true, ()) m')) :
    wp Γ Q X (solveCorePostPreNormSubT2DG probPtr cfgPtr stPtr maxIters checkEveryW) m1 := by
  unfold solveCorePostPreNormSubT2DG
  rcases hBud with ⟨htolF, htolNN, _hK63, hs0, hH0, hH0nn, hHead, hIdentFp, hEcertLt, hFloor, hEfin,
    hIter⟩
  let K := bwenVsolvMaxItersEff cfg
  have hKpos : 0 < K := by unfold K; unfold Tier2DualGapRegime.iterBound at hIter; omega
  have hm1V := fullMem_view.mp hm1
  sym =>
    fsteps_nogrp
    ftactic => {
  refine wp_join0
    (fun mS =>
      ∃ (stS : BwenVsolvStateStruct) (sbS : VsolvBufs),
        VsolvPtrsEq stS st ∧ stS.iters = 0#64 ∧
        sbS.cn2Ws = sb1.cn2Ws ∧ sbS.gfrobWs = sb1.gfrobWs ∧
        VsolvBufsWf P.n P.p P.ng stS sbS ∧
        FullMem probPtr ps pb cfgPtr cfg stPtr stS sbS Rm mS ∧
        Tier2StartOk P sbS.betaWs)
    (fun _ mS ⟨stS, sbS, hPtrsS, hItS, hCn2S, hGfS, hWfS, hmS, hStartS⟩ => ?_)
    (fun Jmain hJmain => ?_)
  rotate_left 1
  · sym =>
      fsteps_nogrp
      · ftactic =>
          refine head_wp_call (vs := (probPtr, cfgPtr, stPtr, ())) rfl
            (hSafeStart (probPtr, cfgPtr, stPtr, ()) _ _ X
              ⟨ps, pb, P, cfg, st1, sb1, Rm, hm1, hVal, hWf1,
                fun okS stS sbS mS h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hit
                    _ hCn2S _ hGfS _ _ hWfS hmS hT hF => ?_⟩)
          have hPtrsS : VsolvPtrsEq stS st :=
            vsolvPtrsEq_trans ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ hPtrs1
          cases okS
          · sym =>
              fsteps_nogrp
              tactic =>
                exact ⟨stS, sbS, hPtrsS, hit.trans hIt1Z, hCn2S, hGfS, hWfS, hmS, (hF rfl).2⟩
          · sym =>
              fsteps_nogrp
              tactic =>
                obtain ⟨hcert, herr, _, _, _, hw⟩ := hT rfl
                exact hQP.unbox stS sbS mS hPtrsS hWfS hmS hcert herr hw
      · ftactic =>
          have hwsEq : cfg.warmStart = 0#32 := by assumption
          have hStartCold : Tier2StartOk P sb1.betaWs :=
            tier2StartOk_of_zeroClamp hVal (fun k => hColdB hwsEq k)
          refine head_wp_call (vs := (probPtr, st1.pBeta, st1.pR, ())) rfl
            (hRefr _ _ _ X (mk_refresh_spec hVal hWf1 hm1 fun rWs3 m3 hWf3 hm3 => ?_))
          let sb3 : VsolvBufs := { sb1 with rWs := rWs3 }
          have hm3V := fullMem_view.mp hm3
          sym =>
            fsteps_nogrp
            ftactic =>
              refine head_wp_call (vs := (probPtr, st1.pBeta, st1.pR, st1.pTheta, stPtr, ())) rfl
                (hRescale _ _ _ X (mk_rescale_spec hVal hWf3 hm3 fun okR thWs4 cert4 m4 hWf4 hm4 =>
                  ?_))
              let st4 : BwenVsolvStateStruct := { st1 with cert := cert4 }
              let sb4 : VsolvBufs := { sb3 with thetaWs := thWs4 }
              cases okR
              · sym =>
                  fsteps_nogrp;
                  tactic => exact ⟨st4, sb4, hPtrs1, hIt1Z, rfl, rfl, hWf4, hm4, hStartCold⟩
              have hm4V := fullMem_view.mp hm4
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine head_wp_call (vs :=
                    (probPtr, st1.pBeta, st1.pTheta, cfg.tol, st1.pWork2n, stPtr, ())) rfl
                    (hCheckVal _ _ _ X (mk_checkVal_spec hVal hWf4 hm4 fun okC w2n5 cert5 m5 hWf5
                      hm5 hokC => ?_))
                  let st5 : BwenVsolvStateStruct := { st4 with cert := cert5 }
                  let sb5 : VsolvBufs := { sb4 with w2nWs := w2n5 }
                  cases okC
                  · sym =>
                      fsteps_nogrp;
                      tactic => exact ⟨st5, sb5, hPtrs1, hIt1Z, rfl, rfl, hWf5, hm5, hStartCold⟩
                  · sym =>
                      fsteps_nogrp
                      tactic =>
                        obtain ⟨hcert, herr, _, _, _, hw⟩ := hokC rfl
                        exact hQP.unbox st5 sb5 m5 hPtrs1 hWf5 hm5 hcert herr hw
  have hLoop0 : T2DgLoopInv T2 H0 (f64ValRat cfg.tol) K 0 sbS.betaWs :=
    t2Dg_loopInv_init T2 hs0 hH0 hKpos hStartS
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_group (ts := [i64])
        (fun n (_, ()) ml =>
          ∃ (stL : BwenVsolvStateStruct) (sbL : VsolvBufs),
            VsolvPtrsEq stL st ∧ stL.iters.toNat ≤ K ∧ n = K - stL.iters.toNat ∧
            sbL.cn2Ws = sb1.cn2Ws ∧ sbL.gfrobWs = sb1.gfrobWs ∧
            VsolvBufsWf P.n P.p P.ng stL sbL ∧
            FullMem probPtr ps pb cfgPtr cfg stPtr stL sbL Rm ml ∧
            T2DgLoopInv T2 H0 (f64ValRat cfg.tol) K stL.iters.toNat sbL.betaWs)
        (fun Jw n (sc, ()) ml ihW ⟨stL, sbL, hPtrsL, hItLe, hnEq, hCn2L, hGfL, hWfL, hmL, hInvL⟩ =>
          ?_)
        (fun Jw hJw => ?_)
      rotate_left 1
      · sym =>
          fsteps_nogrp
          tactic =>
            have h0 : stS.iters.toNat = 0 := by rw [hItS]; rfl
            exact hJw K (0#64, ()) mS
              ⟨stS, sbS, hPtrsS, by omega, by omega, hCn2S, hGfS, hWfS, hmS, h0.symm ▸ hLoop0⟩
      have hmLV := fullMem_view.mp hmL
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hItLt : stL.iters.toNat < K := by
              have : stL.iters.toNat < maxIters.toNat := by assumption
              omega
            by_cases hNextLt : stL.iters.toNat + 1 < K
            · refine head_wp_call (vs := (probPtr, stPtr, ())) rfl
                (hMonoBlk _ _ _ X ⟨ps, pb, P, stL, sbL, BwenVsolvCfgMem cfgPtr cfg ⋆ Rm,
                  sep_cast hmL (by unfold FullMem; sep_perm), hVal, hWfL,
                  fun md sbL1 mL1 _ _ hCn2_1 _ hGf_1 _ _ _ hWfL1 hmL1 _ hT2C =>
                    t2_dg_after_blk_wp (maxIters := maxIters) (K :=
                      K) hRescale hCheckVal hRefr T2 hVal hMaxEq
                      hPtrsL hItLt (hCn2_1.trans hCn2L) (hGf_1.trans hGfL) hWfL1
                      (sep_cast hmL1 (by unfold FullMem; sep_perm))
                      (t2Dg_loopInv_step_pre T2 hNextLt hH0nn hHead hCn2 hGf hInvL
                        (hCn2L ▸ hGfL ▸ hT2C))
                      (hnEq ▸ ihW) hQP⟩)
            · have hkLast : stL.iters.toNat + 1 = K := by omega
              obtain ⟨hβFinK, sk, hHeadK, hPreNN, hObjPre, hPreIdent⟩ :=
                t2Dg_preFinal_ready T2 hkLast hH0nn hHead hFloor hEfin hIter hInvL
              refine head_wp_call (vs := (probPtr, stPtr, ())) rfl
                (hMonoIdent _ _ _ X ⟨ps, pb, P, T2, stL, sbL, BwenVsolvCfgMem cfgPtr cfg ⋆ Rm,
                  sk, T2.primalTargetPreFinal (f64ValRat cfg.tol),
                  sep_cast hmL (by unfold FullMem; sep_perm), hVal, hWfL,
                  hCn2L ▸ hCn2, hGfL ▸ hGf, hβFinK, hHeadK, hPreNN, hObjPre, hPreIdent, hIdentFp,
                  fun md sbL1 mL1 _ _ hCn2_1 _ hGf_1 _ _ _ hWfL1 hmL1 hβFin1 hBox1 hIdent1 ⟨s1, hs1,
                    hObj1⟩ =>
                    t2_dg_after_blk_wp (maxIters := maxIters) (K :=
                      K) hRescale hCheckVal hRefr T2 hVal hMaxEq
                      hPtrsL hItLt (hCn2_1.trans hCn2L) (hGf_1.trans hGfL) hWfL1
                      (sep_cast hmL1 (by unfold FullMem; sep_perm))
                      ⟨hβFin1, hBox1, by
                        simp only [hkLast, Nat.lt_irrefl, ↓reduceIte];
                        exact ⟨hIdent1, s1, hs1, by grind⟩⟩
                      (hnEq ▸ ihW) hQP⟩)
        · ftactic =>
            have hItEq : stL.iters.toNat = K := by
              have hnot : ¬(stL.iters.toNat < maxIters.toNat) := by assumption
              omega
            exact t2_dg_post_loop_exit_wp hRefr hRescaleT2 hCheckValT2 T2 hVal htolF htolNN
              hIdentFp hEcertLt hpBetaNe hpThetaNe hpW2nNe hPtrsL hWfL hmL (hItEq ▸ hInvL) hQP
    }

/-! ## 3. Top-Level `bwen_vsolv_solve_core_t2_dual_gap_wp` (`<= std3`) -/

/-- **Guaranteed `return true` Tier-2 Dual-Gap Termination WP for `bwen_vsolv_solve_core`
(`<= std3`, zero `maxHeartbeats` overrides):** -/
public theorem bwen_vsolv_solve_core_t2_dual_gap_wp (Γ : Env)
    (hValidate : Γ.Has "bwen_validate_prob" bwenValidateProbSpec)
    (hRescale : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaSpec)
    (hRescaleT2 : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaT2CompSpec)
    (hCheckVal : Γ.Has "bwen_check_cert_validated" bwenCheckCertValidatedSpec)
    (hCheckValT2 : Γ.Has "bwen_check_cert_validated" bwenCheckCertValidatedT2CompSpec)
    (hRefr : Γ.Has "bwen_vsolv_refresh_residual" bwenVsolvRefreshResidualSpec)
    (hPreNorm : Γ.Has "bwen_vsolv_precompute_norms" bwenVsolvPrecomputeNormsTier2Spec)
    (hMonoBlk : Γ.Has "bwen_vsolv_monotone_block_cycle" bwenVsolvMonotoneBlockCycleTier2Spec)
    (hMonoIdent : Γ.Has "bwen_vsolv_monotone_block_cycle" bwenVsolvMonotoneBlockCycleT2IdentSpec)
    (hSafeStart : Γ.Has "bwen_vsolv_safeguarded_start" bwenVsolvSafeguardedStartTier2Spec) :
    ∀ xs m Q X, bwenVsolvSolveCoreT2DualGapSpec xs m Q X →
      Func.wp Γ bwen_vsolv_solve_core_body xs m Q X := by
  rintro ⟨probPtr, cfgPtr, stPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, T2, s0, H0, cfg, st, sb, Rm, hm, hpNe, hcfgNe, hstNe, hpBetaNe, hpThetaNe, hpW2nNe,
      hVal, hWf, hBud, hQ⟩
  have hQP : BoxP (∀ (st' : BwenVsolvStateStruct) (sb' : VsolvBufs) (m' : Mem 64),
      VsolvPtrsEq st' st → VsolvBufsWf P.n P.p P.ng st' sb' →
      FullMem probPtr ps pb cfgPtr cfg stPtr st' sb' Rm m' →
      st'.cert.certified = 1#64 → st'.cert.errCode = 0#64 →
      UnifiedCertWitness P sb'.betaWs cfg.tol st'.cert.D_lo st'.cert.P_hi st'.cert.gap_hi →
      Q (true, ()) m') := ⟨hQ⟩
  clear hQ
  have htolF := hBud.1; have htolNN := hBud.2.1
  have hPn : ps.n.toNat = P.n := hVal.1; have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPng : ps.nGroups.toNat = P.ng := hVal.2.2.1; have hPpMax : P.p ≤ bwenMaxDim := P.hp.2
  have hloL : pb.loWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hhiL : pb.hiWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLens : ps.n.toNat ≤ bwenMaxDim → ps.p.toNat ≤ bwenMaxDim →
      pb.xWs.length = ps.n.toNat * ps.p.toNat ∧ pb.yWs.length = ps.n.toNat ∧
      pb.lpWs.length = ps.p.toNat ∧ pb.lnWs.length = ps.p.toNat ∧
      pb.rhoWs.length = ps.p.toNat ∧ pb.loWs.length = ps.p.toNat ∧
      pb.hiWs.length = ps.p.toNat ∧
      (ps.nGroups.toNat > 0 → ps.nGroups.toNat ≤ ps.p.toNat →
        pb.gPtrWs.length = ps.nGroups.toNat + 1 ∧
        pb.gKindWs.length = ps.nGroups.toNat ∧
        pb.gWws.length = ps.nGroups.toNat) := fun _ _ =>
    ⟨hPn ▸ hPp ▸ hVal.2.2.2.2.2.2.2.2.2.2.2.1, hPn ▸ hVal.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hPp ▸ hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hPp ▸ hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hPp ▸ hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hPp ▸ hloL, hPp ▸ hhiL,
     fun hgt _ => hPng ▸ hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hPng ▸ hgt)⟩
  unfold Func.wp bwen_vsolv_solve_core_body
  refine wp_join0_same False (fun _ hF => False.elim hF) (fun Jbad1 hJbad1 => ?_)
  refine head_wp_call (vs := (probPtr, ())) rfl
    (hValidate (probPtr, ()) mem _ X ⟨fun h0 => absurd h0 hpNe, fun _ =>
      ⟨ps, pb, BwenVsolvCfgMem cfgPtr cfg ⋆ VsolvStateMem stPtr st sb ⋆ Rm,
        sep_cast hm (by sep_perm), hLens, fun okV hokV => ?_⟩⟩)
  cases okV
  · exact absurd (hokV.mpr ⟨P, hVal⟩) Bool.false_ne_true
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join0_same False (fun _ hF => False.elim hF) (fun Jbad2 hJbad2 => ?_)
      have hmV := fullMem_view.mp hm
      sym =>
        fsteps_nogrp
        · ftactic =>
            refine wp_join_same (ts := [i64])
              (fun (maxIters, ()) => maxIters.toNat = bwenVsolvMaxItersEff cfg)
              (fun _ (maxIters, ()) hMaxEq => ?_) (fun Jmi hJmi => ?_)
            rotate_left 1
            · sym =>
                fsteps_nogrp
                · tactic =>
                    unfold bwenVsolvMaxItersEff;
                    have h0 : cfg.maxIters = 0#64 := (by assumption); simp [h0]
                · tactic =>
                    unfold bwenVsolvMaxItersEff;
                    have hne : cfg.maxIters ≠ 0#64 := (by assumption); simp [hne]
            refine wp_join_same_uncond (ts := [i64]) (fun _ (chkFreq, ()) => ?_) (fun Jcf hJcf =>
              ?_)
            rotate_left 1
            · sym => fsteps_nogrp; all_goals tactic => exact hJcf _
            sym =>
              fsteps_nogrp
              ftactic =>
                let st0 : BwenVsolvStateStruct := { st with iters := 0#64 }
                have hWf0 : VsolvBufsWf P.n P.p P.ng st0 sb := hWf
                refine wp_bind_mem_fresh
                  (P := FullMem probPtr ps pb cfgPtr cfg stPtr st0 sb Rm)
                  (by apply fullMem_view.mpr; dsimp only [st0]; framecalc)
                  fun m0 hm0 => ?_
                refine wp_loop_inv_mu (ts := [i64])
                  (fun (j, ()) ml => j.toNat ≤ P.p ∧
                    ∃ (scrBs' : List (BitVec 8)) (betaWs' : List (BitVec 64)),
                      scrBs'.length = P.p ∧ betaWs'.length = P.p ∧
                      (cfg.warmStart = 0#32 →
                        ∀ k : Fin P.p, k.val < j.toNat →
                          betaWs'.getD k.val 0#64 =
                            ivClamp0 (pb.loWs.getD k.val 0#64) (pb.hiWs.getD k.val 0#64)) ∧
                      FullMem probPtr ps pb cfgPtr cfg stPtr st0
                        { sb with scrBs := scrBs', betaWs := betaWs' } Rm ml)
                  (fun (j, ()) => P.p - j.toNat)
                  (fun Ji hJi => by
                    sym =>
                      fsteps; tactic =>
                      exact ⟨Nat.zero_le _, sb.scrBs, sb.betaWs, hWf0.2.2.1, hWf0.1, fun _ _ h =>
                        by simp at h, hm0⟩)
                  (fun Ji (j, ()) ml ⟨hjLe, scrBs', betaWs', hscrL, hbetaL, hbetaEq, hml⟩ ihI => ?_)
                have hmlV := fullMem_view.mp hml
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hjLt : j.toNat < P.p := by omega
                      refine wp_join0
                        (fun mA => ∃ betaWs'' : List (BitVec 64),
                          betaWs''.length = P.p ∧
                          (cfg.warmStart = 0#32 →
                            ∀ k : Fin P.p, k.val < j.toNat + 1 →
                              betaWs''.getD k.val 0#64 =
                                ivClamp0 (pb.loWs.getD k.val 0#64) (pb.hiWs.getD k.val 0#64)) ∧
                          FullMem probPtr ps pb cfgPtr cfg stPtr st0
                            { sb with scrBs := scrBs'.set j.toNat 0#8, betaWs := betaWs'' } Rm mA)
                        (fun _ mA ⟨betaWs'', hbL'', hbEq'', hmA⟩ => ?_) (fun Jws hJws => ?_)
                      · sym =>
                          fsteps_nogrp
                          · tactic =>
                              have hj1 := bv64_add1_toNat j (by
                              unfold bwenMaxDim at hPpMax;
                              omega); rw [hj1]; omega
                          · tactic =>
                              have hj1 := bv64_add1_toNat j (by unfold bwenMaxDim at hPpMax; omega)
                              exact ⟨by rw [hj1]; omega, scrBs'.set j.toNat 0#8, betaWs'',
                                by simp [hscrL], hbL'', fun h0 k hk =>
                                  hbEq'' h0 k (by rw [hj1] at hk; exact hk), hmA⟩
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hC :=
                              hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨j.toNat, hjLt⟩
                            have hloG := getElem_eq_getD pb.loWs 0#64 (i := j.toNat) (j :=
                              j.toNat) (by omega) rfl
                            have hhiG := getElem_eq_getD pb.hiWs 0#64 (i := j.toNat) (j :=
                              j.toNat) (by omega) rfl
                            have hloN' := hloG ▸ decodeLoBound_not_nan hC.2.2.2.2.2.2.1
                            have hhiN' := hhiG ▸ decodeHiBound_not_nan hC.2.2.2.2.2.2.2
                            refine wp_join_same (ts := [f64])
                              (fun (v, ()) =>
                                v =
                                ivClamp0 (pb.loWs.getD j.toNat 0#64) (pb.hiWs.getD j.toNat 0#64))
                              (fun _ (v, ()) hv => ?_) (fun Jcl hJcl => ?_)
                            · sym =>
                                fsteps_nogrp
                                tactic =>
                                  have hidx := bv64_mul8_div8 j (by
                                    unfold bwenMaxDim at hPpMax;
                                    omega)
                                  refine ⟨betaWs'.set j.toNat v, by simp [hbetaL], fun h0 k hk =>
                                    ?_, ?_⟩
                                  · by_cases hkj : k.val = j.toNat
                                    · rw [hkj, getD_set_self betaWs' j.toNat v 0#64 (by omega), hv]
                                    · rw [getD_set_ne betaWs' j.toNat k.val v 0#64 (by omega)];
                                        exact hbetaEq h0 k (by omega)
                                  · apply fullMem_view.mpr; rw [← hidx]; framecalc
                            · refine wp_join0_same False (fun _ hF =>
                                False.elim hF) (fun Jnan hJnan => ?_)
                              sym =>
                                fsteps_nogrp
                                · tactic =>
                                    have hltT : fcmpLeaf .lt .d 0#64 (pb.loWs.getD j.toNat 0#64) =
                                      true := by rw [← hloG]; exact (by assumption)
                                    dsimp only [ivClamp0]; rw [hltT]; simp only [↓reduceIte];
                                      exact hloG
                                · tactic =>
                                    have hltF : fcmpLeaf .lt .d 0#64 (pb.loWs.getD j.toNat 0#64) =
                                      false := by rw [← hloG]; exact (by assumption)
                                    have hgtT : fcmpLeaf .gt .d 0#64 (pb.hiWs.getD j.toNat 0#64) =
                                      true := by rw [← hhiG]; exact (by assumption)
                                    dsimp only [ivClamp0]; rw [hltF, hgtT];
                                      simp only [Bool.false_eq_true, ↓reduceIte]; exact hhiG
                                · tactic =>
                                    have hltF : fcmpLeaf .lt .d 0#64 (pb.loWs.getD j.toNat 0#64) =
                                      false := by rw [← hloG]; exact (by assumption)
                                    have hgtF : fcmpLeaf .gt .d 0#64 (pb.hiWs.getD j.toNat 0#64) =
                                      false := by rw [← hhiG]; exact (by assumption)
                                    dsimp only [ivClamp0]; rw [hltF, hgtF]; rfl
                        · tactic =>
                            refine ⟨betaWs', hbetaL, fun h0 => absurd h0 (by assumption), ?_⟩
                            apply fullMem_view.mpr; framecalc
                  · ftactic =>
                      let sbInit : VsolvBufs := { sb with scrBs := scrBs', betaWs := betaWs' }
                      have hWfInit : VsolvBufsWf P.n P.p P.ng st0 sbInit :=
                        ⟨hbetaL, hWf0.2.1, hscrL, hWf0.2.2.2⟩
                      refine wp_join0
                        (fun mP =>
                          ∃ (stP : BwenVsolvStateStruct) (sbP : VsolvBufs),
                            VsolvPtrsEq stP st ∧ stP.iters = 0#64 ∧
                            sbP.betaWs = betaWs' ∧ VsolvBufsWf P.n P.p P.ng stP sbP ∧
                            FullMem probPtr ps pb cfgPtr cfg stPtr stP sbP Rm mP)
                        (fun _ mP ⟨stP, sbP, hPtrsP, hItPZ, hBwsP, hWfP2, hmP⟩ => ?_)
                        (fun Jpre hJpre => ?_)
                      rotate_left 1
                      · sym =>
                          fsteps_nogrp
                          · ftactic =>
                              refine head_wp_call
                                (vs :=
                                  (probPtr, st0.pBeta, st0.pTheta, cfg.tol, st0.pWork2n, stPtr,
                                  ())) rfl
                                (hCheckVal _ _ _ X (mk_checkVal_spec hVal hWfInit hml fun okC w2nC
                                  certC mC hWfC hmC hOkC => ?_))
                              let stC : BwenVsolvStateStruct := { st0 with cert := certC }
                              let sbC : VsolvBufs := { sbInit with w2nWs := w2nC }
                              cases okC
                              · sym =>
                                  fsteps_nogrp;
                                  tactic =>
                                  exact ⟨stC, sbC, vsolvPtrsEq_refl st, rfl, rfl, hWfC, hmC⟩
                              · sym =>
                                  fsteps_nogrp
                                  tactic =>
                                    obtain ⟨hcert, herr, _, _, _, hw⟩ := hOkC rfl
                                    exact hQP.unbox stC sbC mC (vsolvPtrsEq_refl st) hWfC hmC hcert
                                      herr hw
                          · tactic =>
                              exact ⟨st0, sbInit, vsolvPtrsEq_refl st, rfl, rfl, hWfInit, hml⟩
                      peel_blocks
                      refine head_wp_call (vs := (probPtr, stPtr, ())) rfl
                        (hPreNorm (probPtr, stPtr, ()) mP _ X
                          ⟨ps, pb, P, stP, sbP, BwenVsolvCfgMem cfgPtr cfg ⋆ Rm,
                            sep_cast hmP (by unfold FullMem; sep_perm), hVal, hWfP2,
                            fun okPre st1 sb1 m1 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hit
                                _ _ _ _ hB1 _ _ _ _ _ _ _ hWf1 hm1 hCompPre hSoundPre => ?_⟩)
                      have hX200 : ∀ (i : Fin P.n) (j : Fin P.p), (P.X i j).abs ≤ pow2Z 200 :=
                        fun i j =>
                        Rat.le_trans (T2.R.hX i j) (Rat.le_trans T2.R.hNoOverflow.1
                          (pow2Z_le_of_le (by omega)))
                      cases okPre
                      · exact absurd (hCompPre hX200) Bool.false_ne_true
                      have hPtrs1 : VsolvPtrsEq st1 st :=
                        vsolvPtrsEq_trans ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ hPtrsP
                      obtain ⟨_, _, hCn2T2, hGfT2⟩ := hSoundPre rfl
                      have hCn2 : ColNorm2Tier2Ok P sb1.cn2Ws := hCn2T2 hX200
                      have hGf : GrpFrobOk P T2.R.M_X sb1.gfrobWs :=
                        hGfT2 T2.R.M_X T2.R.hMX T2.R.hNoOverflow.1 T2.R.hX
                      have hCold1 : cfg.warmStart = 0#32 → ∀ k : Fin P.p,
                          sb1.betaWs.getD k.val 0#64 =
                            ivClamp0 (pb.loWs.getD k.val 0#64) (pb.hiWs.getD k.val 0#64) :=
                        fun h0 k => by rw [hB1, hBwsP]; exact hbetaEq h0 k (by omega)
                      have hm1' : FullMem probPtr ps pb cfgPtr cfg stPtr st1 sb1 Rm m1 :=
                        sep_cast hm1 (by unfold FullMem; sep_perm)
                      refine head_wp_jnz (vc := true) rfl (fun _ => ?_) (fun h => nomatch h)
                      fsplit_wp (t2_dg_post_prenorm_wp hRescale hRescaleT2 hCheckVal hCheckValT2
                        hRefr
                        hSafeStart hMonoBlk hMonoIdent T2 hVal hMaxEq hBud hpBetaNe hpThetaNe
                          hpW2nNe
                        hPtrs1 (hit.trans hItPZ) hWf1 hm1' hCn2 hGf hCold1 hQP)
        · tactic =>
            have hge := (fcmpLeaf_ge_zero_iff htolF).mpr htolNN
            have hfl : fcmpLeaf .ge .d cfg.tol 0#64 = false := by assumption
            rw [hge] at hfl; cases hfl
        · tactic => exact False.elim ((f64IsFinite_iff_expMask cfg.tol).mp htolF (by assumption))

#assert_std3 bwen_vsolv_solve_core_t2_dual_gap_wp

end

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2SolveCoreComp
